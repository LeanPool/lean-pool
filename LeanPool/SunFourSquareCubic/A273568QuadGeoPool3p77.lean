/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p77 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool77` for the quad geo pool3p77 case. -/
noncomputable abbrev gPool3p77_pool77Part0000 : BasePool := (.leaf ⟨((-671, -790, 7322), (6278,
    -3905, 154), (3850, 6230, 1025)), 4, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0001 : BasePool := (.leaf ⟨((-5089, -1330, 5198), (1198,
    -7265,
    -686), (5230, 370, 5215)), 1, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0002 : BasePool := (.node gPool3p77_pool77Part0000
    gPool3p77_pool77Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0003 : BasePool := (.leaf ⟨((-1855, -4570, 5510), (4406,
    -5215,
    -2842), (5642, 2570, 4031)), 1, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0004 : BasePool := (.leaf ⟨((-1871, 6778, 2290), (-6550,
    -2575, 2270),
    (2878, -1454, 6655)), 1, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0005 : BasePool := (.node gPool3p77_pool77Part0003
    gPool3p77_pool77Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0006 : BasePool := (.node gPool3p77_pool77Part0002
    gPool3p77_pool77Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0007 : BasePool := (.leaf ⟨((-1727, 3886, -6050), (2686,
    -5423, -4250), (-6670, -3190, -145)), 1, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0008 : BasePool := (.leaf ⟨((-5185, -394, -5258), (5270,
    -625, -5150), (-170, -7358, 719)), 2, 6, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0009 : BasePool := (.node gPool3p77_pool77Part0007
    gPool3p77_pool77Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0010 : BasePool := (.leaf ⟨((6545, -1190, 3230), (2918,
    5599, -3850), (-1826, 4682, 5425)), 3, 1, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0011 : BasePool := (.leaf ⟨((1199, 5650, -4618), (-7282,
    625,
    -1126), (-470, 4730, 5665)), 3, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0012 : BasePool := (.node gPool3p77_pool77Part0010
    gPool3p77_pool77Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0013 : BasePool := (.node gPool3p77_pool77Part0009
    gPool3p77_pool77Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0014 : BasePool := (.node gPool3p77_pool77Part0006
    gPool3p77_pool77Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0015 : BasePool := (.leaf ⟨((-5713, -2030,
    -4234), (4130, -5345, -3010), (-2234, -4690, 5263)), 3, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0016 : BasePool := (.leaf ⟨((-6847, 1150,
    2546), (2690, 895, 6830), (754, 7250, -1247)), 3, 3, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0017 : BasePool := (.node gPool3p77_pool77Part0015
    gPool3p77_pool77Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0018 : BasePool := (.leaf ⟨((4223, -2414,
    5570), (5986, 527, -4310), (1010, 6970, 2255)), 3, 4, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0019 : BasePool := (.leaf ⟨((7295, -1010, -670),
    (782, 799, 7310), (-926, -7282, 895)), 3, 4, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0020 : BasePool := (.node gPool3p77_pool77Part0018
    gPool3p77_pool77Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0021 : BasePool := (.node gPool3p77_pool77Part0017
    gPool3p77_pool77Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0022 : BasePool := (.leaf ⟨((-1297, 5146,
    5150), (6554, 3103, -1450), (-3170, 4310, -5105)), 3, 4, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0023 : BasePool := (.leaf ⟨((-5279, 4922,
    -1610), (-1610, -3745, -6170), (-4922, -4054, 3745)), 3, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0024 : BasePool := (.node gPool3p77_pool77Part0022
    gPool3p77_pool77Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0025 : BasePool := (.leaf ⟨((-1105,
    6550, -3250), (170, -3263, -6634), (-7310, -1066, 337)), 3, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0026 : BasePool := (.leaf ⟨((-2815, 6442,
    2294), (5770, 3569, -2942), (-3670, 670, -6385)), 3, 6, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0027 : BasePool := (.node gPool3p77_pool77Part0025
    gPool3p77_pool77Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0028 : BasePool := (.node gPool3p77_pool77Part0024
    gPool3p77_pool77Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0029 : BasePool := (.node gPool3p77_pool77Part0021
    gPool3p77_pool77Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0030 : BasePool := (.node gPool3p77_pool77Part0014
    gPool3p77_pool77Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0031 : BasePool := (.leaf ⟨((2785, -5782, 3674), (5930,
    49,
    -4418), (3430, 4610, 4655)), 4, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0032 : BasePool := (.leaf ⟨((2575, -502, 6914), (6550,
    -2239, -2602), (2270, 7030, -335)), 4, 5, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0033 : BasePool := (.node gPool3p77_pool77Part0031
    gPool3p77_pool77Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0034 : BasePool := (.leaf ⟨((-1055, 4682, -5626), (-7190,
    401, 1682), (1370, 5710, 4495)), 4, 6, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0035 : BasePool := (.leaf ⟨((4705, 5390, -1870), (5698,
    -4561, 1190), (-286, -2198, -7055)), 4, 1, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0036 : BasePool := (.node gPool3p77_pool77Part0034
    gPool3p77_pool77Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0037 : BasePool := (.node gPool3p77_pool77Part0033
    gPool3p77_pool77Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0038 : BasePool := (.leaf ⟨((-4207, 5474, -2650), (-5774,
    -4607, -350), (-1910, 1870, 6895)), 1, 1, 3,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0039 : BasePool := (.leaf ⟨((5375, 4762, -1766), (1850,
    559,
    7138), (4730, -5630, -785)), 4, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0040 : BasePool := (.node gPool3p77_pool77Part0038
    gPool3p77_pool77Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0041 : BasePool := (.leaf ⟨((-5345, -1498, 4886), (1190,
    6511, 3298), (-4970, 3170, -4465)), 4, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0042 : BasePool := (.leaf ⟨((1199, -4618, -5650), (470,
    -5665, 4730), (-7282, -1126, -625)), 1, 1, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0043 : BasePool := (.node gPool3p77_pool77Part0041
    gPool3p77_pool77Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0044 : BasePool := (.node gPool3p77_pool77Part0040
    gPool3p77_pool77Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0045 : BasePool := (.node gPool3p77_pool77Part0037
    gPool3p77_pool77Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0046 : BasePool := (.leaf ⟨((3793, -6326, -530), (-2774,
    -2207, 6490), (-5710, -3130,
    -3505)), 1, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0047 : BasePool := (.leaf ⟨((4577, -3250, 4814), (5150,
    5105, -1450), (-2686, 4250,
    5423)), 1, 3, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0048 : BasePool := (.node gPool3p77_pool77Part0046
    gPool3p77_pool77Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0049 : BasePool := (.leaf ⟨((6145, -3950, 1150), (-2210,
    -4913, -5066), (3470, 3866,
    -5263)), 1, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0050 : BasePool := (.leaf ⟨((4705, 3190, 4730), (1738,
    -6641, 2750), (5434, -638, -4975)),
    2, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0051 : BasePool := (.node gPool3p77_pool77Part0049
    gPool3p77_pool77Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0052 : BasePool := (.node gPool3p77_pool77Part0048
    gPool3p77_pool77Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0053 : BasePool := (.leaf ⟨((2465, -4930, 4930), (1234,
    5455, 4838), (-6862, -790,
    2641)), 2, 3, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0054 : BasePool := (.leaf ⟨((-2095, -4390, -5570),
    (-2410,
    5903, -3746), (6670, 754,
    -3103)), 2, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0055 : BasePool := (.node gPool3p77_pool77Part0053
    gPool3p77_pool77Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0056 : BasePool := (.leaf ⟨((-6895, 1310, -2330), (-350,
    -6833, -2806), (-2650,
    -2506, 6433)), 2, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0057 : BasePool := (.leaf ⟨((1343, 2074, 6970), (-4426,
    5857, -890), (-5770, -4010,
    2305)), 4, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0058 : BasePool := (.node gPool3p77_pool77Part0056
    gPool3p77_pool77Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0059 : BasePool := (.node gPool3p77_pool77Part0055
    gPool3p77_pool77Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0060 : BasePool := (.node gPool3p77_pool77Part0052
    gPool3p77_pool77Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0061 : BasePool := (.node gPool3p77_pool77Part0045
    gPool3p77_pool77Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0062 : BasePool := (.node gPool3p77_pool77Part0030
    gPool3p77_pool77Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0063 : BasePool := (.leaf ⟨((2015, 6370, -3170),
    (3038, 2209, 6370), (6434, -3038, -2015)), 4, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0064 : BasePool := (.leaf ⟨((4255, 518, 6026), (-1610,
    7199, 518), (-5830, -1610, 4255)), 4, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0065 : BasePool := (.node gPool3p77_pool77Part0063
    gPool3p77_pool77Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0066 : BasePool := (.leaf ⟨((-145, -7250, 1450), (2290,
    -1423, -6886), (7030, 314, 2273)), 4, 6, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0067 : BasePool := (.leaf ⟨((1727, -5914, -4090), (-86,
    -4223,
    6070), (-7190, -1370, -1055)), 1, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0068 : BasePool := (.node gPool3p77_pool77Part0066
    gPool3p77_pool77Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0069 : BasePool := (.node gPool3p77_pool77Part0065
    gPool3p77_pool77Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0070 : BasePool := (.leaf ⟨((-3745, 182, -6374),
    (-3590, 6049, 2282), (5270, 4250, -2975)), 2, 5, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0071 : BasePool := (.leaf ⟨((5185, 2822, 4454), (-4570,
    5521, 1822), (-2630, -4030, 5615)), 4, 6, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0072 : BasePool := (.node gPool3p77_pool77Part0070
    gPool3p77_pool77Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0073 : BasePool := (.leaf ⟨((6895, 1078, -2446),
    (-1910, 6721, -2422), (1870, 2890, 6545)), 2, 5, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0074 : BasePool := (.leaf ⟨((1247, 6946, -2210), (754,
    -2353, -6970), (-7250, 950, -1105)), 4, 1, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0075 : BasePool := (.node gPool3p77_pool77Part0073
    gPool3p77_pool77Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0076 : BasePool := (.node gPool3p77_pool77Part0072
    gPool3p77_pool77Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0077 : BasePool := (.node gPool3p77_pool77Part0069
    gPool3p77_pool77Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0078 : BasePool := (.leaf ⟨((-4079,
    5678, -2410), (-1870, 1615, 6970), (5878, 4454, 545)), 4, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0079 : BasePool := (.leaf ⟨((2095, -4790,
    5230), (-6022, 1679, 3950), (-3746, -5378, -3425)), 1, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0080 : BasePool := (.node gPool3p77_pool77Part0078
    gPool3p77_pool77Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0081 : BasePool := (.leaf ⟨((-6385,
    -3130, 2030), (3178, -6671, -290), (1954, 622, 7105)), 1, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0082 : BasePool := (.leaf ⟨((4321, -2078,
    -5630), (4930, 5185, 1870), (3422, -4846, 4415)), 1, 4, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0083 : BasePool := (.node gPool3p77_pool77Part0081
    gPool3p77_pool77Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0084 : BasePool := (.node gPool3p77_pool77Part0080
    gPool3p77_pool77Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0085 : BasePool := (.leaf ⟨((7105, -290, -2030), (622,
    -6671, 3130), (-1954, -3178, -6385)), 1, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0086 : BasePool := (.leaf ⟨((785, 2870, 6770), (-7162,
    1841,
    50), (-1666, -6562, 2975)), 1, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0087 : BasePool := (.node gPool3p77_pool77Part0085
    gPool3p77_pool77Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0088 : BasePool := (.leaf ⟨((1265, -4030, 6070), (-2,
    -6161,
    -4090), (7286, 698, -1055)), 2, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0089 : BasePool := (.leaf ⟨((3487,
    -5234, 3890), (-2434, -5137, -4730), (6050, 950, -4145)), 2, 1, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0090 : BasePool := (.node gPool3p77_pool77Part0088
    gPool3p77_pool77Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0091 : BasePool := (.node gPool3p77_pool77Part0087
    gPool3p77_pool77Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0092 : BasePool := (.node gPool3p77_pool77Part0084
    gPool3p77_pool77Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0093 : BasePool := (.node gPool3p77_pool77Part0077
    gPool3p77_pool77Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0094 : BasePool := (.leaf ⟨((6319, -2210, -3142), (-2942,
    1105, -6694), (2470, 6970, 65)), 2, 3, 2,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0095 : BasePool := (.leaf ⟨((2095, -5930, 3890), (6854,
    2735, 478), (-1822, 3470, 6271)), 2, 3, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0096 : BasePool := (.node gPool3p77_pool77Part0094
    gPool3p77_pool77Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0097 : BasePool := (.leaf ⟨((-5713, 2030, 4234), (-4130,
    -5345, -3010), (2234, -4690, 5263)), 2, 3, 10,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0098 : BasePool := (.leaf ⟨((1135, -5930, -4270), (442,
    4369, -5950), (7294, 658, 1025)), 2, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0099 : BasePool := (.node gPool3p77_pool77Part0097
    gPool3p77_pool77Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0100 : BasePool := (.node gPool3p77_pool77Part0096
    gPool3p77_pool77Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0101 : BasePool := (.leaf ⟨((-6385, 2030, 3130), (3598,
    1711, 6230), (986, 6902, -2465)), 2, 4, 11,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0102 : BasePool := (.leaf ⟨((1073, 4286, -5930), (-4814,
    4927, 2690), (5510, 3470, 3505)), 2, 4, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0103 : BasePool := (.node gPool3p77_pool77Part0101
    gPool3p77_pool77Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0104 : BasePool := (.leaf ⟨((2975, -406, -6758), (-5270,
    4495, -2590), (4250, 5858, 1519)), 2, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0105 : BasePool := (.leaf ⟨((2927, -5714, 3670), (-4814,
    1073, 5510), (-4790, -4570, -3295)), 4, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0106 : BasePool := (.node gPool3p77_pool77Part0104
    gPool3p77_pool77Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0107 : BasePool := (.node gPool3p77_pool77Part0103
    gPool3p77_pool77Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0108 : BasePool := (.node gPool3p77_pool77Part0100
    gPool3p77_pool77Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0109 : BasePool := (.leaf ⟨((1745, -1490, 7030), (418,
    -7201, -1630), (7174, 782, -1615)),
    4, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0110 : BasePool := (.leaf ⟨((3631, 50, -6442), (-5042,
    4625,
    -2806), (4010, 5770, 2305)), 4, 2, 7,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0111 : BasePool := (.node gPool3p77_pool77Part0109
    gPool3p77_pool77Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0112 : BasePool := (.leaf ⟨((-497, 3590, 6446), (-6170,
    -3745, 1610), (4046, -5270, 3247)), 4, 3, 5,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0113 : BasePool := (.leaf ⟨((3247, -1090, 6554), (-4930,
    4495, 3190), (-4454, -5770, 1247)), 4, 3, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0114 : BasePool := (.node gPool3p77_pool77Part0112
    gPool3p77_pool77Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0115 : BasePool := (.node gPool3p77_pool77Part0111
    gPool3p77_pool77Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0116 : BasePool := (.leaf ⟨((-559, 4762, -5630), (-1850,
    5375, 4730), (7138, 1766, 785)), 4, 4, 12,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0117 : BasePool := (.leaf ⟨((1105, 4250, -5950), (3290,
    -5663, -3434), (-6530, -2134, -2737)), 4, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0118 : BasePool := (.node gPool3p77_pool77Part0116
    gPool3p77_pool77Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0119 : BasePool := (.leaf ⟨((1615, -5270, 4930), (-7174,
    -625, 1682), (-782, -5150, -5249)), 1, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0120 : BasePool := (.leaf ⟨((-5105, 3250, -4250), (-5150,
    -4577, 2686), (-1450, 4814, 5423)), 1, 6, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0121 : BasePool := (.node gPool3p77_pool77Part0119
    gPool3p77_pool77Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0122 : BasePool := (.node gPool3p77_pool77Part0118
    gPool3p77_pool77Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0123 : BasePool := (.node gPool3p77_pool77Part0115
    gPool3p77_pool77Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0124 : BasePool := (.node gPool3p77_pool77Part0108
    gPool3p77_pool77Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0125 : BasePool := (.node gPool3p77_pool77Part0093
    gPool3p77_pool77Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0126 : BasePool := (.node gPool3p77_pool77Part0062
    gPool3p77_pool77Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0127 : BasePool := (.leaf ⟨((-1105, 7250, -950), (-7310,
    -1073, 314),
    (170, 986, 7327)), 2, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0128 : BasePool := (.leaf ⟨((4145, -3890, -4730), (-782,
    -6001, 4250), (-6074,
    -1882, -3775)), 4, 1, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0129 : BasePool := (.node gPool3p77_pool77Part0127
    gPool3p77_pool77Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0130 : BasePool := (.leaf ⟨((-3361, 6298, 1930), (-6550,
    -3425, -230),
    (698, -1814, 7135)), 4, 4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0131 : BasePool := (.leaf ⟨((5633, 4790, 106), (1910,
    -2095,
    -6830), (-4394,
    5230, -2833)), 2, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0132 : BasePool := (.node gPool3p77_pool77Part0130
    gPool3p77_pool77Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0133 : BasePool := (.node gPool3p77_pool77Part0129
    gPool3p77_pool77Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0134 : BasePool := (.leaf ⟨((-2465, 6670, 2030), (4318,
    3151,
    -5110), (-5474, -518, -4945)), 2, 4, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0135 : BasePool := (.leaf ⟨((-7327, -950, -314), (170,
    1105,
    -7310), (986, -7250, -1073)), 4, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0136 : BasePool := (.node gPool3p77_pool77Part0134
    gPool3p77_pool77Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0137 : BasePool := (.leaf ⟨((3185, 230, -6670), (-4186,
    5825, -1798), (5198, 4550, 2639)), 1, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0138 : BasePool := (.leaf ⟨((785, 4730, 5630), (1766,
    5375,
    -4762), (-7138, 1850, -559)), 1, 2, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0139 : BasePool := (.node gPool3p77_pool77Part0137
    gPool3p77_pool77Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0140 : BasePool := (.node gPool3p77_pool77Part0136
    gPool3p77_pool77Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0141 : BasePool := (.node gPool3p77_pool77Part0133
    gPool3p77_pool77Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0142 : BasePool := (.leaf ⟨((-1297, -6154,
    3890), (1654, -4097, -5930), (7090, -170, 2095)), 1, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0143 : BasePool := (.leaf ⟨((-1105, 170, 7310),
    (6550, -3263, 1066), (3250, 6634, 337)), 1, 5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0144 : BasePool := (.node gPool3p77_pool77Part0142
    gPool3p77_pool77Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0145 : BasePool := (.leaf ⟨((2465, 986, 6902),
    (-3430, 6545, 290), (-6070, -3298, 2639)), 1, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0146 : BasePool := (.leaf ⟨((2465, -5626, 4118), (6970,
    2095, -1310), (-170, 4318, 6001)), 1, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0147 : BasePool := (.node gPool3p77_pool77Part0145
    gPool3p77_pool77Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0148 : BasePool := (.node gPool3p77_pool77Part0144
    gPool3p77_pool77Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0149 : BasePool := (.leaf ⟨((145, -5510,
    -4930), (2042, 4769, -5270), (7106, -1258, 1615)), 2, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0150 : BasePool := (.leaf ⟨((-1025, 154, 7322),
    (-6230, -3905, -790), (3850, -6278, 671)), 2, 5, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0151 : BasePool := (.node gPool3p77_pool77Part0149
    gPool3p77_pool77Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0152 : BasePool := (.leaf ⟨((1343, 5770, -4426),
    (-6970, 2305, 890), (2074, 4010, 5857)), 3, 2, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0153 : BasePool := (.leaf ⟨((-7055, -1930, 1090), (2074,
    -4465, 5518), (-782, 5570, 4801)), 3, 3, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0154 : BasePool := (.node gPool3p77_pool77Part0152
    gPool3p77_pool77Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0155 : BasePool := (.node gPool3p77_pool77Part0151
    gPool3p77_pool77Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0156 : BasePool := (.node gPool3p77_pool77Part0148
    gPool3p77_pool77Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0157 : BasePool := (.node gPool3p77_pool77Part0141
    gPool3p77_pool77Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0158 : BasePool := (.leaf ⟨((-5215, -3230, 4130), (-4978,
    4879, -2470), (-1646, -4522, -5615)), 3, 4, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0159 : BasePool := (.leaf ⟨((-2465, -4318, -5474), (6670,
    -3151, -518), (-2030, -5110, 4945)), 3, 5, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0160 : BasePool := (.node gPool3p77_pool77Part0158
    gPool3p77_pool77Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0161 : BasePool := (.leaf ⟨((895, -3850, 6250), (5110,
    4847,
    2254), (-5270, 4046, 3247)), 3, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0162 : BasePool := (.leaf ⟨((2543, 6250, -3026), (-5510,
    -145, -4930), (-4226, 3950, 4607)), 4, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0163 : BasePool := (.node gPool3p77_pool77Part0161
    gPool3p77_pool77Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0164 : BasePool := (.node gPool3p77_pool77Part0160
    gPool3p77_pool77Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0165 : BasePool := (.leaf ⟨((1679, -3122, 6490), (1330,
    -6415, -3430), (7078, 1946, -895)), 4, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0166 : BasePool := (.leaf ⟨((-895, 1150, -7250), (-7310,
    527, 986), (670, 7286, 1073)), 4, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0167 : BasePool := (.node gPool3p77_pool77Part0165
    gPool3p77_pool77Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0168 : BasePool := (.leaf ⟨((1073, 7250, 986), (-670,
    -895,
    7310), (7286, -1150, 527)), 1, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0169 : BasePool := (.leaf ⟨((-2575, -3878, 5746), (-4550,
    -3679, -4522), (5230, -5110, -1105)), 4, 5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0170 : BasePool := (.node gPool3p77_pool77Part0168
    gPool3p77_pool77Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0171 : BasePool := (.node gPool3p77_pool77Part0167
    gPool3p77_pool77Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0172 : BasePool := (.node gPool3p77_pool77Part0164
    gPool3p77_pool77Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0173 : BasePool := (.leaf ⟨((-2975, -3230, 5950), (5006,
    -5425, -442), (4558, 3850, 4369)), 1, 2,
    4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0174 : BasePool := (.leaf ⟨((65, -7306, 1142), (2470,
    -1055,
    -6890), (6970, 442, 2431)), 1, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0175 : BasePool := (.node gPool3p77_pool77Part0173
    gPool3p77_pool77Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0176 : BasePool := (.leaf ⟨((2975, -1666, 6562), (3730,
    6385, -70), (-5650, 3338, 3409)), 2, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0177 : BasePool := (.leaf ⟨((-7055, 506, 2158), (170,
    -7055,
    2210), (2210, 2158, 6719)), 3, 5, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0178 : BasePool := (.node gPool3p77_pool77Part0176
    gPool3p77_pool77Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0179 : BasePool := (.node gPool3p77_pool77Part0175
    gPool3p77_pool77Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0180 : BasePool := (.leaf ⟨((-1131, 5292, -5040), (7308,
    819, -780), (0, -5100, -5355)), 0, 1, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0181 : BasePool := (.leaf ⟨((4031, -5510, 2842), (2842,
    4655, 4994), (-5510, -1630, 4655)), 4, 3, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0182 : BasePool := (.node gPool3p77_pool77Part0180
    gPool3p77_pool77Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0183 : BasePool := (.leaf ⟨((-4847, 3850, -4046), (5110,
    895, -5270), (-2254, -6250, -3247)), 1, 2, 1,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0184 : BasePool := (.leaf ⟨((-2575, 3878, -5746), (4550,
    -3679, -4522), (-5230, -5110, -1105)), 1, 5, 4,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0185 : BasePool := (.node gPool3p77_pool77Part0183
    gPool3p77_pool77Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0186 : BasePool := (.node gPool3p77_pool77Part0182
    gPool3p77_pool77Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0187 : BasePool := (.node gPool3p77_pool77Part0179
    gPool3p77_pool77Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0188 : BasePool := (.node gPool3p77_pool77Part0172
    gPool3p77_pool77Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0189 : BasePool := (.node gPool3p77_pool77Part0157
    gPool3p77_pool77Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0190 : BasePool := (.leaf ⟨((-4495, 2914, -5098), (-4930,
    1615,
    5270), (3190, 6602, 961)), 3, 5, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0191 : BasePool := (.leaf ⟨((-4321, -5930, -922), (2378,
    -2735, 6446),
    (-5510, 3470, 3505)), 3, 3, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0192 : BasePool := (.node gPool3p77_pool77Part0190
    gPool3p77_pool77Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0193 : BasePool := (.leaf ⟨((-5185, 5234, -638), (-4930,
    -4495,
    3190), (1870, 2662, 6641)), 2, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0194 : BasePool := (.leaf ⟨((-2095, -1822, -6854),
    (-3890,
    6271, -478),
    (5930, 3470, -2735)), 2, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0195 : BasePool := (.node gPool3p77_pool77Part0193
    gPool3p77_pool77Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0196 : BasePool := (.node gPool3p77_pool77Part0192
    gPool3p77_pool77Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0197 : BasePool := (.leaf ⟨((6305, -2210, 3170), (1010,
    -4913, -5434), (3730, 5066, -3887)), 3, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0198 : BasePool := (.leaf ⟨((7055, -890, 2030), (-1190,
    4193,
    5974), (-1870, -6026, 3857)), 3, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0199 : BasePool := (.node gPool3p77_pool77Part0197
    gPool3p77_pool77Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0200 : BasePool := (.leaf ⟨((-1217, -50, 7294), (2030,
    -7105,
    290), (7006, 2050, 1183)), 1, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0201 : BasePool := (.leaf ⟨((5665, 1870, -4370), (4066,
    1615, 5962),
    (2462, -6970, 209)), 1, 3, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0202 : BasePool := (.node gPool3p77_pool77Part0200
    gPool3p77_pool77Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0203 : BasePool := (.node gPool3p77_pool77Part0199
    gPool3p77_pool77Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0204 : BasePool := (.node gPool3p77_pool77Part0196
    gPool3p77_pool77Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0205 : BasePool := (.leaf ⟨((3103, 1450, -6554),
    (4310, 5105, 3170), (5146, -5150, 1297)), 1, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0206 : BasePool := (.leaf ⟨((2623, -50, -6914), (4990,
    -5105, 1930), (-4786, -5350, -1777)), 1, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0207 : BasePool := (.node gPool3p77_pool77Part0205
    gPool3p77_pool77Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0208 : BasePool := (.leaf ⟨((5345, 1190, 4970),
    (-1498, -6511, 3170), (4886, -3298, -4465)), 1, 4, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0209 : BasePool := (.leaf ⟨((1745, 1490, -7030),
    (-418, -7201, -1630), (-7174, 782, -1615)), 1, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0210 : BasePool := (.node gPool3p77_pool77Part0208
    gPool3p77_pool77Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0211 : BasePool := (.node gPool3p77_pool77Part0207
    gPool3p77_pool77Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0212 : BasePool := (.leaf ⟨((-1711,
    6398, 3290), (2030, -2815, 6530), (6902, 2414, -1105)), 1, 4, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0213 : BasePool := (.leaf ⟨((6511, -170,
    -3502), (-502, 7265, -1286), (3470, 1370, 6385)), 2, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0214 : BasePool := (.node gPool3p77_pool77Part0212
    gPool3p77_pool77Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0215 : BasePool := (.leaf ⟨((-5887, -1870,
    4066), (290, 6545, 3430), (-4466, 2890, -5137)), 2, 3, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0216 : BasePool := (.leaf ⟨((-2737, -5950, -3434),
    (-6530, 1105, 3290), (-2134, 4250, -5663)), 2, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0217 : BasePool := (.node gPool3p77_pool77Part0215
    gPool3p77_pool77Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0218 : BasePool := (.node gPool3p77_pool77Part0214
    gPool3p77_pool77Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0219 : BasePool := (.node gPool3p77_pool77Part0211
    gPool3p77_pool77Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0220 : BasePool := (.node gPool3p77_pool77Part0204
    gPool3p77_pool77Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0221 : BasePool := (.leaf ⟨((847, -7346, -70), (-7246,
    -847,
    1210), (-1210, -70, -7295)), 2, 4, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0222 : BasePool := (.leaf ⟨((4783, 4006, -3970), (1594,
    4033, 5990), (5410, -4730, 1745)), 2, 4, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0223 : BasePool := (.node gPool3p77_pool77Part0221
    gPool3p77_pool77Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0224 : BasePool := (.leaf ⟨((-2095, 1910, -6830), (-6362,
    2641, 2690), (3134, 6638, 895)), 2, 4, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0225 : BasePool := (.leaf ⟨((-5425, -1826, 4682), (3230,
    -6545, 1190), (3850, 2918, 5599)), 3, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0226 : BasePool := (.node gPool3p77_pool77Part0224
    gPool3p77_pool77Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0227 : BasePool := (.node gPool3p77_pool77Part0223
    gPool3p77_pool77Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0228 : BasePool := (.leaf ⟨((-5185, 4846, 2078), (1870,
    4415, -5630), (-4930, -3422, -4321)), 3, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0229 : BasePool := (.leaf ⟨((-2095, -1910, -6830), (6362,
    2641, -2690), (3134, -6638, 895)), 4, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0230 : BasePool := (.node gPool3p77_pool77Part0228
    gPool3p77_pool77Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0231 : BasePool := (.leaf ⟨((-2849, -682, -6790), (2890,
    6545, -1870), (6182, -3374, -2255)), 4, 1, 16,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0232 : BasePool := (.leaf ⟨((-6655, -1430, 2890), (-3194,
    2015, -6358), (442, -6970, -2431)), 4, 3, 1,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0233 : BasePool := (.node gPool3p77_pool77Part0231
    gPool3p77_pool77Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0234 : BasePool := (.node gPool3p77_pool77Part0230
    gPool3p77_pool77Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0235 : BasePool := (.node gPool3p77_pool77Part0227
    gPool3p77_pool77Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0236 : BasePool := (.leaf ⟨((6655, 470, -3190), (-1430,
    -6127, -3886), (-2890, 4114,
    -5423)), 4, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0237 : BasePool := (.leaf ⟨((-1711, -6398, -3290),
    (-2030,
    -2815, 6530), (-6902, 2414,
    -1105)), 4, 1, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0238 : BasePool := (.node gPool3p77_pool77Part0236
    gPool3p77_pool77Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0239 : BasePool := (.leaf ⟨((-4159, 3430, 5062), (3562,
    6335, -1366), (-4970,
    1670, -5215)), 4, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0240 : BasePool := (.leaf ⟨((7313, -370, 1034), (-1090,
    -3295, 6530), (134, -6610,
    -3313)), 1, 2, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0241 : BasePool := (.node gPool3p77_pool77Part0239
    gPool3p77_pool77Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0242 : BasePool := (.node gPool3p77_pool77Part0238
    gPool3p77_pool77Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0243 : BasePool := (.leaf ⟨((-2273, 7030, 314), (-1450,
    -145, -7250),
    (-6886, -2290, 1423)), 2, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0244 : BasePool := (.leaf ⟨((1855, -350, -7150), (-3730,
    6257, -1274),
    (6110, 3926, 1393)), 2, 5, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0245 : BasePool := (.node gPool3p77_pool77Part0243
    gPool3p77_pool77Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0246 : BasePool := (.leaf ⟨((4577, 3250, 4814), (-5150,
    5105, 1450),
    (-2686, -4250, 5423)), 3, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0247 : BasePool := (.leaf ⟨((6769, 1358, 2650), (-2750,
    5375, 4270), (-1142,
    -4894, 5425)), 3, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0248 : BasePool := (.node gPool3p77_pool77Part0246
    gPool3p77_pool77Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0249 : BasePool := (.node gPool3p77_pool77Part0245
    gPool3p77_pool77Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0250 : BasePool := (.node gPool3p77_pool77Part0242
    gPool3p77_pool77Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0251 : BasePool := (.node gPool3p77_pool77Part0235
    gPool3p77_pool77Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0252 : BasePool := (.node gPool3p77_pool77Part0220
    gPool3p77_pool77Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0253 : BasePool := (.node gPool3p77_pool77Part0189
    gPool3p77_pool77Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0254 : BasePool := (.node gPool3p77_pool77Part0126
    gPool3p77_pool77Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0255 : BasePool := (.leaf ⟨((3775, -6074, -1882), (-4730,
    -4145, 3890), (-4250, -782, -6001)), 2, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0256 : BasePool := (.leaf ⟨((-483, -720, 7344), (7344,
    -765,
    408), (720, 7320, 765)), 0, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0257 : BasePool := (.node gPool3p77_pool77Part0255
    gPool3p77_pool77Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0258 : BasePool := (.leaf ⟨((5615, -4030, 2630), (1822,
    5521, 4570), (-4454, -2822, 5185)), 1, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0259 : BasePool := (.leaf ⟨((-4415, -170, -5930), (5626,
    -2465, -4118), (-1882, -6970, 1601)), 1, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0260 : BasePool := (.node gPool3p77_pool77Part0258
    gPool3p77_pool77Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0261 : BasePool := (.node gPool3p77_pool77Part0257
    gPool3p77_pool77Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0262 : BasePool := (.leaf ⟨((-5887, 4466, 290), (4066,
    5137,
    3430), (1870, 2890, -6545)), 1, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0263 : BasePool := (.leaf ⟨((4145, 3890, 4730), (782,
    -6001,
    4250), (6074, -1882, -3775)), 1, 4, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0264 : BasePool := (.node gPool3p77_pool77Part0262
    gPool3p77_pool77Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0265 : BasePool := (.leaf ⟨((1105, -4250, 5950), (-3590,
    4927, 4186), (-6370, -3514, -1327)), 1, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0266 : BasePool := (.leaf ⟨((-2465, 4318, -5474), (-6670,
    -3151, 518), (-2030, 5110, 4945)), 1, 6, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0267 : BasePool := (.node gPool3p77_pool77Part0265
    gPool3p77_pool77Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0268 : BasePool := (.node gPool3p77_pool77Part0264
    gPool3p77_pool77Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0269 : BasePool := (.node gPool3p77_pool77Part0261
    gPool3p77_pool77Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0270 : BasePool := (.leaf ⟨((4801, -5570, 782), (5518,
    4465,
    -2074), (1090, 1930, 7055)), 2,
    3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0271 : BasePool := (.leaf ⟨((49, -5930, 4418), (5782,
    2785,
    3674), (-4610, 3430, 4655)), 2, 3, 15,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0272 : BasePool := (.node gPool3p77_pool77Part0270
    gPool3p77_pool77Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0273 : BasePool := (.leaf ⟨((-6145, 2210, -3470), (2,
    6239,
    3970), (4114, 3298, -5185)), 2, 4, 2,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0274 : BasePool := (.leaf ⟨((-4495, -3190, 4930), (5770,
    -1247, 4454), (-1090, 6554, 3247)), 2, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0275 : BasePool := (.node gPool3p77_pool77Part0273
    gPool3p77_pool77Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0276 : BasePool := (.node gPool3p77_pool77Part0272
    gPool3p77_pool77Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0277 : BasePool := (.leaf ⟨((-7105, 290, -2030), (-50,
    -7343, -874), (-2050, -826, 7057)), 2, 5,
    11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0278 : BasePool := (.leaf ⟨((-3953, 5846, -2210), (-6154,
    -4097, 170), (-1090, 1930, 7055)), 3, 1, 4,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0279 : BasePool := (.node gPool3p77_pool77Part0277
    gPool3p77_pool77Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0280 : BasePool := (.leaf ⟨((-4367, -3670, -4706), (1430,
    -6305, 3590), (-5794, 1210, 4433)), 3, 2,
    11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0281 : BasePool := (.leaf ⟨((833, 1870, 7106), (-5390,
    -4705, 1870), (4994, -5390, 833)), 3, 3, 1,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0282 : BasePool := (.node gPool3p77_pool77Part0280
    gPool3p77_pool77Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0283 : BasePool := (.node gPool3p77_pool77Part0279
    gPool3p77_pool77Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0284 : BasePool := (.node gPool3p77_pool77Part0276
    gPool3p77_pool77Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0285 : BasePool := (.node gPool3p77_pool77Part0269
    gPool3p77_pool77Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0286 : BasePool := (.leaf ⟨((-1025, -4270, 5950), (2674,
    5375, 4318),
    (-6818, 2750, 799)), 3, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0287 : BasePool := (.leaf ⟨((-1007, 6650, -3074), (-4570,
    1855, 5510), (5726,
    2650, 3857)), 3, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0288 : BasePool := (.node gPool3p77_pool77Part0286
    gPool3p77_pool77Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0289 : BasePool := (.leaf ⟨((-5999, 2030, -3818), (-4318,
    -2465, 5474), (230,
    6670, 3185)), 3, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0290 : BasePool := (.leaf ⟨((4753, -5110, 2446), (4250,
    1105, -5950), (3746, 5230,
    3647)), 3, 3, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0291 : BasePool := (.node gPool3p77_pool77Part0289
    gPool3p77_pool77Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0292 : BasePool := (.node gPool3p77_pool77Part0288
    gPool3p77_pool77Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0293 : BasePool := (.leaf ⟨((2465, 4930, -4930), (6862,
    -2641, 790),
    (-1234, -4838, -5455)), 3, 4, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0294 : BasePool := (.leaf ⟨((7055, -2030, 890), (1870,
    3857,
    -6026),
    (1190, 5974, 4193)), 3, 6, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0295 : BasePool := (.node gPool3p77_pool77Part0293
    gPool3p77_pool77Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0296 : BasePool := (.leaf ⟨((7295, 530, 1090), (814,
    2785,
    -6802),
    (-898, 6830, 2689)), 2, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0297 : BasePool := (.leaf ⟨((-6049, -182, 4250), (3590,
    3745, 5270), (-2282,
    6374, -2975)), 3, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0298 : BasePool := (.node gPool3p77_pool77Part0296
    gPool3p77_pool77Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0299 : BasePool := (.node gPool3p77_pool77Part0295
    gPool3p77_pool77Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0300 : BasePool := (.node gPool3p77_pool77Part0292
    gPool3p77_pool77Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0301 : BasePool := (.leaf ⟨((833, -5390, 4994), (-1870,
    4705, 5390), (-7106, -1870, -833)), 3, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0302 : BasePool := (.leaf ⟨((-7395, 0, 0), (0, -4221,
    -6072),
    (0, -6072, 4221)), 0, 6, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0303 : BasePool := (.node gPool3p77_pool77Part0301
    gPool3p77_pool77Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0304 : BasePool := (.leaf ⟨((4913, -1010, -5434), (2210,
    -6305, 3170),
    (-5066, -3730, -3887)), 3, 3, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0305 : BasePool := (.leaf ⟨((2975, -5950, 3230), (6082,
    799,
    -4130),
    (2974, 4318, 5215)), 1, 4, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0306 : BasePool := (.node gPool3p77_pool77Part0304
    gPool3p77_pool77Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0307 : BasePool := (.node gPool3p77_pool77Part0303
    gPool3p77_pool77Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0308 : BasePool := (.leaf ⟨((3409, 6562, -70), (5650,
    -2975,
    -3730), (-3338, 1666, -6385)), 2, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0309 : BasePool := (.leaf ⟨((7295, 1010, 670), (-782,
    799,
    7310),
    (926, -7282, 895)), 2, 1, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0310 : BasePool := (.node gPool3p77_pool77Part0308
    gPool3p77_pool77Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0311 : BasePool := (.leaf ⟨((-5089, 5198, 1330), (-5230,
    -5215, 370),
    (1198, -686, 7265)), 2, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0312 : BasePool := (.leaf ⟨((145, 1450, 7250), (7370,
    -607,
    -26), (590, 7226,
    -1457)), 2, 5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0313 : BasePool := (.node gPool3p77_pool77Part0311
    gPool3p77_pool77Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0314 : BasePool := (.node gPool3p77_pool77Part0310
    gPool3p77_pool77Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0315 : BasePool := (.node gPool3p77_pool77Part0307
    gPool3p77_pool77Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0316 : BasePool := (.node gPool3p77_pool77Part0300
    gPool3p77_pool77Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0317 : BasePool := (.node gPool3p77_pool77Part0285
    gPool3p77_pool77Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0318 : BasePool := (.leaf ⟨((6815, -2842, 406),
    (70, -881, -7342), (2870, 6770, -785)), 2, 6, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0319 : BasePool := (.leaf ⟨((2927, 5714, 3670), (4814,
    1073, -5510), (-4790, 4570, -3295)), 2, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0320 : BasePool := (.node gPool3p77_pool77Part0318
    gPool3p77_pool77Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0321 : BasePool := (.leaf ⟨((4303, 2050, 5654),
    (-3410, -4895, 4370), (4954, -5150, -1903)), 2, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0322 : BasePool := (.leaf ⟨((-1441, 470, -7238),
    (-7238, 385, 1466), (470, 7370, 385)), 2, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0323 : BasePool := (.node gPool3p77_pool77Part0321
    gPool3p77_pool77Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0324 : BasePool := (.node gPool3p77_pool77Part0320
    gPool3p77_pool77Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0325 : BasePool := (.leaf ⟨((-4913, -5270,
    -1666), (-3430, 4655, -4610), (4334, -2290, -5537)), 2, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0326 : BasePool := (.leaf ⟨((5089, 1198,
    -5230), (1330, -7265, -370), (-5198, -686, -5215)), 2, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0327 : BasePool := (.node gPool3p77_pool77Part0325
    gPool3p77_pool77Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0328 : BasePool := (.leaf ⟨((-1855,
    1666, 6962), (1870, 7055, -1190), (-6910, 1462, -2191)), 3, 6, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0329 : BasePool := (.leaf ⟨((-5423, 2270,
    -4486), (-4930, -3695, 4090), (-986, 5990, 4223)), 4, 3, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0330 : BasePool := (.node gPool3p77_pool77Part0328
    gPool3p77_pool77Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0331 : BasePool := (.node gPool3p77_pool77Part0327
    gPool3p77_pool77Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0332 : BasePool := (.node gPool3p77_pool77Part0324
    gPool3p77_pool77Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0333 : BasePool := (.leaf ⟨((-6049, 182, -4250), (-3590,
    3745, 5270), (2282, 6374, -2975)), 2, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0334 : BasePool := (.leaf ⟨((1615, 782, 7174), (4930,
    5249,
    -1682), (-5270, 5150, 625)), 3, 6, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0335 : BasePool := (.node gPool3p77_pool77Part0333
    gPool3p77_pool77Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0336 : BasePool := (.leaf ⟨((-1457, -590, -7226), (7250,
    -145, -1450), (-26, -7370, 607)), 1, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0337 : BasePool := (.leaf ⟨((-4319, -5390, -2642), (5858,
    -4495, -406), (-1310, -2330, 6895)), 1, 2, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0338 : BasePool := (.node gPool3p77_pool77Part0336
    gPool3p77_pool77Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0339 : BasePool := (.node gPool3p77_pool77Part0335
    gPool3p77_pool77Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0340 : BasePool := (.leaf ⟨((-1007, -3074, -6650), (5726,
    3857, -2650), (4570, -5510, 1855)), 1, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0341 : BasePool := (.leaf ⟨((3905, -790, 6230), (6278,
    671,
    -3850), (-154, 7322, 1025)), 1, 4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0342 : BasePool := (.node gPool3p77_pool77Part0340
    gPool3p77_pool77Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0343 : BasePool := (.leaf ⟨((6305, 1010, -3730), (2210,
    4913, 5066), (3170, -5434, 3887)), 1, 6, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0344 : BasePool := (.leaf ⟨((5713, 1450, 4466), (-4390,
    4145, 4270), (-1666, -5950, 4063)), 2, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0345 : BasePool := (.node gPool3p77_pool77Part0343
    gPool3p77_pool77Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0346 : BasePool := (.node gPool3p77_pool77Part0342
    gPool3p77_pool77Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0347 : BasePool := (.node gPool3p77_pool77Part0339
    gPool3p77_pool77Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0348 : BasePool := (.node gPool3p77_pool77Part0332
    gPool3p77_pool77Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0349 : BasePool := (.leaf ⟨((-1297, -6154, -3890), (1654,
    -4097, 5930), (-7090, 170, 2095)),
    2, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0350 : BasePool := (.leaf ⟨((-6847, 2546, 1150), (754,
    -1247, 7250), (2690, 6830, 895)), 2, 4, 14,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0351 : BasePool := (.node gPool3p77_pool77Part0349
    gPool3p77_pool77Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0352 : BasePool := (.leaf ⟨((-4945, -4690, -2870), (4690,
    -1583, -5494), (2870, -5494, 4033)), 2, 5,
    11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0353 : BasePool := (.leaf ⟨((-2815, -6442, -2294),
    (-5770,
    3569, -2942), (3670, 670, -6385)), 2, 6, 8,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0354 : BasePool := (.node gPool3p77_pool77Part0352
    gPool3p77_pool77Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0355 : BasePool := (.node gPool3p77_pool77Part0351
    gPool3p77_pool77Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0356 : BasePool := (.leaf ⟨((847, 7346, 70), (7246, -847,
    1210), (1210, -70, -7295)), 3, 1,
    8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0357 : BasePool := (.leaf ⟨((2623, 6914, -50), (4786,
    -1777,
    5350), (4990, -1930, -5105)), 3, 1, 14,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0358 : BasePool := (.node gPool3p77_pool77Part0356
    gPool3p77_pool77Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0359 : BasePool := (.leaf ⟨((-527, -1150, -7286), (-7310,
    -895, 670), (-986, 7250, -1073)), 3, 2,
    18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0360 : BasePool := (.leaf ⟨((4561, 4130, 4102), (4802,
    -5615, 314), (3290, 2470, -6145)), 3, 3, 9,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0361 : BasePool := (.node gPool3p77_pool77Part0359
    gPool3p77_pool77Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0362 : BasePool := (.node gPool3p77_pool77Part0358
    gPool3p77_pool77Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0363 : BasePool := (.node gPool3p77_pool77Part0355
    gPool3p77_pool77Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0364 : BasePool := (.leaf ⟨((-2255, -7042, 106), (4990,
    -1519, 5242), (-4970, 1670,
    5215)), 3, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0365 : BasePool := (.leaf ⟨((-7327, -170, -986), (790,
    -5455, -4930), (-614, -4990, 5423)),
    4, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0366 : BasePool := (.node gPool3p77_pool77Part0364
    gPool3p77_pool77Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0367 : BasePool := (.leaf ⟨((785, -6770, -2870), (1666,
    2975, -6562), (7162, 50, 1841)), 4,
    2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0368 : BasePool := (.leaf ⟨((-1711, -3290, -6398),
    (-6902,
    -1105, 2414), (-2030, 6530, -2815)), 4, 2,
    16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0369 : BasePool := (.node gPool3p77_pool77Part0367
    gPool3p77_pool77Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0370 : BasePool := (.node gPool3p77_pool77Part0366
    gPool3p77_pool77Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0371 : BasePool := (.leaf ⟨((5455, -1234, 4838), (4930,
    2465, -4930), (-790, 6862,
    2641)), 4, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0372 : BasePool := (.leaf ⟨((-3295, -6242, 2206), (1090,
    1919, 7058), (-6530, 3470, 65)), 4,
    6, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0373 : BasePool := (.node gPool3p77_pool77Part0371
    gPool3p77_pool77Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0374 : BasePool := (.leaf ⟨((1055, -1370, -7190), (-370,
    -7265, 1330), (-7310, 170, -1105)),
    4, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0375 : BasePool := (.leaf ⟨((881, -2842, 6770), (70,
    -6815,
    -2870), (7342, 406, -785)), 1, 1, 11,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0376 : BasePool := (.node gPool3p77_pool77Part0374
    gPool3p77_pool77Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0377 : BasePool := (.node gPool3p77_pool77Part0373
    gPool3p77_pool77Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0378 : BasePool := (.node gPool3p77_pool77Part0370
    gPool3p77_pool77Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0379 : BasePool := (.node gPool3p77_pool77Part0363
    gPool3p77_pool77Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0380 : BasePool := (.node gPool3p77_pool77Part0348
    gPool3p77_pool77Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0381 : BasePool := (.node gPool3p77_pool77Part0317
    gPool3p77_pool77Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0382 : BasePool := (.leaf ⟨((-6991, 62, 2410), (2350,
    1825,
    6770), (-538, 7166, -1745)), 2, 1, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0383 : BasePool := (.leaf ⟨((-2095, -1910, 6830), (6362,
    2641, 2690),
    (-3134, 6638, 895)), 3, 1, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0384 : BasePool := (.node gPool3p77_pool77Part0382
    gPool3p77_pool77Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0385 : BasePool := (.leaf ⟨((-7055, -1870, 1190), (-286,
    4705, 5698),
    (-2198, 5390, -4561)), 4, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0386 : BasePool := (.leaf ⟨((5423, -4990, -614), (4930,
    5455, -790), (986,
    170, 7327)), 2, 3, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0387 : BasePool := (.node gPool3p77_pool77Part0385
    gPool3p77_pool77Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0388 : BasePool := (.node gPool3p77_pool77Part0384
    gPool3p77_pool77Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0389 : BasePool := (.leaf ⟨((-3695, 6154, 1778), (6230,
    2975, 2650),
    (1490, 2822, -6671)), 2, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0390 : BasePool := (.leaf ⟨((5263, 2234, 4690), (4234,
    -5713, -2030), (3010,
    4130, -5345)), 3, 1, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0391 : BasePool := (.node gPool3p77_pool77Part0389
    gPool3p77_pool77Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0392 : BasePool := (.leaf ⟨((1073, -5510, -4814), (4570,
    -3295, 4790),
    (-5714, -3670, 2927)), 4, 3, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0393 : BasePool := (.leaf ⟨((4895, -5150, 2050), (-4370,
    -1903, 5654),
    (-3410, -4954, -4303)), 4, 6, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0394 : BasePool := (.node gPool3p77_pool77Part0392
    gPool3p77_pool77Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0395 : BasePool := (.node gPool3p77_pool77Part0391
    gPool3p77_pool77Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0396 : BasePool := (.node gPool3p77_pool77Part0388
    gPool3p77_pool77Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0397 : BasePool := (.leaf ⟨((5423, -1450, -4814),
    (-2890, 4895, -4730), (4114, 5350, 3023)), 2, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0398 : BasePool := (.leaf ⟨((-7327, 950, -314), (-170,
    1105, 7310), (986, 7250, -1073)), 2, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0399 : BasePool := (.node gPool3p77_pool77Part0397
    gPool3p77_pool77Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0400 : BasePool := (.leaf ⟨((1871, -7022, 1370), (-6110,
    -2305, -3470), (3722, -254, -6385)), 3, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0401 : BasePool := (.leaf ⟨((-5599, -3850, -2918), (4682,
    -5425, -1826), (-1190, -3230, 6545)), 2, 3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0402 : BasePool := (.node gPool3p77_pool77Part0400
    gPool3p77_pool77Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0403 : BasePool := (.node gPool3p77_pool77Part0399
    gPool3p77_pool77Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0404 : BasePool := (.leaf ⟨((-5857, 2074,
    -4010), (4426, 1343, -5770), (-890, -6970, -2305)), 4, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0405 : BasePool := (.leaf ⟨((-911, 1430, 7198),
    (6998, -2015, 1286), (2210, 6970, -1105)), 3, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0406 : BasePool := (.node gPool3p77_pool77Part0404
    gPool3p77_pool77Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0407 : BasePool := (.leaf ⟨((3313, -6610, -134),
    (6530, 3295, -1090), (1034, 370, 7313)), 3, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0408 : BasePool := (.leaf ⟨((-4495, 1090, 5770), (-1682,
    -7201, 50), (5626, -1282, 4625)), 4, 1, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0409 : BasePool := (.node gPool3p77_pool77Part0407
    gPool3p77_pool77Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0410 : BasePool := (.node gPool3p77_pool77Part0406
    gPool3p77_pool77Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0411 : BasePool := (.node gPool3p77_pool77Part0403
    gPool3p77_pool77Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0412 : BasePool := (.node gPool3p77_pool77Part0396
    gPool3p77_pool77Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0413 : BasePool := (.leaf ⟨((-97, 254, -7390), (-1454,
    -7247, -230), (-7250, 1450, 145)), 1, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0414 : BasePool := (.leaf ⟨((3311,
    1670, -6398), (-3802, 6335, -314), (5410, 3430, 3695)), 2, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0415 : BasePool := (.node gPool3p77_pool77Part0413
    gPool3p77_pool77Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0416 : BasePool := (.leaf ⟨((6655,
    2270, 2290), (-3170, 5567, 3694), (-590, -4306, 5983)), 3, 6, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0417 : BasePool := (.leaf ⟨((-97, 7390,
    -254), (-7250, -145, -1450), (-1454, 230, 7247)), 4, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0418 : BasePool := (.node gPool3p77_pool77Part0416
    gPool3p77_pool77Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0419 : BasePool := (.node gPool3p77_pool77Part0415
    gPool3p77_pool77Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0420 : BasePool := (.leaf ⟨((-4031, -2030, -5858),
    (-1742,
    -6335, 3394), (-5950, 3230, 2975)), 1, 2, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0421 : BasePool := (.leaf ⟨((385, -7370, -470), (-1466,
    385,
    -7238), (7238, 470, -1441)), 1, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0422 : BasePool := (.node gPool3p77_pool77Part0420
    gPool3p77_pool77Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0423 : BasePool := (.leaf ⟨((-6463, 1766, -3130), (166,
    -6287, -3890), (-3590, -3470, 5455)), 1, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0424 : BasePool := (.leaf ⟨((6991, 2350, 538), (-62,
    1825,
    -7166), (-2410, 6770, 1745)), 1, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0425 : BasePool := (.node gPool3p77_pool77Part0423
    gPool3p77_pool77Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0426 : BasePool := (.node gPool3p77_pool77Part0422
    gPool3p77_pool77Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0427 : BasePool := (.node gPool3p77_pool77Part0419
    gPool3p77_pool77Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0428 : BasePool := (.leaf ⟨((3247, 1090, -6554), (4930,
    4495, 3190), (4454, -5770, 1247)), 1, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0429 : BasePool := (.leaf ⟨((-6049, 182, 4250), (-3590,
    3745, -5270), (-2282, -6374, -2975)), 1, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0430 : BasePool := (.node gPool3p77_pool77Part0428
    gPool3p77_pool77Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0431 : BasePool := (.leaf ⟨((-3695, 5410, 3430), (6398,
    3311, 1670), (-314, 3802, -6335)), 1, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0432 : BasePool := (.leaf ⟨((-7055, 2074, -782), (1930,
    4465, -5570), (-1090, -5518, -4801)), 1, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0433 : BasePool := (.node gPool3p77_pool77Part0431
    gPool3p77_pool77Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0434 : BasePool := (.node gPool3p77_pool77Part0430
    gPool3p77_pool77Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0435 : BasePool := (.leaf ⟨((-7057, -826, 2050), (874,
    -7343, 50), (2030, 290, 7105)), 2, 1, 7,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0436 : BasePool := (.leaf ⟨((-559, -4762, -5630), (1850,
    5375, -4730), (7138, -1766, 785)), 2, 1, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0437 : BasePool := (.node gPool3p77_pool77Part0435
    gPool3p77_pool77Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0438 : BasePool := (.leaf ⟨((1343, -5110, -5174), (-1190,
    -5345, 4970), (-7174, -70, -1793)), 2, 3, 18,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0439 : BasePool := (.leaf ⟨((-4495, -5098, 2914), (3190,
    961, 6602), (-4930, 5270, 1615)), 2, 6, 16,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0440 : BasePool := (.node gPool3p77_pool77Part0438
    gPool3p77_pool77Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0441 : BasePool := (.node gPool3p77_pool77Part0437
    gPool3p77_pool77Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0442 : BasePool := (.node gPool3p77_pool77Part0434
    gPool3p77_pool77Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0443 : BasePool := (.node gPool3p77_pool77Part0427
    gPool3p77_pool77Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0444 : BasePool := (.node gPool3p77_pool77Part0412
    gPool3p77_pool77Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0445 : BasePool := (.leaf ⟨((6607, 1370, -3026), (-3190,
    4495,
    -4930), (926, 5710, 4607)), 3, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0446 : BasePool := (.leaf ⟨((-4495, -5510, 2030), (-2330,
    -673, -6986),
    (5390, -4886, -1327)), 3, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0447 : BasePool := (.node gPool3p77_pool77Part0445
    gPool3p77_pool77Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0448 : BasePool := (.leaf ⟨((4369, -4558, -3850), (5950,
    2975,
    3230), (-442, -5006, 5425)), 4, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0449 : BasePool := (.leaf ⟨((-2239, 2602, 6550), (-7030,
    -335, -2270),
    (-502, -6914, 2575)), 4, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0450 : BasePool := (.node gPool3p77_pool77Part0448
    gPool3p77_pool77Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0451 : BasePool := (.node gPool3p77_pool77Part0447
    gPool3p77_pool77Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0452 : BasePool := (.leaf ⟨((-2737, 5410, -4234), (-5950,
    -4145, -1450), (-3434, 2870, 5887)), 3, 3, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0453 : BasePool := (.leaf ⟨((-6545, 1870, 2890), (3010,
    97,
    6754), (1670, 7154, -847)), 1, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0454 : BasePool := (.node gPool3p77_pool77Part0452
    gPool3p77_pool77Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0455 : BasePool := (.leaf ⟨((6335, -2030, -3230), (-1742,
    4031,
    -5950), (3394, 5858, 2975)), 4, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0456 : BasePool := (.leaf ⟨((-2689, -6802, 1090), (-6830,
    2785, 530),
    (-898, -814, -7295)), 2, 1, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0457 : BasePool := (.node gPool3p77_pool77Part0455
    gPool3p77_pool77Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0458 : BasePool := (.node gPool3p77_pool77Part0454
    gPool3p77_pool77Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0459 : BasePool := (.node gPool3p77_pool77Part0451
    gPool3p77_pool77Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0460 : BasePool := (.leaf ⟨((-671, 6670, 3122),
    (5678, 2465, -4046), (-4690, 2030, -5345)), 2, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0461 : BasePool := (.leaf ⟨((-7183, 1190, 1294), (470,
    6545, -3410), (-1694, -3230, -6433)), 2, 3, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0462 : BasePool := (.node gPool3p77_pool77Part0460
    gPool3p77_pool77Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0463 : BasePool := (.leaf ⟨((1135, -6974, 2182),
    (5570, 2255, 4310), (-4730, 982, 5599)), 1, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0464 : BasePool := (.leaf ⟨((-1007, 3074, -6650), (-5726,
    3857, 2650), (4570, 5510, 1855)), 3, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0465 : BasePool := (.node gPool3p77_pool77Part0463
    gPool3p77_pool77Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0466 : BasePool := (.node gPool3p77_pool77Part0462
    gPool3p77_pool77Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0467 : BasePool := (.leaf ⟨((1855, -3730, -6110),
    (6766, 2975, 238), (2338, -5650, 4159)), 3, 2, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0468 : BasePool := (.leaf ⟨((719, -5150, 5258), (-7358,
    -625, 394), (170, -5270, -5185)), 3, 3, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0469 : BasePool := (.node gPool3p77_pool77Part0467
    gPool3p77_pool77Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0470 : BasePool := (.leaf ⟨((-5345, -4046, -3122),
    (2030, 2465, -6670), (4690, -5678, -671)), 1, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0471 : BasePool := (.leaf ⟨((4577, -3250, -4814), (5150,
    5105, 1450), (2686, -4250, 5423)), 2, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0472 : BasePool := (.node gPool3p77_pool77Part0470
    gPool3p77_pool77Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0473 : BasePool := (.node gPool3p77_pool77Part0469
    gPool3p77_pool77Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0474 : BasePool := (.node gPool3p77_pool77Part0466
    gPool3p77_pool77Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0475 : BasePool := (.node gPool3p77_pool77Part0459
    gPool3p77_pool77Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0476 : BasePool := (.leaf ⟨((5105, 4538, -2834), (-4310,
    5809, 1538), (3170, 590, 6655)), 2, 6, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0477 : BasePool := (.leaf ⟨((6913,
    -1666, -2030), (-434, 4913, -5510), (2590, 5270, 4495)), 3, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0478 : BasePool := (.node gPool3p77_pool77Part0476
    gPool3p77_pool77Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0479 : BasePool := (.leaf ⟨((5185,
    3470, 3970), (4114, -6145, -2), (3298, 2210, -6239)), 3, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0480 : BasePool := (.leaf ⟨((4879, 722,
    5510), (3230, -6335, -2030), (4522, 3746, -4495)), 4, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0481 : BasePool := (.node gPool3p77_pool77Part0479
    gPool3p77_pool77Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0482 : BasePool := (.node gPool3p77_pool77Part0478
    gPool3p77_pool77Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0483 : BasePool := (.leaf ⟨((-1615, 1630, 7030), (782,
    7201,
    -1490), (-7174, 418, -1745)), 4, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0484 : BasePool := (.leaf ⟨((-1055, -5410, 4930), (-7310,
    527, -986), (370, -5014, -5423)), 3, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0485 : BasePool := (.node gPool3p77_pool77Part0483
    gPool3p77_pool77Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0486 : BasePool := (.leaf ⟨((-1951, 782, -7090), (-2210,
    -7055, -170), (-6782, 2074, 2095)), 1, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0487 : BasePool := (.leaf ⟨((-895, 2690, 6830), (-6638,
    2641, -1910), (-3134, -6362, 2095)), 1, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0488 : BasePool := (.node gPool3p77_pool77Part0486
    gPool3p77_pool77Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0489 : BasePool := (.node gPool3p77_pool77Part0485
    gPool3p77_pool77Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0490 : BasePool := (.node gPool3p77_pool77Part0482
    gPool3p77_pool77Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0491 : BasePool := (.leaf ⟨((335, -3970, 6230), (-6034,
    -3745, -2062), (4262, -4990, -3409)), 1, 2,
    5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0492 : BasePool := (.leaf ⟨((-5185, 4730, -2330), (-2822,
    271, 6830), (4454, 5678, 1615)), 2, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0493 : BasePool := (.node gPool3p77_pool77Part0491
    gPool3p77_pool77Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0494 : BasePool := (.leaf ⟨((3569, -2942, 5770), (-670,
    6385, 3670), (-6442, -2294, 2815)), 4, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0495 : BasePool := (.leaf ⟨((3313, -134, -6610), (1034,
    7313, 370), (6530, -1090, 3295)), 2, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0496 : BasePool := (.node gPool3p77_pool77Part0494
    gPool3p77_pool77Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0497 : BasePool := (.node gPool3p77_pool77Part0493
    gPool3p77_pool77Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0498 : BasePool := (.leaf ⟨((-2815, 5770, 3670), (6442,
    3569, -670), (-2294, 2942, -6385)), 4, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0499 : BasePool := (.leaf ⟨((5455, 4838, -1234), (-790,
    2641, 6862), (4930, -4930, 2465)), 4, 6, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0500 : BasePool := (.node gPool3p77_pool77Part0498
    gPool3p77_pool77Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0501 : BasePool := (.leaf ⟨((4367, -5794, 1430), (4706,
    4433, 3590), (-3670, -1210, 6305)), 1, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0502 : BasePool := (.leaf ⟨((3857, -2650, 5726), (-5510,
    1855, 4570), (-3074, -6650, -1007)), 1, 2, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0503 : BasePool := (.node gPool3p77_pool77Part0501
    gPool3p77_pool77Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0504 : BasePool := (.node gPool3p77_pool77Part0500
    gPool3p77_pool77Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0505 : BasePool := (.node gPool3p77_pool77Part0497
    gPool3p77_pool77Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0506 : BasePool := (.node gPool3p77_pool77Part0490
    gPool3p77_pool77Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0507 : BasePool := (.node gPool3p77_pool77Part0475
    gPool3p77_pool77Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0508 : BasePool := (.node gPool3p77_pool77Part0444
    gPool3p77_pool77Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0509 : BasePool := (.node gPool3p77_pool77Part0381
    gPool3p77_pool77Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p77_pool77Part0510 : BasePool := (.node gPool3p77_pool77Part0254
    gPool3p77_pool77Part0509)

/-- Generated certificate root. -/
noncomputable def pool77 : BasePool := gPool3p77_pool77Part0510

theorem pool77_ok : poolValid 17 29 dirs17 dirs29 pool77 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
