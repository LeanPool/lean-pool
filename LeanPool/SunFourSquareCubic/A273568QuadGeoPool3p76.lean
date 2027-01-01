/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p76 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool76` for the quad geo pool3p76 case. -/
noncomputable abbrev gPool3p76_pool76_part_0000 : BasePool := (.leaf ⟨((1199, 4618, 5650), (-470,
    -5665, 4730), (7282, -1126, -625)), 4, 4, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0001 : BasePool := (.leaf ⟨((5665, -4066, 2462), (-1870,
    1615,
    6970), (-4370, -5962, 209)), 4, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0002 : BasePool := (.node gPool3p76_pool76_part_0000
    gPool3p76_pool76_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0003 : BasePool := (.leaf ⟨((4495, 3746, -4522), (2030,
    -6335,
    -3230), (-5510, 722, -4879)), 4, 5, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0004 : BasePool := (.leaf ⟨((6305, 1010, 3730), (2210,
    4913,
    -5066),
    (-3170, 5434, 3887)), 2, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0005 : BasePool := (.node gPool3p76_pool76_part_0003
    gPool3p76_pool76_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0006 : BasePool := (.node gPool3p76_pool76_part_0002
    gPool3p76_pool76_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0007 : BasePool := (.leaf ⟨((1855, -5510, 4570), (6910,
    145,
    -2630), (1870, 4930, 5185)), 1, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0008 : BasePool := (.leaf ⟨((4465, -5570, 1930), (4970,
    2255, -4990),
    (3170, 4310, 5105)), 1, 0, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0009 : BasePool := (.node gPool3p76_pool76_part_0007
    gPool3p76_pool76_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0010 : BasePool := (.leaf ⟨((-4365, -5964, -252), (4620,
    -3573,
    4536), (-3780, 2520, 5835)), 0, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0011 : BasePool := (.leaf ⟨((2305, 6670, -2210), (4894,
    145,
    5542),
    (5042, -3190, -4369)), 1, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0012 : BasePool := (.node gPool3p76_pool76_part_0010
    gPool3p76_pool76_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0013 : BasePool := (.node gPool3p76_pool76_part_0009
    gPool3p76_pool76_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0014 : BasePool := (.node gPool3p76_pool76_part_0006
    gPool3p76_pool76_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0015 : BasePool := (.leaf ⟨((-4097, -170, -6154),
    (5930, -2095, -3890), (-1654, -7090, 1297)), 2, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0016 : BasePool := (.leaf ⟨((-2465, 5474, -4318),
    (-4930, -4607, -3026), (-4930, 1870, 5185)), 4, 5, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0017 : BasePool := (.node gPool3p76_pool76_part_0015
    gPool3p76_pool76_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0018 : BasePool := (.leaf ⟨((-911, -1430,
    -7198), (-6998, -2015, 1286), (-2210, 6970, -1105)), 2, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0019 : BasePool := (.leaf ⟨((-3103, 4310,
    -5146), (1450, -5105, -5150), (-6554, -3170, 1297)), 1, 3, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0020 : BasePool := (.node gPool3p76_pool76_part_0018
    gPool3p76_pool76_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0021 : BasePool := (.node gPool3p76_pool76_part_0017
    gPool3p76_pool76_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0022 : BasePool := (.leaf ⟨((-3521, -5678, -3170),
    (-2030,
    -2465, 6670), (-6178, 4046, -385)), 1, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0023 : BasePool := (.leaf ⟨((-4607, -5474, 1870), (-2926,
    143, -6790), (4990, -4970, -2255)), 1, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0024 : BasePool := (.node gPool3p76_pool76_part_0022
    gPool3p76_pool76_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0025 : BasePool := (.leaf ⟨((1871, 7022, -1370), (6110,
    -2305, -3470), (-3722, -254, -6385)), 2, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0026 : BasePool := (.leaf ⟨((-1327, 4186, 5950), (3514,
    -4927, 4250), (6370, 3590, -1105)), 4, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0027 : BasePool := (.node gPool3p76_pool76_part_0025
    gPool3p76_pool76_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0028 : BasePool := (.node gPool3p76_pool76_part_0024
    gPool3p76_pool76_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0029 : BasePool := (.node gPool3p76_pool76_part_0021
    gPool3p76_pool76_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0030 : BasePool := (.node gPool3p76_pool76_part_0014
    gPool3p76_pool76_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0031 : BasePool := (.leaf ⟨((-895, 7250, 1150), (-670,
    1073,
    -7286), (-7310, -986,
    527)), 2, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0032 : BasePool := (.leaf ⟨((2465, -170, 6970), (-4118,
    -6001, 1310), (5626, -4318, -2095)),
    4, 4, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0033 : BasePool := (.node gPool3p76_pool76_part_0031
    gPool3p76_pool76_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0034 : BasePool := (.leaf ⟨((-97, -254, 7390), (1454,
    -7247,
    -230), (7250, 1450, 145)), 4,
    4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0035 : BasePool := (.leaf ⟨((405, 7380, 240), (3060, 51,
    -6732), (-6720, 468, -3051)), 0, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0036 : BasePool := (.node gPool3p76_pool76_part_0034
    gPool3p76_pool76_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0037 : BasePool := (.node gPool3p76_pool76_part_0033
    gPool3p76_pool76_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0038 : BasePool := (.leaf ⟨((-5423, 4930, -986), (-4990,
    -5455, 170), (-614, 790, 7327)), 1, 3, 1,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0039 : BasePool := (.leaf ⟨((-6335, 3430, -1670), (-314,
    -3695, -6398), (-3802, -5410, 3311)), 1, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0040 : BasePool := (.node gPool3p76_pool76_part_0038
    gPool3p76_pool76_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0041 : BasePool := (.leaf ⟨((1297, 7090, 1654), (-3890,
    2095, -5930), (-6154, 170, 4097)), 1, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0042 : BasePool := (.leaf ⟨((-1679, -3950, 6022), (-5378,
    -3425, -3746), (4790, -5230, -2095)), 1, 3, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0043 : BasePool := (.node gPool3p76_pool76_part_0041
    gPool3p76_pool76_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0044 : BasePool := (.node gPool3p76_pool76_part_0040
    gPool3p76_pool76_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0045 : BasePool := (.node gPool3p76_pool76_part_0037
    gPool3p76_pool76_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0046 : BasePool := (.leaf ⟨((-1615, -4930, 5270), (-7106,
    145, -2042), (1258, -5510,
    -4769)), 1, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0047 : BasePool := (.leaf ⟨((4415, 5630, -1870), (3422,
    -4321, -4930), (-4846, 2078,
    -5185)), 1, 4, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0048 : BasePool := (.node gPool3p76_pool76_part_0046
    gPool3p76_pool76_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0049 : BasePool := (.leaf ⟨((833, 7106, -1870), (4994,
    833,
    5390), (5390, -1870,
    -4705)), 1, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0050 : BasePool := (.leaf ⟨((847, -7346, 70), (-7246,
    -847,
    -1210), (1210, 70, -7295)), 1,
    4, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0051 : BasePool := (.node gPool3p76_pool76_part_0049
    gPool3p76_pool76_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0052 : BasePool := (.node gPool3p76_pool76_part_0048
    gPool3p76_pool76_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0053 : BasePool := (.leaf ⟨((-4145, 6118, 274), (-4390,
    -3199, 5018), (4270, 2650,
    5425)), 1, 5, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0054 : BasePool := (.leaf ⟨((-2575, -5746, 3878), (-5230,
    -1105, -5110), (4550, -4522,
    -3679)), 1, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0055 : BasePool := (.node gPool3p76_pool76_part_0053
    gPool3p76_pool76_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0056 : BasePool := (.leaf ⟨((-1055, -4682, 5626), (7190,
    401, 1682), (-1370, 5710,
    4495)), 1, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0057 : BasePool := (.leaf ⟨((6001, -2690, -3382), (4318,
    3505, 4874), (-170, -5930, 4415)),
    2, 2, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0058 : BasePool := (.node gPool3p76_pool76_part_0056
    gPool3p76_pool76_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0059 : BasePool := (.node gPool3p76_pool76_part_0055
    gPool3p76_pool76_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0060 : BasePool := (.node gPool3p76_pool76_part_0052
    gPool3p76_pool76_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0061 : BasePool := (.node gPool3p76_pool76_part_0045
    gPool3p76_pool76_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0062 : BasePool := (.node gPool3p76_pool76_part_0030
    gPool3p76_pool76_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0063 : BasePool := (.leaf ⟨((1727, -2686, 6670), (3886,
    -5423, -3190), (6050, 4250, 145)), 2, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0064 : BasePool := (.leaf ⟨((545, -2410, 6970), (2630,
    6593,
    2074), (-6890, 2326, 1343)), 2, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0065 : BasePool := (.node gPool3p76_pool76_part_0063
    gPool3p76_pool76_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0066 : BasePool := (.leaf ⟨((3647, 5230, 3746), (5950,
    -1105,
    -4250), (-2446, 5110, -4753)), 3, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0067 : BasePool := (.leaf ⟨((-6335, 1670, 3430), (-1366,
    5215,
    -5062), (-3562, -4970, -4159)), 3, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0068 : BasePool := (.node gPool3p76_pool76_part_0066
    gPool3p76_pool76_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0069 : BasePool := (.node gPool3p76_pool76_part_0065
    gPool3p76_pool76_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0070 : BasePool := (.leaf ⟨((7247, -230, 1454),
    (1450, -145, -7250), (254, 7390, -97)), 3, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0071 : BasePool := (.leaf ⟨((4975, 4730, -2750), (-5434,
    4705, -1738), (638, 3190, 6641)), 3, 3, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0072 : BasePool := (.node gPool3p76_pool76_part_0070
    gPool3p76_pool76_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0073 : BasePool := (.leaf ⟨((-2095, -6830, 1910), (3134,
    895, 6638), (-6362, 2690, 2641)), 3, 3, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0074 : BasePool := (.leaf ⟨((-2785, -6830, 530), (-2686,
    1615,
    6698), (-6302, 2330, -3089)), 3, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0075 : BasePool := (.node gPool3p76_pool76_part_0073
    gPool3p76_pool76_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0076 : BasePool := (.node gPool3p76_pool76_part_0072
    gPool3p76_pool76_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0077 : BasePool := (.node gPool3p76_pool76_part_0069
    gPool3p76_pool76_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0078 : BasePool := (.leaf ⟨((-1727, 6050,
    3886), (6670, -145, 3190), (2686, 4250, -5423)), 3, 3, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0079 : BasePool := (.leaf ⟨((6511, -3298, -1190),
    (3170, 4465, 4970), (-1498, -4886, 5345)), 3, 4, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0080 : BasePool := (.node gPool3p76_pool76_part_0078
    gPool3p76_pool76_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0081 : BasePool := (.leaf ⟨((4223, -5714,
    -2050), (-3214, -4223, 5150), (-5150, -2050, -4895)), 3, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0082 : BasePool := (.leaf ⟨((1343, -5174,
    -5110), (7174, 1793, 70), (1190, -4970, 5345)), 3, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0083 : BasePool := (.node gPool3p76_pool76_part_0081
    gPool3p76_pool76_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0084 : BasePool := (.node gPool3p76_pool76_part_0080
    gPool3p76_pool76_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0085 : BasePool := (.leaf ⟨((-4495, 3190, -4930), (-5770,
    -1247, 4454), (1090, 6554, 3247)), 3, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0086 : BasePool := (.leaf ⟨((-2815, 4006, -5542), (5770,
    -1825, -4250), (-3670, -5942, -2431)), 3, 5, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0087 : BasePool := (.node gPool3p76_pool76_part_0085
    gPool3p76_pool76_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0088 : BasePool := (.leaf ⟨((3295, 4262, -5066), (-4790,
    5441, 1462), (4570, 2630, 5185)), 3, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0089 : BasePool := (.leaf ⟨((6671, -2822, -1490), (2650,
    2975, 6230), (-1778, -6154, 3695)), 4, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0090 : BasePool := (.node gPool3p76_pool76_part_0088
    gPool3p76_pool76_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0091 : BasePool := (.node gPool3p76_pool76_part_0087
    gPool3p76_pool76_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0092 : BasePool := (.node gPool3p76_pool76_part_0084
    gPool3p76_pool76_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0093 : BasePool := (.node gPool3p76_pool76_part_0077
    gPool3p76_pool76_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0094 : BasePool := (.leaf ⟨((1055, 4030, -6110), (6994,
    1265, 2042), (2158, -6070, -3631)),
    4, 2, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0095 : BasePool := (.leaf ⟨((7009, -1462, 1850), (-2330,
    -5185, 4730), (362, -5066, -5375)), 4, 4,
    2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0096 : BasePool := (.node gPool3p76_pool76_part_0094
    gPool3p76_pool76_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0097 : BasePool := (.leaf ⟨((-6593, 3074, -1330), (-2926,
    -3857, 5590), (1630, 5510, 4655)), 4,
    4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0098 : BasePool := (.leaf ⟨((-3505, -6446, 922), (3470,
    -2735, -5930), (5510, -2378, 4321)), 4, 5, 11,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0099 : BasePool := (.node gPool3p76_pool76_part_0097
    gPool3p76_pool76_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0100 : BasePool := (.node gPool3p76_pool76_part_0096
    gPool3p76_pool76_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0101 : BasePool := (.leaf ⟨((5665, -3502, -3214), (-1870,
    -6239, 3502), (-4370, -1870,
    -5665)), 4, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0102 : BasePool := (.leaf ⟨((7295, -1190, -230), (-230,
    -2737, 6866), (-1190, -6766,
    -2737)), 4, 6, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0103 : BasePool := (.node gPool3p76_pool76_part_0101
    gPool3p76_pool76_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0104 : BasePool := (.leaf ⟨((545, -6890, -2630), (6970,
    1343, -2074), (2410,
    -2326, 6593)), 4, 6, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0105 : BasePool := (.leaf ⟨((-2639, 5902, -3590), (290,
    -3745, -6370), (-6902,
    -2414, 1105)), 1, 4, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0106 : BasePool := (.node gPool3p76_pool76_part_0104
    gPool3p76_pool76_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0107 : BasePool := (.node gPool3p76_pool76_part_0103
    gPool3p76_pool76_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0108 : BasePool := (.node gPool3p76_pool76_part_0100
    gPool3p76_pool76_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0109 : BasePool := (.leaf ⟨((-1105, 5378, -4954), (-7310,
    -929, 622), (-170, 4990, 5455)), 1, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0110 : BasePool := (.leaf ⟨((5345, -3010, -4130), (-3262,
    2591,
    -6110), (3934, 6238, 545)), 2, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0111 : BasePool := (.node gPool3p76_pool76_part_0109
    gPool3p76_pool76_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0112 : BasePool := (.leaf ⟨((-625, -5150, -5270), (7358,
    -719,
    -170), (-394, -5258, 5185)), 4, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0113 : BasePool := (.leaf ⟨((4705, 1870, 5390), (286,
    -7055,
    2198),
    (5698, -1190, -4561)), 2, 2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0114 : BasePool := (.node gPool3p76_pool76_part_0112
    gPool3p76_pool76_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0115 : BasePool := (.node gPool3p76_pool76_part_0111
    gPool3p76_pool76_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0116 : BasePool := (.leaf ⟨((6545, -290, 3430), (1870,
    -5887, -4066), (2890, 4466, -5137)), 4, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0117 : BasePool := (.leaf ⟨((833, 7106, 1870), (4994,
    833,
    -5390), (-5390, 1870, -4705)), 2, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0118 : BasePool := (.node gPool3p76_pool76_part_0116
    gPool3p76_pool76_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0119 : BasePool := (.leaf ⟨((-5215, -5062, 1366), (4970,
    -4159, 3562), (-1670, 3430, 6335)), 2, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0120 : BasePool := (.leaf ⟨((-7105, 2030, -290), (-2050,
    -7057, 826), (-50, 874, 7343)), 2, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0121 : BasePool := (.node gPool3p76_pool76_part_0119
    gPool3p76_pool76_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0122 : BasePool := (.node gPool3p76_pool76_part_0118
    gPool3p76_pool76_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0123 : BasePool := (.node gPool3p76_pool76_part_0115
    gPool3p76_pool76_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0124 : BasePool := (.node gPool3p76_pool76_part_0108
    gPool3p76_pool76_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0125 : BasePool := (.node gPool3p76_pool76_part_0093
    gPool3p76_pool76_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0126 : BasePool := (.node gPool3p76_pool76_part_0062
    gPool3p76_pool76_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0127 : BasePool := (.leaf ⟨((833, -7106, 1870), (-4994,
    833,
    5390), (-5390, -1870, -4705)), 4, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0128 : BasePool := (.leaf ⟨((5903, -3746, 2410), (754,
    -3103, -6670), (4390, 5570, -2095)), 4, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0129 : BasePool := (.node gPool3p76_pool76_part_0127
    gPool3p76_pool76_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0130 : BasePool := (.leaf ⟨((-1105, 3250, 6550), (7310,
    337,
    1066), (170, 6634, -3263)), 4, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0131 : BasePool := (.leaf ⟨((2015, 6358, -3194), (-6970,
    2431, 442), (1430, 2890, 6655)), 4, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0132 : BasePool := (.node gPool3p76_pool76_part_0130
    gPool3p76_pool76_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0133 : BasePool := (.node gPool3p76_pool76_part_0129
    gPool3p76_pool76_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0134 : BasePool := (.leaf ⟨((-625, 5270, 5150), (-394,
    -5185, 5258), (7358, 170, 719)), 1, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0135 : BasePool := (.leaf ⟨((-7295, -782, -926), (1010,
    -799, -7282), (670, -7310, 895)), 1, 5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0136 : BasePool := (.node gPool3p76_pool76_part_0134
    gPool3p76_pool76_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0137 : BasePool := (.leaf ⟨((-3361, -6298, -1930), (6550,
    -3425, -230), (-698, -1814, 7135)), 1, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0138 : BasePool := (.leaf ⟨((-2815, -5770, -3670),
    (-6442,
    3569, -670), (2294, 2942, -6385)), 1, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0139 : BasePool := (.node gPool3p76_pool76_part_0137
    gPool3p76_pool76_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0140 : BasePool := (.node gPool3p76_pool76_part_0136
    gPool3p76_pool76_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0141 : BasePool := (.node gPool3p76_pool76_part_0133
    gPool3p76_pool76_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0142 : BasePool := (.leaf ⟨((769, -6650, 3142), (-7258,
    -175, 1406), (-1190, -3230, -6545)), 1, 2,
    5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0143 : BasePool := (.leaf ⟨((-4607, 4930, -3026), (3950,
    -145, -6250), (-4226, -5510, -2543)), 1, 2, 15,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0144 : BasePool := (.node gPool3p76_pool76_part_0142
    gPool3p76_pool76_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0145 : BasePool := (.leaf ⟨((-5375, 4894, -1358), (-4270,
    -5425, -2650), (-2750, -1142, 6769)), 1, 5,
    6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0146 : BasePool := (.leaf ⟨((1855, -4010, -5930), (-6650,
    -3233, 106), (-2650, 5306, -4417)), 1, 5, 11,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0147 : BasePool := (.node gPool3p76_pool76_part_0145
    gPool3p76_pool76_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0148 : BasePool := (.node gPool3p76_pool76_part_0144
    gPool3p76_pool76_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0149 : BasePool := (.leaf ⟨((4945, 5110, 2030), (-518,
    3151,
    -6670), (-5474, 4318, 2465)), 2,
    1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0150 : BasePool := (.leaf ⟨((2431, 6358, -2890), (4250,
    -3775, -4730), (-5542, -106, -4895)), 2, 1, 18,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0151 : BasePool := (.node gPool3p76_pool76_part_0149
    gPool3p76_pool76_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0152 : BasePool := (.leaf ⟨((3313, 6610, 134), (-6530,
    3295,
    -1090), (-1034, 370, 7313)), 2, 2, 9,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0153 : BasePool := (.leaf ⟨((3409, 4990, 4262), (2062,
    3745,
    -6034), (-6230, 3970, 335)), 2, 2, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0154 : BasePool := (.node gPool3p76_pool76_part_0152
    gPool3p76_pool76_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0155 : BasePool := (.node gPool3p76_pool76_part_0151
    gPool3p76_pool76_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0156 : BasePool := (.node gPool3p76_pool76_part_0148
    gPool3p76_pool76_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0157 : BasePool := (.node gPool3p76_pool76_part_0141
    gPool3p76_pool76_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0158 : BasePool := (.leaf ⟨((5375, 5066, -362), (4730,
    -5185, -2330), (-1850, 1462,
    -7009)), 2, 5, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0159 : BasePool := (.leaf ⟨((4783, -4006, 3970), (-1594,
    4033, 5990), (-5410, -4730,
    1745)), 3, 1, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0160 : BasePool := (.node gPool3p76_pool76_part_0158
    gPool3p76_pool76_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0161 : BasePool := (.leaf ⟨((-1679, -6022, -3950),
    (-4790,
    -2095, 5230), (-5378,
    3746, -3425)), 3, 1, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0162 : BasePool := (.leaf ⟨((3185, 6670, 230), (5474,
    -2465,
    -4318), (-3818, 2030,
    -5999)), 3, 2, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0163 : BasePool := (.node gPool3p76_pool76_part_0161
    gPool3p76_pool76_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0164 : BasePool := (.node gPool3p76_pool76_part_0160
    gPool3p76_pool76_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0165 : BasePool := (.leaf ⟨((4145, 5950, -1450), (-5410,
    2737, -4234),
    (-2870, 3434, 5887)), 3, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0166 : BasePool := (.leaf ⟨((5615, -4802, 314), (-4130,
    -4561, 4102), (-2470,
    -3290, -6145)), 3, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0167 : BasePool := (.node gPool3p76_pool76_part_0165
    gPool3p76_pool76_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0168 : BasePool := (.leaf ⟨((1615, -7174, -782), (-7030,
    -1745, 1490),
    (-1630, 418, -7201)), 3, 5, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0169 : BasePool := (.leaf ⟨((-929, 5378, -4990), (7310,
    1105, -170), (622,
    -4954, -5455)), 4, 1, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0170 : BasePool := (.node gPool3p76_pool76_part_0168
    gPool3p76_pool76_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0171 : BasePool := (.node gPool3p76_pool76_part_0167
    gPool3p76_pool76_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0172 : BasePool := (.node gPool3p76_pool76_part_0164
    gPool3p76_pool76_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0173 : BasePool := (.leaf ⟨((4193, -890, -6026), (-1190,
    7055, -1870), (5974, 2030, 3857)), 4, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0174 : BasePool := (.leaf ⟨((3409, -4990, 4262), (-2062,
    3745,
    6034), (-6230, -3970, 335)), 4, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0175 : BasePool := (.node gPool3p76_pool76_part_0173
    gPool3p76_pool76_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0176 : BasePool := (.leaf ⟨((5857, 890, 4426), (-4010,
    -2305,
    5770), (2074, -6970, -1343)), 3, 2, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0177 : BasePool := (.leaf ⟨((-3745, -5270, 3590), (1610,
    3247, 6446),
    (-6170, 4046, -497)), 3, 5, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0178 : BasePool := (.node gPool3p76_pool76_part_0176
    gPool3p76_pool76_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0179 : BasePool := (.node gPool3p76_pool76_part_0175
    gPool3p76_pool76_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0180 : BasePool := (.leaf ⟨((-3551, 3782, 5270), (-5270,
    -5185, 170), (3782, -3674, 5185)), 4, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0181 : BasePool := (.leaf ⟨((4415, 1870, -5630), (4846,
    -5185,
    2078), (-3422, -4930, -4321)), 4, 2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0182 : BasePool := (.node gPool3p76_pool76_part_0180
    gPool3p76_pool76_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0183 : BasePool := (.leaf ⟨((-4495, -5270, 2590), (-406,
    -2975, -6758), (5858, -4250, 1519)), 4, 2, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0184 : BasePool := (.leaf ⟨((-7295, 782, 926), (-1010,
    -799,
    -7282), (-670, -7310, 895)), 4, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0185 : BasePool := (.node gPool3p76_pool76_part_0183
    gPool3p76_pool76_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0186 : BasePool := (.node gPool3p76_pool76_part_0182
    gPool3p76_pool76_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0187 : BasePool := (.node gPool3p76_pool76_part_0179
    gPool3p76_pool76_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0188 : BasePool := (.node gPool3p76_pool76_part_0172
    gPool3p76_pool76_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0189 : BasePool := (.node gPool3p76_pool76_part_0157
    gPool3p76_pool76_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0190 : BasePool := (.leaf ⟨((5185, 4454, 2822), (-2330,
    -1615, 6830), (4730, -5678, 271)), 4, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0191 : BasePool := (.leaf ⟨((4223,
    2414, 5570), (-5986, 527, 4310), (1010, -6970, 2255)), 1, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0192 : BasePool := (.node gPool3p76_pool76_part_0190
    gPool3p76_pool76_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0193 : BasePool := (.leaf ⟨((4705,
    -3190, 4730), (4730, -1247, -5546), (3190, 6554, 1247)), 4, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0194 : BasePool := (.leaf ⟨((2465, -4930,
    4930), (-6862, -2641, 790), (1234, -4838, -5455)), 2, 1, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0195 : BasePool := (.node gPool3p76_pool76_part_0193
    gPool3p76_pool76_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0196 : BasePool := (.node gPool3p76_pool76_part_0192
    gPool3p76_pool76_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0197 : BasePool := (.leaf ⟨((5185, 5230, -670), (4318,
    -4751, -3670), (-3026, 2182, -6385)), 2, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0198 : BasePool := (.leaf ⟨((-2849, 6790, -682), (-6182,
    -2255, 3374), (2890, 1870, 6545)), 2, 2, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0199 : BasePool := (.node gPool3p76_pool76_part_0197
    gPool3p76_pool76_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0200 : BasePool := (.leaf ⟨((2305, -890, -6970), (6662,
    2609, 1870), (2234, -6862, 1615)), 2, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0201 : BasePool := (.leaf ⟨((-4369, 5042, 3190), (2210,
    -2305, 6670), (5542, 4894, -145)), 2, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0202 : BasePool := (.node gPool3p76_pool76_part_0200
    gPool3p76_pool76_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0203 : BasePool := (.node gPool3p76_pool76_part_0199
    gPool3p76_pool76_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0204 : BasePool := (.node gPool3p76_pool76_part_0196
    gPool3p76_pool76_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0205 : BasePool := (.leaf ⟨((6785, -2686, 1198), (1870,
    1615, -6970), (2270, 6698, 2161)), 2, 6, 3,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0206 : BasePool := (.leaf ⟨((-2641, 6862, -790), (4930,
    2465, 4930), (4838, 1234, -5455)), 3, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0207 : BasePool := (.node gPool3p76_pool76_part_0205
    gPool3p76_pool76_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0208 : BasePool := (.leaf ⟨((5311, -670, -5102), (-3298,
    5185, -4114), (3950, 5230, 3425)), 3, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0209 : BasePool := (.leaf ⟨((6959, -2030, -1462), (2338,
    6815, 1666), (890, -2030, 7055)), 3, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0210 : BasePool := (.node gPool3p76_pool76_part_0208
    gPool3p76_pool76_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0211 : BasePool := (.node gPool3p76_pool76_part_0207
    gPool3p76_pool76_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0212 : BasePool := (.leaf ⟨((2609, -6890, 638), (-362,
    545,
    7366), (-6910, -2630, -145)), 3, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0213 : BasePool := (.leaf ⟨((3409, -6562, 70), (-5650,
    -2975, -3730), (3338, 1666, -6385)), 3, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0214 : BasePool := (.node gPool3p76_pool76_part_0212
    gPool3p76_pool76_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0215 : BasePool := (.leaf ⟨((4879, -4522, -3230), (-5510,
    -4495, -2030), (-722, 3746, -6335)), 3, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0216 : BasePool := (.leaf ⟨((-497, 6446, -3590), (-4046,
    -3247, -5270), (-6170, 1610, 3745)), 3, 4, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0217 : BasePool := (.node gPool3p76_pool76_part_0215
    gPool3p76_pool76_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0218 : BasePool := (.node gPool3p76_pool76_part_0214
    gPool3p76_pool76_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0219 : BasePool := (.node gPool3p76_pool76_part_0211
    gPool3p76_pool76_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0220 : BasePool := (.node gPool3p76_pool76_part_0204
    gPool3p76_pool76_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0221 : BasePool := (.leaf ⟨((4705, -3190, -4730), (-1738,
    -6641, 2750), (-5434, -638,
    -4975)), 3, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0222 : BasePool := (.leaf ⟨((4145, 3058, 5306), (-5410,
    4831, 1442), (-2870, -4690,
    4945)), 3, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0223 : BasePool := (.node gPool3p76_pool76_part_0221
    gPool3p76_pool76_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0224 : BasePool := (.leaf ⟨((-5185, 1870, 4930), (4702,
    -1489, 5510), (2386, 6998,
    -145)), 4, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0225 : BasePool := (.leaf ⟨((-2095, 4390, -5570), (7078,
    929, -1930), (-446, -5878,
    -4465)), 4, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0226 : BasePool := (.node gPool3p76_pool76_part_0224
    gPool3p76_pool76_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0227 : BasePool := (.node gPool3p76_pool76_part_0223
    gPool3p76_pool76_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0228 : BasePool := (.leaf ⟨((-1105, -3290, -6530), (6902,
    1711, -2030),
    (2414, -6398, 2815)), 4, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0229 : BasePool := (.leaf ⟨((5423, -4370, -2486), (-4930,
    -3905, -3890),
    (986, 4510, -5777)), 4, 2, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0230 : BasePool := (.node gPool3p76_pool76_part_0228
    gPool3p76_pool76_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0231 : BasePool := (.leaf ⟨((-2801, -3382, -5950), (6650,
    175,
    -3230), (1618, -6574, 2975)), 4, 4, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0232 : BasePool := (.leaf ⟨((-5249, 782, 5150), (-4930,
    1615, -5270),
    (-1682, -7174, -625)), 4, 4, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0233 : BasePool := (.node gPool3p76_pool76_part_0231
    gPool3p76_pool76_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0234 : BasePool := (.node gPool3p76_pool76_part_0230
    gPool3p76_pool76_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0235 : BasePool := (.node gPool3p76_pool76_part_0227
    gPool3p76_pool76_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0236 : BasePool := (.leaf ⟨((-4369, 5542, -2210),
    (-2410, -4145, -5630), (-5458, -2606, 4255)), 4, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0237 : BasePool := (.leaf ⟨((3631, 5042, 4010), (50,
    -4625, 5770), (6442, -2806, -2305)), 4, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0238 : BasePool := (.node gPool3p76_pool76_part_0236
    gPool3p76_pool76_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0239 : BasePool := (.leaf ⟨((-4367, 4706, -3670),
    (5794, 4433, -1210), (1430, -3590, -6305)), 4, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0240 : BasePool := (.leaf ⟨((545, 7366, -362), (-2630,
    -145, -6910), (-6890, 638, 2609)), 4, 5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0241 : BasePool := (.node gPool3p76_pool76_part_0239
    gPool3p76_pool76_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0242 : BasePool := (.node gPool3p76_pool76_part_0238
    gPool3p76_pool76_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0243 : BasePool := (.leaf ⟨((-3505, -5930,
    -2690), (5510, -1073, -4814), (3470, -4286, 4927)), 4, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0244 : BasePool := (.leaf ⟨((-5215, -1366,
    5062), (1670, 6335, 3430), (-4970, 3562, -4159)), 2, 5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0245 : BasePool := (.node gPool3p76_pool76_part_0243
    gPool3p76_pool76_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0246 : BasePool := (.leaf ⟨((625, 394,
    7358), (5270, -5185, -170), (5150, 5258, -719)), 2, 6, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0247 : BasePool := (.leaf ⟨((3281, 1870, -6358),
    (1342, -7135, -1406), (-6490, -530, -3505)), 3, 3, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0248 : BasePool := (.node gPool3p76_pool76_part_0246
    gPool3p76_pool76_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0249 : BasePool := (.node gPool3p76_pool76_part_0245
    gPool3p76_pool76_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0250 : BasePool := (.node gPool3p76_pool76_part_0242
    gPool3p76_pool76_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0251 : BasePool := (.node gPool3p76_pool76_part_0235
    gPool3p76_pool76_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0252 : BasePool := (.node gPool3p76_pool76_part_0220
    gPool3p76_pool76_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0253 : BasePool := (.node gPool3p76_pool76_part_0189
    gPool3p76_pool76_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0254 : BasePool := (.node gPool3p76_pool76_part_0126
    gPool3p76_pool76_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0255 : BasePool := (.leaf ⟨((-671, -6670, -3122), (-5678,
    2465, -4046), (4690, 2030,
    -5345)), 3, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0256 : BasePool := (.leaf ⟨((1055, -7190, 1370), (4090,
    1727, 5914), (-6070, -86, 4223)),
    3, 6, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0257 : BasePool := (.node gPool3p76_pool76_part_0255
    gPool3p76_pool76_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0258 : BasePool := (.leaf ⟨((4879, 722, -5510), (3230,
    -6335, 2030), (-4522, -3746,
    -4495)), 3, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0259 : BasePool := (.leaf ⟨((5537, 4334, 2290), (1666,
    -4913, 5270), (4610, -3430,
    -4655)), 2, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0260 : BasePool := (.node gPool3p76_pool76_part_0258
    gPool3p76_pool76_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0261 : BasePool := (.node gPool3p76_pool76_part_0257
    gPool3p76_pool76_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0262 : BasePool := (.leaf ⟨((-401, 4682, -5710), (7190,
    -1055, -1370),
    (-1682, -5626, -4495)), 4, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0263 : BasePool := (.leaf ⟨((2737, 6530, -2134), (5950,
    -1105, 4250),
    (3434, -3290, -5663)), 4, 2, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0264 : BasePool := (.node gPool3p76_pool76_part_0262
    gPool3p76_pool76_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0265 : BasePool := (.leaf ⟨((-2975, 6770, 50), (-1666,
    -785,
    7162),
    (6562, 2870, 1841)), 4, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0266 : BasePool := (.leaf ⟨((4879, 3230, -4522), (-722,
    6335, 3746), (5510,
    -2030, 4495)), 4, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0267 : BasePool := (.node gPool3p76_pool76_part_0265
    gPool3p76_pool76_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0268 : BasePool := (.node gPool3p76_pool76_part_0264
    gPool3p76_pool76_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0269 : BasePool := (.node gPool3p76_pool76_part_0261
    gPool3p76_pool76_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0270 : BasePool := (.leaf ⟨((-5425, -442, -5006), (-3850,
    -4369, 4558), (-3230, 5950, 2975)), 2, 5, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0271 : BasePool := (.leaf ⟨((3915, 1380, 6120), (-348,
    -7155,
    1836), (6264, -1260, -3723)), 0, 2, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0272 : BasePool := (.node gPool3p76_pool76_part_0270
    gPool3p76_pool76_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0273 : BasePool := (.leaf ⟨((-3857, -5510, 3074), (5590,
    -4655, -1330), (2926, 1630, 6593)), 2, 2, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0274 : BasePool := (.leaf ⟨((3137, -6370, -2066), (4990,
    3745,
    -3970), (4466, 290, 5887)), 2, 3, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0275 : BasePool := (.node gPool3p76_pool76_part_0273
    gPool3p76_pool76_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0276 : BasePool := (.node gPool3p76_pool76_part_0272
    gPool3p76_pool76_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0277 : BasePool := (.leaf ⟨((3137, -4990, -4466),
    (-6370, -3745, -290), (-2066, 3970, -5887)), 2, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0278 : BasePool := (.leaf ⟨((-2207, -2774, -6490),
    (-6326, 3793, 530), (3130, 5710, -3505)), 2, 4, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0279 : BasePool := (.node gPool3p76_pool76_part_0277
    gPool3p76_pool76_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0280 : BasePool := (.leaf ⟨((3247, -4930,
    -4454), (-1090, 4495, -5770), (6554, 3190, 1247)), 3, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0281 : BasePool := (.leaf ⟨((1265, 6070, -4030),
    (-7286, 1055, -698), (2, 4090, 6161)), 3, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0282 : BasePool := (.node gPool3p76_pool76_part_0280
    gPool3p76_pool76_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0283 : BasePool := (.node gPool3p76_pool76_part_0279
    gPool3p76_pool76_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0284 : BasePool := (.node gPool3p76_pool76_part_0276
    gPool3p76_pool76_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0285 : BasePool := (.node gPool3p76_pool76_part_0269
    gPool3p76_pool76_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0286 : BasePool := (.leaf ⟨((-5263, -3470, 3866), (-1150,
    6145, 3950), (-5066, 2210, -4913)), 3, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0287 : BasePool := (.leaf ⟨((4625, 2350, 5270), (-3502,
    6511, 170), (-4586, -2602, 5185)), 3, 4, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0288 : BasePool := (.node gPool3p76_pool76_part_0286
    gPool3p76_pool76_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0289 : BasePool := (.leaf ⟨((3857, -6026, -1870), (-5974,
    -4193, 1190), (-2030, 890, -7055)), 3, 4, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0290 : BasePool := (.leaf ⟨((5713, 2234, 4130), (4234,
    -5263, -3010), (2030, 4690, -5345)), 4, 1, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0291 : BasePool := (.node gPool3p76_pool76_part_0289
    gPool3p76_pool76_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0292 : BasePool := (.node gPool3p76_pool76_part_0288
    gPool3p76_pool76_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0293 : BasePool := (.leaf ⟨((-7183, -1190, 1294), (-470,
    6545, 3410), (-1694, 3230, -6433)), 4, 3, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0294 : BasePool := (.leaf ⟨((-6593, -1630, -2926),
    (-1330,
    -4655, 5590), (-3074, 5510, 3857)), 4, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0295 : BasePool := (.node gPool3p76_pool76_part_0293
    gPool3p76_pool76_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0296 : BasePool := (.leaf ⟨((7327, 614, -790), (986,
    -5423,
    4930), (-170, -4990, -5455)), 4, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0297 : BasePool := (.leaf ⟨((-7327, -170, 986), (950,
    1105,
    7250), (-314, 7310, -1073)), 3, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0298 : BasePool := (.node gPool3p76_pool76_part_0296
    gPool3p76_pool76_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0299 : BasePool := (.node gPool3p76_pool76_part_0295
    gPool3p76_pool76_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0300 : BasePool := (.node gPool3p76_pool76_part_0292
    gPool3p76_pool76_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0301 : BasePool := (.leaf ⟨((-4495, -5390, 2330), (5858,
    -4319, 1310), (406, 2642, 6895)), 3, 4, 7,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0302 : BasePool := (.leaf ⟨((2095, 4790, -5230), (6022,
    1679, 3950), (3746, -5378, -3425)), 4, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0303 : BasePool := (.node gPool3p76_pool76_part_0301
    gPool3p76_pool76_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0304 : BasePool := (.leaf ⟨((-5329, -5122, -230), (4990,
    -5105, -1930), (1178, -1546, 7135)), 2, 1, 16,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0305 : BasePool := (.leaf ⟨((-1265, -4370, -5830), (418,
    -5951, 4370), (-7274, 418, 1265)), 2, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0306 : BasePool := (.node gPool3p76_pool76_part_0304
    gPool3p76_pool76_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0307 : BasePool := (.node gPool3p76_pool76_part_0303
    gPool3p76_pool76_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0308 : BasePool := (.leaf ⟨((2975, 2650, 6230), (-2822,
    6671, -1490), (-6154, -1778, 3695)), 3, 4,
    17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0309 : BasePool := (.leaf ⟨((1601, 5930, -4118), (-1882,
    4415, 5626), (6970, -170, 2465)), 2, 3, 13,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0310 : BasePool := (.node gPool3p76_pool76_part_0308
    gPool3p76_pool76_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0311 : BasePool := (.leaf ⟨((2465, 6902, -986), (-6230,
    1711, -3598), (-3130, 2030, 6385)), 2, 6, 7,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0312 : BasePool := (.leaf ⟨((5375, 1766, 4762), (4730,
    785,
    -5630), (-1850, 7138, -559)), 2, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0313 : BasePool := (.node gPool3p76_pool76_part_0311
    gPool3p76_pool76_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0314 : BasePool := (.node gPool3p76_pool76_part_0310
    gPool3p76_pool76_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0315 : BasePool := (.node gPool3p76_pool76_part_0307
    gPool3p76_pool76_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0316 : BasePool := (.node gPool3p76_pool76_part_0300
    gPool3p76_pool76_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0317 : BasePool := (.node gPool3p76_pool76_part_0285
    gPool3p76_pool76_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0318 : BasePool := (.leaf ⟨((271, -2822, 6830), (4730,
    -5185, -2330), (5678,
    4454, 1615)), 2, 1, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0319 : BasePool := (.leaf ⟨((-3953, 5846, 2210), (-6154,
    -4097, -170), (1090, -1930,
    7055)), 4, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0320 : BasePool := (.node gPool3p76_pool76_part_0318
    gPool3p76_pool76_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0321 : BasePool := (.leaf ⟨((-1, -7310, -1118), (1118,
    1105,
    -7226), (7310, -170,
    1105)), 4, 2, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0322 : BasePool := (.leaf ⟨((-1055, -6110, -4030), (6890,
    545, -2630), (2470, -4130,
    5615)), 2, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0323 : BasePool := (.node gPool3p76_pool76_part_0321
    gPool3p76_pool76_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0324 : BasePool := (.node gPool3p76_pool76_part_0320
    gPool3p76_pool76_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0325 : BasePool := (.leaf ⟨((6511, 3298, -1190), (-3502,
    6239, -1870),
    (170, 2210, 7055)), 1, 1, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0326 : BasePool := (.leaf ⟨((97, -7250, -1454), (7390,
    145,
    -230), (254, -1450,
    7247)), 1, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0327 : BasePool := (.node gPool3p76_pool76_part_0325
    gPool3p76_pool76_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0328 : BasePool := (.leaf ⟨((833, -1870, 7106), (5390,
    -4705, -1870), (4994, 5390,
    833)), 1, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0329 : BasePool := (.leaf ⟨((-6607, -3190, 926), (-1370,
    4495, 5710), (-3026, 4930, -4607)),
    1, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0330 : BasePool := (.node gPool3p76_pool76_part_0328
    gPool3p76_pool76_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0331 : BasePool := (.node gPool3p76_pool76_part_0327
    gPool3p76_pool76_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0332 : BasePool := (.node gPool3p76_pool76_part_0324
    gPool3p76_pool76_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0333 : BasePool := (.leaf ⟨((-401, 5710, -4682), (1682,
    -4495, -5626),
    (-7190, -1370, -1055)), 1, 3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0334 : BasePool := (.leaf ⟨((6433, 2806, -2330), (-2506,
    6833, 1310),
    (2650, -350, 6895)), 1, 4, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0335 : BasePool := (.node gPool3p76_pool76_part_0333
    gPool3p76_pool76_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0336 : BasePool := (.leaf ⟨((-5887, -4234, -1450), (3434,
    -2737,
    -5950), (2870, -5410, 4145)), 1, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0337 : BasePool := (.leaf ⟨((4255, -6026, -518), (5830,
    4255,
    -1610), (1610, 518, 7199)), 1, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0338 : BasePool := (.node gPool3p76_pool76_part_0336
    gPool3p76_pool76_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0339 : BasePool := (.node gPool3p76_pool76_part_0335
    gPool3p76_pool76_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0340 : BasePool := (.leaf ⟨((5713, 4390, -1666),
    (-1450, 4145, 5950), (4466, -4270, 4063)), 2, 2, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0341 : BasePool := (.leaf ⟨((3631, -50, -6442), (5042,
    4625, 2806), (4010, -5770, 2305)), 2, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0342 : BasePool := (.node gPool3p76_pool76_part_0340
    gPool3p76_pool76_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0343 : BasePool := (.leaf ⟨((-3695, -5410, 3430),
    (-6398, 3311, -1670), (-314, -3802, -6335)), 3, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0344 : BasePool := (.leaf ⟨((-4769, -5650, 142), (958,
    -625, 7306), (-5570, 4730, 1135)), 3, 3, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0345 : BasePool := (.node gPool3p76_pool76_part_0343
    gPool3p76_pool76_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0346 : BasePool := (.node gPool3p76_pool76_part_0342
    gPool3p76_pool76_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0347 : BasePool := (.node gPool3p76_pool76_part_0339
    gPool3p76_pool76_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0348 : BasePool := (.node gPool3p76_pool76_part_0332
    gPool3p76_pool76_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0349 : BasePool := (.leaf ⟨((-143, 5474, -4970), (-2926,
    -4607, -4990), (-6790, 1870, 2255)), 3, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0350 : BasePool := (.leaf ⟨((145, 230, -7390), (6554,
    -3425,
    22), (-3422, -6550, -271)), 4, 2, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0351 : BasePool := (.node gPool3p76_pool76_part_0349
    gPool3p76_pool76_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0352 : BasePool := (.leaf ⟨((5903, -50, -4454), (3250,
    5105,
    4250), (3046, -5350, 4097)), 4, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0353 : BasePool := (.leaf ⟨((2639,
    6070, 3298), (-6902, 2465, 986), (-290, -3430, 6545)), 4, 3, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0354 : BasePool := (.node gPool3p76_pool76_part_0352
    gPool3p76_pool76_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0355 : BasePool := (.node gPool3p76_pool76_part_0351
    gPool3p76_pool76_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0356 : BasePool := (.leaf ⟨((-2575, 5746, -3878), (5230,
    -1105, -5110), (-4550, -4522, -3679)), 4, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0357 : BasePool := (.leaf ⟨((-483, 720, -7344), (-7344,
    -765, 408), (-720, 7320, 765)), 0, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0358 : BasePool := (.node gPool3p76_pool76_part_0356
    gPool3p76_pool76_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0359 : BasePool := (.leaf ⟨((3857, 5726, -2650), (-3074,
    -1007, -6650), (-5510, 4570, 1855)), 1, 1, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0360 : BasePool := (.leaf ⟨((-5777, 4486, 1090), (4586,
    5777, 530), (-530, 1090, -7295)), 1, 4, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0361 : BasePool := (.node gPool3p76_pool76_part_0359
    gPool3p76_pool76_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0362 : BasePool := (.node gPool3p76_pool76_part_0358
    gPool3p76_pool76_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0363 : BasePool := (.node gPool3p76_pool76_part_0355
    gPool3p76_pool76_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0364 : BasePool := (.leaf ⟨((-5887, -1450, 4234), (-2870,
    -4145, -5410), (3434, -5950, 2737)), 2, 2, 11,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0365 : BasePool := (.leaf ⟨((4223, -5570, 2414), (1010,
    -2255, -6970), (5986, 4310, -527)), 3, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0366 : BasePool := (.node gPool3p76_pool76_part_0364
    gPool3p76_pool76_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0367 : BasePool := (.leaf ⟨((6895, 2330, -1310), (-406,
    4495, 5858), (2642, -5390, 4319)), 3, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0368 : BasePool := (.leaf ⟨((-4255, 5930, 1190), (-5146,
    -2785, -4522), (-3178, -3430, 5729)), 1, 3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0369 : BasePool := (.node gPool3p76_pool76_part_0367
    gPool3p76_pool76_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0370 : BasePool := (.node gPool3p76_pool76_part_0366
    gPool3p76_pool76_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0371 : BasePool := (.leaf ⟨((5249, -3190, 4118), (2182,
    6655, 2374), (-4730, -470, 5665)), 1, 3,
    16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0372 : BasePool := (.leaf ⟨((6767, -2630, 1406), (1450,
    -145, -7250), (2606, 6910, 383)), 3, 2, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0373 : BasePool := (.node gPool3p76_pool76_part_0371
    gPool3p76_pool76_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0374 : BasePool := (.leaf ⟨((4465, -3170, -4970), (3298,
    6511, -1190), (4886, -1498, 5345)), 1, 4, 15,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0375 : BasePool := (.leaf ⟨((6145, 1450, 3850), (-3290,
    5887, 3034), (-2470, -4234, 5537)), 1, 6, 15,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0376 : BasePool := (.node gPool3p76_pool76_part_0374
    gPool3p76_pool76_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0377 : BasePool := (.node gPool3p76_pool76_part_0373
    gPool3p76_pool76_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0378 : BasePool := (.node gPool3p76_pool76_part_0370
    gPool3p76_pool76_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0379 : BasePool := (.node gPool3p76_pool76_part_0363
    gPool3p76_pool76_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0380 : BasePool := (.node gPool3p76_pool76_part_0348
    gPool3p76_pool76_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0381 : BasePool := (.node gPool3p76_pool76_part_0317
    gPool3p76_pool76_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0382 : BasePool := (.leaf ⟨((1327, 3514, -6370), (-4186,
    -4927, -3590), (-5950, 4250, 1105)), 2, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0383 : BasePool := (.leaf ⟨((-335, 7030, -2270), (-2602,
    -2239, -6550), (-6914, 502, 2575)), 1, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0384 : BasePool := (.node gPool3p76_pool76_part_0382
    gPool3p76_pool76_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0385 : BasePool := (.leaf ⟨((-4607, 2926, 4990),
    (-5474, -143, -4970), (-1870, -6790, 2255)), 1, 4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0386 : BasePool := (.leaf ⟨((5185, -4454, -2822),
    (2330, -1615, 6830), (-4730, -5678, 271)), 1, 5, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0387 : BasePool := (.node gPool3p76_pool76_part_0385
    gPool3p76_pool76_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0388 : BasePool := (.node gPool3p76_pool76_part_0384
    gPool3p76_pool76_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0389 : BasePool := (.leaf ⟨((3425, 6554,
    -22), (230, -145, -7390), (-6550, 3422, -271)), 1, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0390 : BasePool := (.leaf ⟨((-559, -5630, -4762),
    (7138, 785, -1766), (1850, -4730, 5375)), 3, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0391 : BasePool := (.node gPool3p76_pool76_part_0389
    gPool3p76_pool76_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0392 : BasePool := (.leaf ⟨((-1745, 6770, 2410),
    (-7166, -1825, -62), (538, -2350, 6991)), 3, 3, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0393 : BasePool := (.leaf ⟨((-6655, 3170, 590), (-2834,
    -5105, -4538), (-1538, -4310, 5809)), 1, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0394 : BasePool := (.node gPool3p76_pool76_part_0392
    gPool3p76_pool76_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0395 : BasePool := (.node gPool3p76_pool76_part_0391
    gPool3p76_pool76_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0396 : BasePool := (.node gPool3p76_pool76_part_0388
    gPool3p76_pool76_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0397 : BasePool := (.leaf ⟨((3295,
    -4262, -5066), (4790, 5441, -1462), (4570, -2630, 5185)), 1, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0398 : BasePool := (.leaf ⟨((7105, -2030,
    290), (1954, 6385, -3178), (622, 3130, 6671)), 2, 2, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0399 : BasePool := (.node gPool3p76_pool76_part_0397
    gPool3p76_pool76_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0400 : BasePool := (.leaf ⟨((6767, 2630,
    1406), (-1450, -145, 7250), (2606, -6910, 383)), 1, 2, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0401 : BasePool := (.leaf ⟨((-7183, 470, 1694),
    (1190, 6545, 3230), (-1294, 3410, -6433)), 1, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0402 : BasePool := (.node gPool3p76_pool76_part_0400
    gPool3p76_pool76_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0403 : BasePool := (.node gPool3p76_pool76_part_0399
    gPool3p76_pool76_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0404 : BasePool := (.leaf ⟨((3409, 4990,
    -4262), (2062, 3745, 6034), (6230, -3970, 335)), 1, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0405 : BasePool := (.leaf ⟨((-4159, -5062, 3430),
    (-4970, 5215, 1670), (-3562, -1366, -6335)), 2, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0406 : BasePool := (.node gPool3p76_pool76_part_0404
    gPool3p76_pool76_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0407 : BasePool := (.leaf ⟨((1105, 2210,
    6970), (-2942, -6319, 2470), (6694, -3142, -65)), 3, 4, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0408 : BasePool := (.leaf ⟨((-5215, -1670,
    -4970), (5242, -1519, -4990), (106, -7042, 2255)), 4, 1, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0409 : BasePool := (.node gPool3p76_pool76_part_0407
    gPool3p76_pool76_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0410 : BasePool := (.node gPool3p76_pool76_part_0406
    gPool3p76_pool76_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0411 : BasePool := (.node gPool3p76_pool76_part_0403
    gPool3p76_pool76_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0412 : BasePool := (.node gPool3p76_pool76_part_0396
    gPool3p76_pool76_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0413 : BasePool := (.leaf ⟨((-3023, -4814, -4730),
    (-4114,
    5423, -2890), (5350, 1450, -4895)), 1, 1, 13,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0414 : BasePool := (.leaf ⟨((-7183, 1190, -1294), (470,
    6545, 3410), (1694, 3230, -6433)), 1, 2, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0415 : BasePool := (.node gPool3p76_pool76_part_0413
    gPool3p76_pool76_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0416 : BasePool := (.leaf ⟨((-1183, 290, -7294), (-2050,
    -7105, 50), (-7006, 2030, 1217)), 1, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0417 : BasePool := (.leaf ⟨((-895, 6830, 2690), (3134,
    -2095, 6362), (6638, 1910, -2641)), 1, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0418 : BasePool := (.node gPool3p76_pool76_part_0416
    gPool3p76_pool76_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0419 : BasePool := (.node gPool3p76_pool76_part_0415
    gPool3p76_pool76_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0420 : BasePool := (.leaf ⟨((-1745, 3970, -5990), (3026,
    -5185, -4318), (-6518, -3470, -401)), 1, 3, 10,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0421 : BasePool := (.leaf ⟨((-5825, -230, -4550), (4186,
    -3185, -5198), (-1798, -6670, 2639)), 1, 3, 15,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0422 : BasePool := (.node gPool3p76_pool76_part_0420
    gPool3p76_pool76_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0423 : BasePool := (.leaf ⟨((5185, -2630, 4570), (4454,
    5615, -1822), (-2822, 4030, 5521)), 1, 3, 17,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0424 : BasePool := (.leaf ⟨((-271, 5678, 4730), (6830,
    -1615, 2330), (2822, 4454, -5185)), 1, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0425 : BasePool := (.node gPool3p76_pool76_part_0423
    gPool3p76_pool76_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0426 : BasePool := (.node gPool3p76_pool76_part_0422
    gPool3p76_pool76_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0427 : BasePool := (.node gPool3p76_pool76_part_0419
    gPool3p76_pool76_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0428 : BasePool := (.leaf ⟨((3505, 5710, 3130), (-6082,
    1601, 3890), (2326, -4418, 5455)),
    1, 4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0429 : BasePool := (.leaf ⟨((-3247, 4046, 5270), (-6446,
    -497, -3590), (-1610, -6170, 3745)), 1, 4,
    15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0430 : BasePool := (.node gPool3p76_pool76_part_0428
    gPool3p76_pool76_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0431 : BasePool := (.leaf ⟨((-1919, 1258, -7030), (7030,
    1615, -1630), (1258, -7106, -1615)), 2,
    1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0432 : BasePool := (.leaf ⟨((-3103, 3470, 5746), (6670,
    2305, 2210), (-754, 6110, -4097)), 2, 2, 1,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0433 : BasePool := (.node gPool3p76_pool76_part_0431
    gPool3p76_pool76_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0434 : BasePool := (.node gPool3p76_pool76_part_0430
    gPool3p76_pool76_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0435 : BasePool := (.leaf ⟨((1135, 4270, 5930), (7294,
    -1025, -658), (442, 5950, -4369)), 2,
    2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0436 : BasePool := (.leaf ⟨((5423, -2890, 4114), (1450,
    -4895, -5350), (4814, 4730, -3023)), 2, 2, 15,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0437 : BasePool := (.node gPool3p76_pool76_part_0435
    gPool3p76_pool76_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0438 : BasePool := (.leaf ⟨((-1247, -6554, -3190),
    (-4454,
    3247, -4930), (5770, 1090, -4495)), 2, 4,
    10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0439 : BasePool := (.leaf ⟨((-1679, 6022, 3950), (4790,
    -2095, 5230), (5378, 3746, -3425)), 2, 4, 11,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0440 : BasePool := (.node gPool3p76_pool76_part_0438
    gPool3p76_pool76_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0441 : BasePool := (.node gPool3p76_pool76_part_0437
    gPool3p76_pool76_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0442 : BasePool := (.node gPool3p76_pool76_part_0434
    gPool3p76_pool76_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0443 : BasePool := (.node gPool3p76_pool76_part_0427
    gPool3p76_pool76_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0444 : BasePool := (.node gPool3p76_pool76_part_0412
    gPool3p76_pool76_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0445 : BasePool := (.leaf ⟨((-7135, 974, -1682), (-1870,
    -5185,
    4930), (-530, 5182, 5249)), 2, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0446 : BasePool := (.leaf ⟨((-4097, -5746, -2210), (4654,
    -1153,
    -5630), (4030, -4510, 4255)), 3, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0447 : BasePool := (.node gPool3p76_pool76_part_0445
    gPool3p76_pool76_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0448 : BasePool := (.leaf ⟨((-3983, -94, -6230), (-1406,
    7217,
    790), (6070, 1610, -3905)), 3, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0449 : BasePool := (.leaf ⟨((-5809, -3962, -2290), (4570,
    -5215,
    -2570), (-238, -3434, 6545)), 3, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0450 : BasePool := (.node gPool3p76_pool76_part_0448
    gPool3p76_pool76_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0451 : BasePool := (.node gPool3p76_pool76_part_0447
    gPool3p76_pool76_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0452 : BasePool := (.leaf ⟨((4561, -4102, -4130),
    (-3290, -6145, 2470), (-4802, 314, -5615)), 3, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0453 : BasePool := (.leaf ⟨((-7183, -1190, -1294),
    (-470, 6545, -3410), (1694, -3230, -6433)), 3, 2, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0454 : BasePool := (.node gPool3p76_pool76_part_0452
    gPool3p76_pool76_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0455 : BasePool := (.leaf ⟨((3247, -4930,
    -4454), (6050, 145, 4250), (-2746, -5510, 4097)), 3, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0456 : BasePool := (.leaf ⟨((-2689, -1610, 6698),
    (-1798, 7105, 986), (-6650, -1270, -2975)), 3, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0457 : BasePool := (.node gPool3p76_pool76_part_0455
    gPool3p76_pool76_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0458 : BasePool := (.node gPool3p76_pool76_part_0454
    gPool3p76_pool76_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0459 : BasePool := (.node gPool3p76_pool76_part_0451
    gPool3p76_pool76_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0460 : BasePool := (.leaf ⟨((961, -3190, -6602), (5098,
    -4495, 2914), (-5270, -4930, 1615)), 3, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0461 : BasePool := (.leaf ⟨((-4159, -6110, -238), (2338,
    -1855, 6766), (-5650, 3730, 2975)), 3, 3, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0462 : BasePool := (.node gPool3p76_pool76_part_0460
    gPool3p76_pool76_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0463 : BasePool := (.leaf ⟨((3409, -4990, -4262), (-2062,
    3745, -6034), (6230, 3970, 335)), 3, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0464 : BasePool := (.leaf ⟨((6335, -2030, 3230), (-1742,
    4031, 5950), (-3394, -5858, 2975)), 3, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0465 : BasePool := (.node gPool3p76_pool76_part_0463
    gPool3p76_pool76_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0466 : BasePool := (.node gPool3p76_pool76_part_0462
    gPool3p76_pool76_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0467 : BasePool := (.leaf ⟨((6719, -1142, 2870), (-1210,
    -7295, -70), (2842, -406, -6815)), 3, 4, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0468 : BasePool := (.leaf ⟨((-3505, 922, 6446), (5510,
    4321,
    2378), (-3470, 5930, -2735)), 3, 5, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0469 : BasePool := (.node gPool3p76_pool76_part_0467
    gPool3p76_pool76_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0470 : BasePool := (.leaf ⟨((-5185, 2602, 4586), (-170,
    -6511, 3502), (5270, 2350, 4625)), 3, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0471 : BasePool := (.leaf ⟨((-3695, -6154, -1778),
    (-6230,
    2975, 2650), (-1490, 2822, -6671)), 3, 6, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0472 : BasePool := (.node gPool3p76_pool76_part_0470
    gPool3p76_pool76_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0473 : BasePool := (.node gPool3p76_pool76_part_0469
    gPool3p76_pool76_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0474 : BasePool := (.node gPool3p76_pool76_part_0466
    gPool3p76_pool76_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0475 : BasePool := (.node gPool3p76_pool76_part_0459
    gPool3p76_pool76_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0476 : BasePool := (.leaf ⟨((785, 7138, 1766), (-5630,
    -559,
    4762), (4730, -1850, 5375)), 3,
    6, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0477 : BasePool := (.leaf ⟨((2639, -4550, -5198), (1798,
    5825, -4186), (6670, 230, 3185)), 4, 2, 9,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0478 : BasePool := (.node gPool3p76_pool76_part_0476
    gPool3p76_pool76_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0479 : BasePool := (.leaf ⟨((-2543, 5510, 4226), (-6250,
    145, -3950), (-3026, -4930, 4607)), 4, 2,
    10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0480 : BasePool := (.leaf ⟨((2465, 4930, 4930), (-6242,
    -769, 3890), (3106, -5458, 3905)), 4, 4, 15,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0481 : BasePool := (.node gPool3p76_pool76_part_0479
    gPool3p76_pool76_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0482 : BasePool := (.node gPool3p76_pool76_part_0478
    gPool3p76_pool76_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0483 : BasePool := (.leaf ⟨((-1105, -7226, -1118), (170,
    1105, -7310), (7310, -1118, 1)), 4,
    5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0484 : BasePool := (.leaf ⟨((-765, -6936, -2448), (7320,
    -477, -936), (720, -2520, 6915)), 0, 5, 8,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0485 : BasePool := (.node gPool3p76_pool76_part_0483
    gPool3p76_pool76_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0486 : BasePool := (.leaf ⟨((4417, 106, -5930), (-5306,
    -3233, -4010), (-2650, 6650, -1855)), 1, 1,
    10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0487 : BasePool := (.leaf ⟨((1057, 1450, 7174), (-1670,
    7105, -1190), (-7126, -1450, 1343)), 1, 3, 1,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0488 : BasePool := (.node gPool3p76_pool76_part_0486
    gPool3p76_pool76_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0489 : BasePool := (.node gPool3p76_pool76_part_0485
    gPool3p76_pool76_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0490 : BasePool := (.node gPool3p76_pool76_part_0482
    gPool3p76_pool76_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0491 : BasePool := (.leaf ⟨((-4895, 5542, 106), (-2890,
    -2431, -6358), (-4730, -4250,
    3775)), 1, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0492 : BasePool := (.leaf ⟨((3247, 1090, 6554), (4930,
    4495,
    -3190), (-4454, 5770, 1247)),
    2, 3, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0493 : BasePool := (.node gPool3p76_pool76_part_0491
    gPool3p76_pool76_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0494 : BasePool := (.leaf ⟨((145, 4894, -5542), (6670,
    2305,
    2210), (3190, -5042, -4369)),
    2, 6, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0495 : BasePool := (.leaf ⟨((2543, -3026, -6250), (-4226,
    4607, -3950), (5510, 4930, -145)), 3, 1,
    3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0496 : BasePool := (.node gPool3p76_pool76_part_0494
    gPool3p76_pool76_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0497 : BasePool := (.node gPool3p76_pool76_part_0493
    gPool3p76_pool76_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0498 : BasePool := (.leaf ⟨((527, -7310, 986), (-5410,
    -1055, -4930), (5014, -370,
    -5423)), 3, 2, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0499 : BasePool := (.leaf ⟨((5903, -4454, 50), (-3046,
    -4097, -5350), (3250, 4250, -5105)),
    3, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0500 : BasePool := (.node gPool3p76_pool76_part_0498
    gPool3p76_pool76_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0501 : BasePool := (.leaf ⟨((1745, 7174, 418), (-7030,
    1615,
    1630), (1490, -782, 7201)), 4,
    6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0502 : BasePool := (.leaf ⟨((6895, -1310, 2330), (2642,
    4319, -5390), (-406, 5858, 4495)), 2, 4, 7,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0503 : BasePool := (.node gPool3p76_pool76_part_0501
    gPool3p76_pool76_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0504 : BasePool := (.node gPool3p76_pool76_part_0500
    gPool3p76_pool76_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0505 : BasePool := (.node gPool3p76_pool76_part_0497
    gPool3p76_pool76_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0506 : BasePool := (.node gPool3p76_pool76_part_0490
    gPool3p76_pool76_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0507 : BasePool := (.node gPool3p76_pool76_part_0475
    gPool3p76_pool76_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0508 : BasePool := (.node gPool3p76_pool76_part_0444
    gPool3p76_pool76_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0509 : BasePool := (.node gPool3p76_pool76_part_0381
    gPool3p76_pool76_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p76_pool76_part_0510 : BasePool := (.node gPool3p76_pool76_part_0254
    gPool3p76_pool76_part_0509)

/-- Generated certificate root. -/
noncomputable def pool76 : BasePool := gPool3p76_pool76_part_0510

theorem pool76_ok : poolValid 17 29 dirs17 dirs29 pool76 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
