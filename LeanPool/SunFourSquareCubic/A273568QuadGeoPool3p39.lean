/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p39 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool39` for the quad geo pool3p39 case. -/
noncomputable abbrev gPool3p39_pool39_part_0000 : BasePool := (.leaf ⟨((785, -7138, 1766), (5630,
    -559, -4762), (4730, 1850, 5375)), 1, 5, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0001 : BasePool := (.leaf ⟨((145, 3190, 6670), (6250,
    -3617,
    1594), (3950, 5606, -2767)), 1, 5, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0002 : BasePool := (.node gPool3p39_pool39_part_0000
    gPool3p39_pool39_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0003 : BasePool := (.leaf ⟨((4895, -2050, 5150), (3410,
    -4303,
    -4954), (4370, 5654, -1903)), 1, 5, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0004 : BasePool := (.leaf ⟨((-335, -4262, 6034), (-6230,
    3409, 2062),
    (-3970, -4990, -3745)), 1, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0005 : BasePool := (.node gPool3p39_pool39_part_0003
    gPool3p39_pool39_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0006 : BasePool := (.node gPool3p39_pool39_part_0002
    gPool3p39_pool39_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0007 : BasePool := (.leaf ⟨((-3905, 4510, -4370), (-3890,
    -5777, -2486), (-4930, 986, 5423)), 1, 5, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0008 : BasePool := (.leaf ⟨((1825, -62, -7166), (2350,
    6991,
    538), (6770, -2410, 1745)), 1, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0009 : BasePool := (.node gPool3p39_pool39_part_0007
    gPool3p39_pool39_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0010 : BasePool := (.leaf ⟨((-2975, -986, -6698), (1270,
    7105,
    -1610), (6650, -1798, -2689)), 1, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0011 : BasePool := (.leaf ⟨((7055, -1870, 1190), (2030,
    3857,
    -5974), (890, 6026, 4193)), 1, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0012 : BasePool := (.node gPool3p39_pool39_part_0010
    gPool3p39_pool39_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0013 : BasePool := (.node gPool3p39_pool39_part_0009
    gPool3p39_pool39_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0014 : BasePool := (.node gPool3p39_pool39_part_0006
    gPool3p39_pool39_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0015 : BasePool := (.leaf ⟨((2465, -1234,
    -6862), (-4930, -5455, -790), (-4930, 4838, -2641)), 1, 5, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0016 : BasePool := (.leaf ⟨((-5185, -394,
    5258), (5270, -625, 5150), (170, 7358, 719)), 1, 5, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0017 : BasePool := (.node gPool3p39_pool39_part_0015
    gPool3p39_pool39_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0018 : BasePool := (.leaf ⟨((-2735, -782,
    6826), (-3730, -6001, -2182), (5770, -4250, 1825)), 1, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0019 : BasePool := (.leaf ⟨((3295, 3670,
    -5510), (4790, 2927, 4814), (4570, -5714, -1073)), 1, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0020 : BasePool := (.node gPool3p39_pool39_part_0018
    gPool3p39_pool39_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0021 : BasePool := (.node gPool3p39_pool39_part_0017
    gPool3p39_pool39_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0022 : BasePool := (.leaf ⟨((4145, 950, 6050), (-4730,
    5137,
    2434), (-3890, -5234, 3487)), 1, 6, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0023 : BasePool := (.leaf ⟨((-1615, -2686, 6698), (-6830,
    2785, -530), (-2330, -6302, -3089)), 1, 6, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0024 : BasePool := (.node gPool3p39_pool39_part_0022
    gPool3p39_pool39_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0025 : BasePool := (.leaf ⟨((6385, -3722, -254), (-1370,
    -1871, -7022), (3470, 6110, -2305)), 1, 6, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0026 : BasePool := (.leaf ⟨((-5345, 4438, -2534), (-5110,
    -4591, 2738), (70, 3730, 6385)), 1, 6, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0027 : BasePool := (.node gPool3p39_pool39_part_0025
    gPool3p39_pool39_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0028 : BasePool := (.node gPool3p39_pool39_part_0024
    gPool3p39_pool39_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0029 : BasePool := (.node gPool3p39_pool39_part_0021
    gPool3p39_pool39_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0030 : BasePool := (.node gPool3p39_pool39_part_0014
    gPool3p39_pool39_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0031 : BasePool := (.leaf ⟨((145, -3950, 6250), (6670,
    2767,
    1594), (-3190, 5606,
    3617)), 1, 6, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0032 : BasePool := (.leaf ⟨((65, -2206, 7058), (-6530,
    3295,
    1090), (-3470, -6242, -1919)),
    1, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0033 : BasePool := (.node gPool3p39_pool39_part_0031
    gPool3p39_pool39_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0034 : BasePool := (.leaf ⟨((-1105, 4250, -5950), (-5110,
    -4753, -2446), (-5230, 3746,
    3647)), 1, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0035 : BasePool := (.leaf ⟨((-895, -1150, 7250), (-2690,
    6847, 754), (-6830, -2546,
    -1247)), 1, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0036 : BasePool := (.node gPool3p39_pool39_part_0034
    gPool3p39_pool39_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0037 : BasePool := (.node gPool3p39_pool39_part_0033
    gPool3p39_pool39_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0038 : BasePool := (.leaf ⟨((5105, -1450, 5150), (-4310,
    3103, 5146),
    (-3170, -6554, 1297)), 1, 6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0039 : BasePool := (.leaf ⟨((2095, 2410, 6670), (-4390,
    5903, -754), (-5570,
    -3746, 3103)), 1, 6, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0040 : BasePool := (.node gPool3p39_pool39_part_0038
    gPool3p39_pool39_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0041 : BasePool := (.leaf ⟨((65, 1142, -7306), (6970,
    2431,
    442), (2470,
    -6890, -1055)), 1, 6, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0042 : BasePool := (.leaf ⟨((-3505, -2326, -6082), (3130,
    5455, -3890), (5710,
    -4418, -1601)), 1, 6, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0043 : BasePool := (.node gPool3p39_pool39_part_0041
    gPool3p39_pool39_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0044 : BasePool := (.node gPool3p39_pool39_part_0040
    gPool3p39_pool39_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0045 : BasePool := (.node gPool3p39_pool39_part_0037
    gPool3p39_pool39_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0046 : BasePool := (.leaf ⟨((-3505, -922, 6446), (-5510,
    4321, -2378), (-3470, -5930, -2735)), 1, 6, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0047 : BasePool := (.leaf ⟨((2975, 4022, -5446), (-4250,
    -3521, -4922), (-5270, 5110, 895)), 1, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0048 : BasePool := (.node gPool3p39_pool39_part_0046
    gPool3p39_pool39_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0049 : BasePool := (.leaf ⟨((-5185, -2602, 4586), (170,
    -6511, -3502), (5270, -2350, 4625)), 1, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0050 : BasePool := (.leaf ⟨((2465, 170, 6970), (4118,
    -6001,
    -1310), (5626, 4318, -2095)), 2, 1, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0051 : BasePool := (.node gPool3p39_pool39_part_0049
    gPool3p39_pool39_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0052 : BasePool := (.node gPool3p39_pool39_part_0048
    gPool3p39_pool39_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0053 : BasePool := (.leaf ⟨((-1327, -4186, 5950),
    (-3514, -4927, -4250), (6370, -3590, -1105)), 2, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0054 : BasePool := (.leaf ⟨((-4607, -3026, -4930),
    (926, -6607, 3190), (-5710, 1370, 4495)), 2, 1, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0055 : BasePool := (.node gPool3p39_pool39_part_0053
    gPool3p39_pool39_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0056 : BasePool := (.leaf ⟨((6545, -2890, 1870),
    (-2422, -6721, -1910), (2446, 1078, -6895)), 2, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0057 : BasePool := (.leaf ⟨((4417, 106, 5930), (-5306,
    -3233, 4010), (2650, -6650, -1855)), 2, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0058 : BasePool := (.node gPool3p39_pool39_part_0056
    gPool3p39_pool39_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0059 : BasePool := (.node gPool3p39_pool39_part_0055
    gPool3p39_pool39_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0060 : BasePool := (.node gPool3p39_pool39_part_0052
    gPool3p39_pool39_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0061 : BasePool := (.node gPool3p39_pool39_part_0045
    gPool3p39_pool39_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0062 : BasePool := (.node gPool3p39_pool39_part_0030
    gPool3p39_pool39_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0063 : BasePool := (.leaf ⟨((-3425, 6550, 230), (-22,
    -271,
    7390), (6554, 3422, 145)), 2, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0064 : BasePool := (.leaf ⟨((-2305, 6110, -3470), (7022,
    1871, -1370), (-254, -3722, -6385)), 2, 1, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0065 : BasePool := (.node gPool3p39_pool39_part_0063
    gPool3p39_pool39_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0066 : BasePool := (.leaf ⟨((3631, -5042, 4010), (-50,
    -4625, -5770), (6442, 2806, -2305)), 2, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0067 : BasePool := (.leaf ⟨((-847, 7154, -1670), (-6754,
    -97, 3010), (2890, 1870, 6545)), 2, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0068 : BasePool := (.node gPool3p39_pool39_part_0066
    gPool3p39_pool39_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0069 : BasePool := (.node gPool3p39_pool39_part_0065
    gPool3p39_pool39_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0070 : BasePool := (.leaf ⟨((3137, 4466, 4990), (-2066,
    5887, -3970), (-6370, 290, 3745)), 2, 1, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0071 : BasePool := (.leaf ⟨((-5249, 4618, -2410), (3190,
    145, -6670), (-4118, -5774, -2095)), 2, 1, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0072 : BasePool := (.node gPool3p39_pool39_part_0070
    gPool3p39_pool39_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0073 : BasePool := (.leaf ⟨((4913, 434, -5510), (1666,
    6913,
    2030), (5270, -2590, 4495)), 2, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0074 : BasePool := (.leaf ⟨((2975, -5650, 3730), (-238,
    -4159, -6110), (6766, 2338, -1855)), 2, 1, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0075 : BasePool := (.node gPool3p39_pool39_part_0073
    gPool3p39_pool39_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0076 : BasePool := (.node gPool3p39_pool39_part_0072
    gPool3p39_pool39_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0077 : BasePool := (.node gPool3p39_pool39_part_0069
    gPool3p39_pool39_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0078 : BasePool := (.leaf ⟨((-799, 6818, -2750), (5950,
    -1025, -4270), (-4318, -2674, -5375)), 2,
    1, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0079 : BasePool := (.leaf ⟨((4783, 3970, -4006), (-5410,
    1745, -4730), (-1594, 5990, 4033)), 2, 2, 9,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0080 : BasePool := (.node gPool3p39_pool39_part_0078
    gPool3p39_pool39_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0081 : BasePool := (.leaf ⟨((-2255, -5570, 4310), (6974,
    -1135, 2182), (-982, 4730, 5599)), 2, 2,
    11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0082 : BasePool := (.leaf ⟨((-1679, -4790, 5378), (6022,
    2095, 3746), (-3950, 5230, 3425)), 2, 2, 11,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0083 : BasePool := (.node gPool3p39_pool39_part_0081
    gPool3p39_pool39_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0084 : BasePool := (.node gPool3p39_pool39_part_0080
    gPool3p39_pool39_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0085 : BasePool := (.leaf ⟨((-6319, -2470, -2942), (3142,
    -65, -6694), (2210, -6970, 1105)),
    2, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0086 : BasePool := (.leaf ⟨((-1327, 5390, -4886), (-2030,
    4495, 5510), (6986, 2330, 673)), 2, 2,
    14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0087 : BasePool := (.node gPool3p39_pool39_part_0085
    gPool3p39_pool39_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0088 : BasePool := (.leaf ⟨((2767, -1490, -6694), (-6770,
    -1745, -2410), (-1094, 7030, -2017)),
    2, 2, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0089 : BasePool := (.leaf ⟨((2191, 1462, -6910), (-1190,
    -7055, -1870), (-6962, 1666, -1855)), 2,
    4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0090 : BasePool := (.node gPool3p39_pool39_part_0088
    gPool3p39_pool39_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0091 : BasePool := (.node gPool3p39_pool39_part_0087
    gPool3p39_pool39_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0092 : BasePool := (.node gPool3p39_pool39_part_0084
    gPool3p39_pool39_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0093 : BasePool := (.node gPool3p39_pool39_part_0077
    gPool3p39_pool39_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0094 : BasePool := (.leaf ⟨((-1025, 5950, -4270), (6818,
    -799, -2750),
    (-2674, -4318, -5375)), 2, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0095 : BasePool := (.leaf ⟨((-4097, -4454, 4250), (3046,
    -5903, -3250),
    (5350, -50, 5105)), 2, 4, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0096 : BasePool := (.node gPool3p39_pool39_part_0094
    gPool3p39_pool39_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0097 : BasePool := (.leaf ⟨((-1393, 1274, 7150), (3926,
    6257, -350),
    (-6110, 3730, -1855)), 2, 4, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0098 : BasePool := (.leaf ⟨((4495, 4522, 3746), (5510,
    -4879, -722), (2030,
    3230, -6335)), 2, 5, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0099 : BasePool := (.node gPool3p39_pool39_part_0097
    gPool3p39_pool39_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0100 : BasePool := (.node gPool3p39_pool39_part_0096
    gPool3p39_pool39_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0101 : BasePool := (.leaf ⟨((-2815, 2294, 6442), (-3670,
    -6385,
    670), (5770, -2942, 3569)), 2, 5, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0102 : BasePool := (.leaf ⟨((-2255, 106, -7042), (-4970,
    5215, 1670),
    (4990, 5242, -1519)), 2, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0103 : BasePool := (.node gPool3p39_pool39_part_0101
    gPool3p39_pool39_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0104 : BasePool := (.leaf ⟨((2465, 986, -6902), (3130,
    6385,
    2030),
    (6230, -3598, 1711)), 2, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0105 : BasePool := (.leaf ⟨((2735, 2378, -6446), (-5930,
    4321, -922), (3470,
    5510, 3505)), 2, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0106 : BasePool := (.node gPool3p39_pool39_part_0104
    gPool3p39_pool39_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0107 : BasePool := (.node gPool3p39_pool39_part_0103
    gPool3p39_pool39_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0108 : BasePool := (.node gPool3p39_pool39_part_0100
    gPool3p39_pool39_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0109 : BasePool := (.leaf ⟨((-175, 1406, 7258), (-3230,
    -6545, 1190), (6650, -3142, 769)), 2, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0110 : BasePool := (.leaf ⟨((2255, -2578, -6554), (1010,
    6929,
    -2378), (6970, -170, 2465)), 2, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0111 : BasePool := (.node gPool3p39_pool39_part_0109
    gPool3p39_pool39_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0112 : BasePool := (.leaf ⟨((3695, 1490, -6230), (-5410,
    4577,
    -2114), (3430, 5614, 3377)), 2, 5, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0113 : BasePool := (.leaf ⟨((2975, 2282, -6374), (-4250,
    6049, 182),
    (5270, 3590, 3745)), 2, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0114 : BasePool := (.node gPool3p39_pool39_part_0112
    gPool3p39_pool39_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0115 : BasePool := (.node gPool3p39_pool39_part_0111
    gPool3p39_pool39_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0116 : BasePool := (.leaf ⟨((2465, -898, -6914), (-4930,
    4961,
    -2402), (4930, 5410, 1055)), 2, 5, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0117 : BasePool := (.leaf ⟨((-2975, 6082, -2974), (5950,
    799, -4318),
    (-3230, -4130, -5215)), 2, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0118 : BasePool := (.node gPool3p39_pool39_part_0116
    gPool3p39_pool39_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0119 : BasePool := (.leaf ⟨((-4895, 5542, -106), (-2890,
    -2431,
    6358), (4730, 4250, 3775)), 2, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0120 : BasePool := (.leaf ⟨((785, -6358, 3694), (4730,
    3281,
    4642),
    (-5630, 1870, 4415)), 2, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0121 : BasePool := (.node gPool3p39_pool39_part_0119
    gPool3p39_pool39_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0122 : BasePool := (.node gPool3p39_pool39_part_0118
    gPool3p39_pool39_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0123 : BasePool := (.node gPool3p39_pool39_part_0115
    gPool3p39_pool39_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0124 : BasePool := (.node gPool3p39_pool39_part_0108
    gPool3p39_pool39_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0125 : BasePool := (.node gPool3p39_pool39_part_0093
    gPool3p39_pool39_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0126 : BasePool := (.node gPool3p39_pool39_part_0062
    gPool3p39_pool39_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0127 : BasePool := (.leaf ⟨((625, -1682, -7174), (-5150,
    -5249, 782), (-5270, 4930, -1615)), 2, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0128 : BasePool := (.leaf ⟨((3905, 3890, 4930), (4510,
    -5777, 986), (4370, 2486, -5423)), 2, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0129 : BasePool := (.node gPool3p39_pool39_part_0127
    gPool3p39_pool39_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0130 : BasePool := (.leaf ⟨((145, -6050, 4250), (4930,
    3247,
    4454), (-5510, 2746, 4097)), 2, 6, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0131 : BasePool := (.leaf ⟨((-1855,
    -3730, -6110), (350, 6257, -3926), (7150, -1274, -1393)), 2, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0132 : BasePool := (.node gPool3p39_pool39_part_0130
    gPool3p39_pool39_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0133 : BasePool := (.node gPool3p39_pool39_part_0129
    gPool3p39_pool39_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0134 : BasePool := (.leaf ⟨((-1105, -4522, 5746), (-7190,
    1729, -22), (-1330, -5590, -4655)), 2, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0135 : BasePool := (.leaf ⟨((-2255, 982, 6974), (4310,
    -5599, 2182), (5570, 4730, 1135)), 2, 6, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0136 : BasePool := (.node gPool3p39_pool39_part_0134
    gPool3p39_pool39_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0137 : BasePool := (.leaf ⟨((-6545, 2890, -1870), (1670,
    -847, -7154), (-3010, -6754, 97)), 2, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0138 : BasePool := (.leaf ⟨((1025,
    -2674, -6818), (-4270, 5375, -2750), (5950, 4318, -799)), 2, 6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0139 : BasePool := (.node gPool3p39_pool39_part_0137
    gPool3p39_pool39_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0140 : BasePool := (.node gPool3p39_pool39_part_0136
    gPool3p39_pool39_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0141 : BasePool := (.node gPool3p39_pool39_part_0133
    gPool3p39_pool39_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0142 : BasePool := (.leaf ⟨((-1745, 538, 7166), (-2410,
    -6991, -62), (6770, -2350, 1825)), 2, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0143 : BasePool := (.leaf ⟨((-2975, -986, 6698), (1270,
    7105, 1610), (-6650, 1798, -2689)), 2, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0144 : BasePool := (.node gPool3p39_pool39_part_0142
    gPool3p39_pool39_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0145 : BasePool := (.leaf ⟨((4655, -1330, 5590), (-1630,
    6593, 2926), (-5510, -3074, 3857)), 2, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0146 : BasePool := (.leaf ⟨((2015, 3038, -6434), (6370,
    2209, 3038), (3170, -6370, -2015)), 2, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0147 : BasePool := (.node gPool3p39_pool39_part_0145
    gPool3p39_pool39_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0148 : BasePool := (.node gPool3p39_pool39_part_0144
    gPool3p39_pool39_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0149 : BasePool := (.leaf ⟨((-6655, 590, -3170), (-2290,
    -5983, 3694), (-2270, 4306, 5567)), 2, 6, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0150 : BasePool := (.leaf ⟨((1105, -6530, 3290), (-5950,
    -2737, -3434), (4250, -2134, -5663)), 2, 6, 18,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0151 : BasePool := (.node gPool3p39_pool39_part_0149
    gPool3p39_pool39_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0152 : BasePool := (.leaf ⟨((-1, -1118, 7310), (7310,
    1105,
    170), (-1118, 7226, 1105)), 3, 1, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0153 : BasePool := (.leaf ⟨((4031, -1742, -5950), (-2030,
    6335, -3230), (5858, 3394, 2975)), 3, 1, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0154 : BasePool := (.node gPool3p39_pool39_part_0152
    gPool3p39_pool39_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0155 : BasePool := (.node gPool3p39_pool39_part_0151
    gPool3p39_pool39_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0156 : BasePool := (.node gPool3p39_pool39_part_0148
    gPool3p39_pool39_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0157 : BasePool := (.node gPool3p39_pool39_part_0141
    gPool3p39_pool39_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0158 : BasePool := (.leaf ⟨((2479, 2822, 6370), (6650,
    -2975, -1270), (2078, 6154,
    -3535)), 3, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0159 : BasePool := (.leaf ⟨((1793, 7174, -70), (-5174,
    1343,
    5110), (4970, -1190, 5345)),
    3, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0160 : BasePool := (.node gPool3p39_pool39_part_0158
    gPool3p39_pool39_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0161 : BasePool := (.leaf ⟨((3505, -5710, 3130), (6082,
    1601, -3890), (2326, 4418, 5455)),
    3, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0162 : BasePool := (.leaf ⟨((-545, 6890, -2630), (-362,
    2609, 6910), (7366, 638, 145)), 3, 1, 5,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0163 : BasePool := (.node gPool3p39_pool39_part_0161
    gPool3p39_pool39_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0164 : BasePool := (.node gPool3p39_pool39_part_0160
    gPool3p39_pool39_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0165 : BasePool := (.leaf ⟨((-1265, -6070, 4030), (-2042,
    -3631, -6110), (6994, -2158,
    -1055)), 3, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0166 : BasePool := (.leaf ⟨((-5441, 4262, -2630), (-4790,
    -3295, 4570), (1462, 5066,
    5185)), 3, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0167 : BasePool := (.node gPool3p39_pool39_part_0165
    gPool3p39_pool39_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0168 : BasePool := (.leaf ⟨((-2623, 4786, -4990), (-6914,
    -1777, 1930), (50, 5350,
    5105)), 3, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0169 : BasePool := (.leaf ⟨((-1025, -3850, -6230),
    (-2198,
    -5839, 3970), (-6986, 2402,
    -335)), 3, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0170 : BasePool := (.node gPool3p39_pool39_part_0168
    gPool3p39_pool39_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0171 : BasePool := (.node gPool3p39_pool39_part_0167
    gPool3p39_pool39_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0172 : BasePool := (.node gPool3p39_pool39_part_0164
    gPool3p39_pool39_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0173 : BasePool := (.leaf ⟨((1745, 5410, 4730), (6862,
    191,
    -2750),
    (-2134, 5038, -4975)), 3, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0174 : BasePool := (.leaf ⟨((-3247, -4046, 5270), (6446,
    -497, 3590),
    (-1610, 6170, 3745)), 3, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0175 : BasePool := (.node gPool3p39_pool39_part_0173
    gPool3p39_pool39_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0176 : BasePool := (.leaf ⟨((4591, 2738, 5110), (-3730,
    6385, -70),
    (-4438, -2534, 5345)), 3, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0177 : BasePool := (.leaf ⟨((-2785, -530, 6830), (6302,
    -3089, 2330),
    (2686, 6698, 1615)), 3, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0178 : BasePool := (.node gPool3p39_pool39_part_0176
    gPool3p39_pool39_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0179 : BasePool := (.node gPool3p39_pool39_part_0175
    gPool3p39_pool39_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0180 : BasePool := (.leaf ⟨((-4319, 5858, -1310), (-5390,
    -4495, -2330), (-2642, -406, 6895)), 3, 1, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0181 : BasePool := (.leaf ⟨((6545, -1190, 3230), (-3142,
    769,
    6650), (-1406, -7258, 175)), 3, 1, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0182 : BasePool := (.node gPool3p39_pool39_part_0180
    gPool3p39_pool39_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0183 : BasePool := (.leaf ⟨((1343, 2074, -6970), (-4426,
    5857, 890), (5770, 4010, 2305)), 3, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0184 : BasePool := (.leaf ⟨((-1327, -4886, 5390), (6986,
    673,
    2330), (-2030, 5510, 4495)), 3, 1, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0185 : BasePool := (.node gPool3p39_pool39_part_0183
    gPool3p39_pool39_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0186 : BasePool := (.node gPool3p39_pool39_part_0182
    gPool3p39_pool39_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0187 : BasePool := (.node gPool3p39_pool39_part_0179
    gPool3p39_pool39_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0188 : BasePool := (.node gPool3p39_pool39_part_0172
    gPool3p39_pool39_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0189 : BasePool := (.node gPool3p39_pool39_part_0157
    gPool3p39_pool39_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0190 : BasePool := (.leaf ⟨((-5311, -3950, -3298),
    (-5102,
    3425, 4114), (-670, 5230, -5185)), 3, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0191 : BasePool := (.leaf ⟨((-1183, -290, -7294), (2050,
    -7105, -50), (-7006, -2030, 1217)), 3, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0192 : BasePool := (.node gPool3p39_pool39_part_0190
    gPool3p39_pool39_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0193 : BasePool := (.leaf ⟨((-895, -6830, 2690), (-3134,
    -2095, -6362), (6638, -1910, -2641)), 3, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0194 : BasePool := (.leaf ⟨((-1855, 4570, 5510), (-4406,
    -5215, 2842), (5642, -2570, 4031)), 3, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0195 : BasePool := (.node gPool3p39_pool39_part_0193
    gPool3p39_pool39_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0196 : BasePool := (.node gPool3p39_pool39_part_0192
    gPool3p39_pool39_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0197 : BasePool := (.leaf ⟨((-1297, -5150, -5146),
    (-3170,
    5105, -4310), (6554, 1450, -3103)), 3, 2, 10,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0198 : BasePool := (.leaf ⟨((3103, -5350, 4054), (-1450,
    -4895, -5350), (6554, 1450, -3103)), 3, 2, 10,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0199 : BasePool := (.node gPool3p39_pool39_part_0197
    gPool3p39_pool39_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0200 : BasePool := (.leaf ⟨((385, 470, -7370), (3434,
    -6545,
    -238), (-6538, -3410, -559)), 3, 2, 11,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0201 : BasePool := (.leaf ⟨((-3425, 230, 6550), (6554,
    145,
    3422), (-22, 7390, -271)), 3, 2, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0202 : BasePool := (.node gPool3p39_pool39_part_0200
    gPool3p39_pool39_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0203 : BasePool := (.node gPool3p39_pool39_part_0199
    gPool3p39_pool39_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0204 : BasePool := (.node gPool3p39_pool39_part_0196
    gPool3p39_pool39_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0205 : BasePool := (.leaf ⟨((-2239, 6550, -2602), (-502,
    2575, 6914), (7030, 2270, -335)),
    3, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0206 : BasePool := (.leaf ⟨((-4369, -2210, -5542),
    (-5042,
    -2305, 4894), (-3190, 6670, -145)), 3,
    2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0207 : BasePool := (.node gPool3p39_pool39_part_0205
    gPool3p39_pool39_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0208 : BasePool := (.leaf ⟨((5185, -1870, 4930), (974,
    7135,
    1682), (-5182, -530, 5249)), 3,
    2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0209 : BasePool := (.leaf ⟨((4223, 2050, 5714), (-5150,
    4895, 2050), (-3214, -5150, 4223)), 3, 2, 13,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0210 : BasePool := (.node gPool3p39_pool39_part_0208
    gPool3p39_pool39_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0211 : BasePool := (.node gPool3p39_pool39_part_0207
    gPool3p39_pool39_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0212 : BasePool := (.leaf ⟨((-1679, -1330, 7078), (-3122,
    -6415, -1946), (6490, -3430,
    895)), 3, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0213 : BasePool := (.leaf ⟨((-4927, -3590, -4186),
    (-4250,
    -1105, 5950), (-3514, 6370,
    -1327)), 3, 2, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0214 : BasePool := (.node gPool3p39_pool39_part_0212
    gPool3p39_pool39_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0215 : BasePool := (.leaf ⟨((-2305, -3470, 6110), (254,
    6385, 3722), (-7022,
    1370, -1871)), 3, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0216 : BasePool := (.leaf ⟨((929, 1930, -7078), (-5878,
    4465, 446), (4390, 5570,
    2095)), 3, 2, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0217 : BasePool := (.node gPool3p39_pool39_part_0215
    gPool3p39_pool39_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0218 : BasePool := (.node gPool3p39_pool39_part_0214
    gPool3p39_pool39_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0219 : BasePool := (.node gPool3p39_pool39_part_0211
    gPool3p39_pool39_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0220 : BasePool := (.node gPool3p39_pool39_part_0204
    gPool3p39_pool39_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0221 : BasePool := (.leaf ⟨((5137, -3430, 4066), (2890,
    6545, 1870), (-4466, 290, 5887)), 3, 2, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0222 : BasePool := (.leaf ⟨((-3023, 4730, -4814), (-5350,
    -4895,
    -1450), (-4114, 2890, 5423)), 3, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0223 : BasePool := (.node gPool3p39_pool39_part_0221
    gPool3p39_pool39_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0224 : BasePool := (.leaf ⟨((769, -4930, 5458), (6242,
    -2465,
    -3106), (3890, 4930, 3905)), 3, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0225 : BasePool := (.leaf ⟨((-65, -6970, 2470), (6694,
    -1105, -2942),
    (3142, 2210, 6319)), 3, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0226 : BasePool := (.node gPool3p39_pool39_part_0224
    gPool3p39_pool39_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0227 : BasePool := (.node gPool3p39_pool39_part_0223
    gPool3p39_pool39_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0228 : BasePool := (.leaf ⟨((785, -6770, 2870), (1666,
    2975,
    6562), (-7162, -50, 1841)), 3, 3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0229 : BasePool := (.leaf ⟨((-1327, -5390, 4886), (2030,
    4495, 5510),
    (-6986, 2330, 673)), 3, 3, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0230 : BasePool := (.node gPool3p39_pool39_part_0228
    gPool3p39_pool39_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0231 : BasePool := (.leaf ⟨((527, -986, 7310), (7286,
    -1073,
    -670),
    (1150, 7250, 895)), 3, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0232 : BasePool := (.leaf ⟨((-385, -3170, -6670), (6178,
    3521, -2030), (4046,
    -5678, 2465)), 3, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0233 : BasePool := (.node gPool3p39_pool39_part_0231
    gPool3p39_pool39_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0234 : BasePool := (.node gPool3p39_pool39_part_0230
    gPool3p39_pool39_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0235 : BasePool := (.node gPool3p39_pool39_part_0227
    gPool3p39_pool39_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0236 : BasePool := (.leaf ⟨((-3505, 6490, 530), (6358,
    3281,
    1870), (1406, 1342, -7135)), 3, 4, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0237 : BasePool := (.leaf ⟨((4607, -926, -5710), (-3026,
    -6607,
    -1370), (-4930, 3190, -4495)), 3, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0238 : BasePool := (.node gPool3p39_pool39_part_0236
    gPool3p39_pool39_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0239 : BasePool := (.leaf ⟨((-799, -6818, 2750), (-5950,
    -1025, -4270), (4318, -2674, -5375)), 3, 4, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0240 : BasePool := (.leaf ⟨((-7295, 926, -782), (-670,
    895,
    7310), (1010, 7282, -799)), 3, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0241 : BasePool := (.node gPool3p39_pool39_part_0239
    gPool3p39_pool39_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0242 : BasePool := (.node gPool3p39_pool39_part_0238
    gPool3p39_pool39_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0243 : BasePool := (.leaf ⟨((3295, 5066, -4262),
    (-4570, 5185, 2630), (4790, 1462, 5441)), 3, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0244 : BasePool := (.leaf ⟨((-1615, 2686, 6698), (6830,
    2785, 530), (-2330, 6302, -3089)), 3, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0245 : BasePool := (.node gPool3p39_pool39_part_0243
    gPool3p39_pool39_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0246 : BasePool := (.leaf ⟨((-5105, 4310, -3170), (1450,
    -3103, -6554), (-5150, -5146, 1297)), 3, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0247 : BasePool := (.leaf ⟨((-2815, -2294, -6442), (3670,
    -6385, 670), (-5770, -2942, 3569)), 3, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0248 : BasePool := (.node gPool3p39_pool39_part_0246
    gPool3p39_pool39_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0249 : BasePool := (.node gPool3p39_pool39_part_0245
    gPool3p39_pool39_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0250 : BasePool := (.node gPool3p39_pool39_part_0242
    gPool3p39_pool39_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0251 : BasePool := (.node gPool3p39_pool39_part_0235
    gPool3p39_pool39_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0252 : BasePool := (.node gPool3p39_pool39_part_0220
    gPool3p39_pool39_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0253 : BasePool := (.node gPool3p39_pool39_part_0189
    gPool3p39_pool39_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0254 : BasePool := (.node gPool3p39_pool39_part_0126
    gPool3p39_pool39_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0255 : BasePool := (.leaf ⟨((-4495, 406, 5858), (5270,
    -2975, 4250), (2590, 6758, 1519)), 3, 5, 9,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0256 : BasePool := (.leaf ⟨((-2465, -4318, -5474), (2030,
    -5999, 3818), (-6670, -230, 3185)), 3, 5, 10,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0257 : BasePool := (.node gPool3p39_pool39_part_0255
    gPool3p39_pool39_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0258 : BasePool := (.leaf ⟨((895, -6250, 3850), (5270,
    3247,
    4046), (-5110, 2254, 4847)), 3, 5, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0259 : BasePool := (.leaf ⟨((1055, -698, 7286), (4090,
    6161,
    -2), (-6070, 4030, 1265)), 3, 5, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0260 : BasePool := (.node gPool3p39_pool39_part_0258
    gPool3p39_pool39_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0261 : BasePool := (.node gPool3p39_pool39_part_0257
    gPool3p39_pool39_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0262 : BasePool := (.leaf ⟨((-2465, 5678, -4046), (6670,
    671, -3122), (-2030, -4690, -5345)), 3, 5,
    15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0263 : BasePool := (.leaf ⟨((7105, -1450, 1450), (1670,
    1057, -7126), (1190, 7174, 1343)), 3, 6, 7,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0264 : BasePool := (.node gPool3p39_pool39_part_0262
    gPool3p39_pool39_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0265 : BasePool := (.leaf ⟨((2735, -6854, -478), (5930,
    2095, 3890), (-3470, -1822, 6271)), 3, 6, 9,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0266 : BasePool := (.leaf ⟨((1135, -2182, -6974), (4730,
    5599, -982), (5570, -4310, 2255)), 3, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0267 : BasePool := (.node gPool3p39_pool39_part_0265
    gPool3p39_pool39_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0268 : BasePool := (.node gPool3p39_pool39_part_0264
    gPool3p39_pool39_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0269 : BasePool := (.node gPool3p39_pool39_part_0261
    gPool3p39_pool39_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0270 : BasePool := (.leaf ⟨((2305, 3470, -6110), (6670,
    -3103, 754), (-2210, -5746, -4097)),
    3, 6, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0271 : BasePool := (.leaf ⟨((1105, 950, -7250), (6970,
    -2353, 754), (-2210, -6946, -1247)), 3, 6,
    18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0272 : BasePool := (.node gPool3p39_pool39_part_0270
    gPool3p39_pool39_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0273 : BasePool := (.leaf ⟨((-3775, -4250, -4730),
    (-6358,
    2431, 2890), (-106, 5542, -4895)), 4,
    1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0274 : BasePool := (.leaf ⟨((-3103, 5746, -3470), (754,
    4097, 6110), (6670, 2210, -2305)), 4, 1, 3,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0275 : BasePool := (.node gPool3p39_pool39_part_0273
    gPool3p39_pool39_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0276 : BasePool := (.node gPool3p39_pool39_part_0272
    gPool3p39_pool39_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0277 : BasePool := (.leaf ⟨((6433, 1694, 3230), (1294,
    -7183, 1190), (3410, -470, -6545)),
    4, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0278 : BasePool := (.leaf ⟨((-65, -2470, -6970), (-3142,
    6319, -2210), (6694, 2942, -1105)), 4, 1,
    4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0279 : BasePool := (.node gPool3p39_pool39_part_0277
    gPool3p39_pool39_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0280 : BasePool := (.leaf ⟨((2305, 890, -6970), (-6662,
    2609, -1870), (2234, 6862, 1615)), 4, 1,
    4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0281 : BasePool := (.leaf ⟨((-3551, -5518, 3410), (-3410,
    4895, 4370), (-5518, 526, -4895)), 4, 1, 6,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0282 : BasePool := (.node gPool3p39_pool39_part_0280
    gPool3p39_pool39_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0283 : BasePool := (.node gPool3p39_pool39_part_0279
    gPool3p39_pool39_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0284 : BasePool := (.node gPool3p39_pool39_part_0276
    gPool3p39_pool39_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0285 : BasePool := (.node gPool3p39_pool39_part_0269
    gPool3p39_pool39_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0286 : BasePool := (.leaf ⟨((-4223, -3214, 5150), (-5714,
    4223, -2050),
    (-2050, -5150, -4895)), 4, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0287 : BasePool := (.leaf ⟨((-3793, -2774, 5710), (6326,
    -2207, 3130),
    (530, 6490, 3505)), 4, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0288 : BasePool := (.node gPool3p39_pool39_part_0286
    gPool3p39_pool39_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0289 : BasePool := (.leaf ⟨((-3103, 5146, -4310), (6554,
    1297, -3170),
    (-1450, -5150, -5105)), 4, 1, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0290 : BasePool := (.leaf ⟨((-145, 2290, 7030), (638,
    7009,
    -2270), (-7366,
    562, -335)), 4, 1, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0291 : BasePool := (.node gPool3p39_pool39_part_0289
    gPool3p39_pool39_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0292 : BasePool := (.node gPool3p39_pool39_part_0288
    gPool3p39_pool39_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0293 : BasePool := (.leaf ⟨((1343, 2074, 6970), (2326,
    6593,
    -2410),
    (-6890, 2630, 545)), 4, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0294 : BasePool := (.leaf ⟨((1297, -1654, -7090), (6154,
    4097, 170), (3890,
    -5930, 2095)), 4, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0295 : BasePool := (.node gPool3p39_pool39_part_0293
    gPool3p39_pool39_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0296 : BasePool := (.leaf ⟨((-1679, -6022, 3950), (-4790,
    -2095, -5230),
    (5378, -3746, -3425)), 4, 1, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0297 : BasePool := (.leaf ⟨((-1247, 6554, -3190), (4454,
    3247, 4930),
    (5770, -1090, -4495)), 4, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0298 : BasePool := (.node gPool3p39_pool39_part_0296
    gPool3p39_pool39_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0299 : BasePool := (.node gPool3p39_pool39_part_0295
    gPool3p39_pool39_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0300 : BasePool := (.node gPool3p39_pool39_part_0292
    gPool3p39_pool39_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0301 : BasePool := (.leaf ⟨((-1615, -5270, 4930),
    (-1258, -4769, -5510), (7106, -2042, 145)), 4, 1, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0302 : BasePool := (.leaf ⟨((2975, 2650, -6230), (6698,
    -161, 3130), (986, -6902, -2465)), 4, 1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0303 : BasePool := (.node gPool3p39_pool39_part_0301
    gPool3p39_pool39_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0304 : BasePool := (.leaf ⟨((-2431, 442, 6970), (-2890,
    6655, -1430), (-6358, -3194, -2015)), 4, 1, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0305 : BasePool := (.leaf ⟨((625, 5270, 5150), (-7174,
    1615,
    -782), (-1682, -4930, 5249)), 4, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0306 : BasePool := (.node gPool3p39_pool39_part_0304
    gPool3p39_pool39_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0307 : BasePool := (.node gPool3p39_pool39_part_0303
    gPool3p39_pool39_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0308 : BasePool := (.leaf ⟨((769, 1190, -7258),
    (-3142, -6545, -1406), (-6650, 3230, -175)), 4, 2, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0309 : BasePool := (.leaf ⟨((4655, -5270, 2290),
    (-5386, -2975, 4102), (-2002, -4250, -5711)), 4, 2, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0310 : BasePool := (.node gPool3p39_pool39_part_0308
    gPool3p39_pool39_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0311 : BasePool := (.leaf ⟨((-6593, 2630,
    -2074), (-2410, -545, 6970), (2326, 6890, 1343)), 4, 2, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0312 : BasePool := (.leaf ⟨((6895, 2330, 1310),
    (-406, 4495, -5858), (-2642, 5390, 4319)), 4, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0313 : BasePool := (.node gPool3p39_pool39_part_0311
    gPool3p39_pool39_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0314 : BasePool := (.node gPool3p39_pool39_part_0310
    gPool3p39_pool39_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0315 : BasePool := (.node gPool3p39_pool39_part_0307
    gPool3p39_pool39_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0316 : BasePool := (.node gPool3p39_pool39_part_0300
    gPool3p39_pool39_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0317 : BasePool := (.node gPool3p39_pool39_part_0285
    gPool3p39_pool39_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0318 : BasePool := (.leaf ⟨((-3535, 1270, 6370), (6154,
    2975, 2822), (-2078, 6650, -2479)), 4, 2, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0319 : BasePool := (.leaf ⟨((4417, -2650, 5306), (-5930,
    -1855, 4010), (-106, -6650, -3233)), 4, 2, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0320 : BasePool := (.node gPool3p39_pool39_part_0318
    gPool3p39_pool39_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0321 : BasePool := (.leaf ⟨((-2641, 790, 6862), (-4838,
    -5455, -1234), (4930, -4930, 2465)), 4, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0322 : BasePool := (.leaf ⟨((5423, 2890, 4114), (-1450,
    -4895, 5350), (4814, -4730, -3023)), 4, 2, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0323 : BasePool := (.node gPool3p39_pool39_part_0321
    gPool3p39_pool39_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0324 : BasePool := (.node gPool3p39_pool39_part_0320
    gPool3p39_pool39_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0325 : BasePool := (.leaf ⟨((-4495, -2030, -5510), (4334,
    3535, -4838), (3962, -6170, -959)), 4, 2,
    11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0326 : BasePool := (.leaf ⟨((2833, -5230, 4394), (6830,
    2095, -1910), (106, 4790, 5633)), 4, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0327 : BasePool := (.node gPool3p39_pool39_part_0325
    gPool3p39_pool39_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0328 : BasePool := (.leaf ⟨((-2767, -3950, -5606), (6670,
    -145, -3190), (1594, -6250, 3617)), 4, 2, 15,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0329 : BasePool := (.leaf ⟨((-929, -4990, 5378), (622,
    -5455, -4954), (7310, -170, 1105)), 4, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0330 : BasePool := (.node gPool3p39_pool39_part_0328
    gPool3p39_pool39_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0331 : BasePool := (.node gPool3p39_pool39_part_0327
    gPool3p39_pool39_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0332 : BasePool := (.node gPool3p39_pool39_part_0324
    gPool3p39_pool39_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0333 : BasePool := (.leaf ⟨((-1327, -2030, -6986),
    (-5390,
    -4495, 2330), (-4886, 5510,
    -673)), 4, 2, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0334 : BasePool := (.leaf ⟨((-2975, -1270, 6650), (-986,
    -7105, -1798), (6698, -1610,
    2689)), 4, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0335 : BasePool := (.node gPool3p39_pool39_part_0333
    gPool3p39_pool39_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0336 : BasePool := (.leaf ⟨((1615, -1630, -7030), (-7106,
    -1615, -1258), (-1258,
    7030, -1919)), 4, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0337 : BasePool := (.leaf ⟨((2465, 3430, 6070), (986,
    -6545,
    3298), (6902, -290,
    -2639)), 4, 2, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0338 : BasePool := (.node gPool3p39_pool39_part_0336
    gPool3p39_pool39_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0339 : BasePool := (.node gPool3p39_pool39_part_0335
    gPool3p39_pool39_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0340 : BasePool := (.leaf ⟨((1519, 4250, 5858), (-6758,
    2975, -406),
    (-2590, -5270, 4495)), 4, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0341 : BasePool := (.leaf ⟨((-671, -6970, 2378), (-2378,
    2465, 6554), (-6970,
    -170, -2465)), 4, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0342 : BasePool := (.node gPool3p39_pool39_part_0340
    gPool3p39_pool39_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0343 : BasePool := (.leaf ⟨((1265, -4370, 5830), (6866,
    -1265, -2438), (2438,
    5830, 3841)), 4, 3, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0344 : BasePool := (.leaf ⟨((-5599, 3850, -2918), (-4682,
    -5425, 1826), (-1190, 3230,
    6545)), 4, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0345 : BasePool := (.node gPool3p39_pool39_part_0343
    gPool3p39_pool39_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0346 : BasePool := (.node gPool3p39_pool39_part_0342
    gPool3p39_pool39_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0347 : BasePool := (.node gPool3p39_pool39_part_0339
    gPool3p39_pool39_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0348 : BasePool := (.node gPool3p39_pool39_part_0332
    gPool3p39_pool39_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0349 : BasePool := (.leaf ⟨((5999, -4010, 1618), (-682,
    1855, 7126), (-4270, -5930, 1135)), 4, 3, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0350 : BasePool := (.leaf ⟨((1057, 1670, -7126), (-1450,
    7105,
    1450), (7174, 1190, 1343)), 4, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0351 : BasePool := (.node gPool3p39_pool39_part_0349
    gPool3p39_pool39_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0352 : BasePool := (.leaf ⟨((5087, -3950, 3634), (3950,
    6145,
    1150), (-3634, 1150, 6337)), 4, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0353 : BasePool := (.leaf ⟨((-1519, 4990, 5242), (-7042,
    -2255, 106),
    (1670, -4970, 5215)), 4, 3, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0354 : BasePool := (.node gPool3p39_pool39_part_0352
    gPool3p39_pool39_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0355 : BasePool := (.node gPool3p39_pool39_part_0351
    gPool3p39_pool39_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0356 : BasePool := (.leaf ⟨((833, -5390, -4994), (-1870,
    4705, -5390), (7106, 1870, -833)), 4, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0357 : BasePool := (.leaf ⟨((6319, -3142, 2210), (-2470,
    -65,
    6970), (-2942, -6694, -1105)), 4, 4, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0358 : BasePool := (.node gPool3p39_pool39_part_0356
    gPool3p39_pool39_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0359 : BasePool := (.leaf ⟨((-1919, -1258, -7030),
    (-7030,
    1615, 1630), (1258, 7106, -1615)), 4, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0360 : BasePool := (.leaf ⟨((-1153, 4654, -5630), (-5746,
    -4097,
    -2210), (-4510, 4030, 4255)), 4, 4, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0361 : BasePool := (.node gPool3p39_pool39_part_0359
    gPool3p39_pool39_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0362 : BasePool := (.node gPool3p39_pool39_part_0358
    gPool3p39_pool39_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0363 : BasePool := (.node gPool3p39_pool39_part_0355
    gPool3p39_pool39_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0364 : BasePool := (.leaf ⟨((1393, 3926,
    6110), (1274, -6257, 3730), (7150, 350, -1855)), 4, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0365 : BasePool := (.leaf ⟨((-5599, 2182, -4310),
    (-4730, -1135, 5570), (982, 6974, 2255)), 4, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0366 : BasePool := (.node gPool3p39_pool39_part_0364
    gPool3p39_pool39_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0367 : BasePool := (.leaf ⟨((6671, 622, 3130),
    (-290, -7105, 2030), (3178, -1954, -6385)), 4, 4, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0368 : BasePool := (.leaf ⟨((6433, -1294, 3410),
    (-1694, -7183, 470), (3230, -1190, -6545)), 4, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0369 : BasePool := (.node gPool3p39_pool39_part_0367
    gPool3p39_pool39_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0370 : BasePool := (.node gPool3p39_pool39_part_0366
    gPool3p39_pool39_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0371 : BasePool := (.leaf ⟨((4607,
    -926, 5710), (-3026, -6607, 1370), (4930, -3190, -4495)), 4, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0372 : BasePool := (.leaf ⟨((-6385, 3598,
    -986), (-2030, -1711, 6902), (3130, 6230, 2465)), 4, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0373 : BasePool := (.node gPool3p39_pool39_part_0371
    gPool3p39_pool39_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0374 : BasePool := (.leaf ⟨((3425, -5102,
    4114), (-3950, -5311, -3298), (5230, -670, -5185)), 4, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0375 : BasePool := (.leaf ⟨((145, -3190,
    -6670), (-6250, -3617, 1594), (-3950, 5606, -2767)), 4, 5, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0376 : BasePool := (.node gPool3p39_pool39_part_0374
    gPool3p39_pool39_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0377 : BasePool := (.node gPool3p39_pool39_part_0373
    gPool3p39_pool39_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0378 : BasePool := (.node gPool3p39_pool39_part_0370
    gPool3p39_pool39_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0379 : BasePool := (.node gPool3p39_pool39_part_0363
    gPool3p39_pool39_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0380 : BasePool := (.node gPool3p39_pool39_part_0348
    gPool3p39_pool39_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0381 : BasePool := (.node gPool3p39_pool39_part_0317
    gPool3p39_pool39_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0382 : BasePool := (.leaf ⟨((-5215, 5242, 106), (-1670,
    -1519, -7042), (-4970, -4990,
    2255)), 4, 5, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0383 : BasePool := (.leaf ⟨((-895, 7078, -1946), (6490,
    1679, 3122), (3430, -1330, -6415)),
    4, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0384 : BasePool := (.node gPool3p39_pool39_part_0382
    gPool3p39_pool39_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0385 : BasePool := (.leaf ⟨((145, 7250, -1450), (-590,
    1457,
    7226), (7370, -26, 607)), 4,
    5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0386 : BasePool := (.leaf ⟨((2465, 1234, 6862), (4930,
    -5455, -790), (4930, 4838, -2641)), 4, 5, 17,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0387 : BasePool := (.node gPool3p39_pool39_part_0385
    gPool3p39_pool39_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0388 : BasePool := (.node gPool3p39_pool39_part_0384
    gPool3p39_pool39_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0389 : BasePool := (.leaf ⟨((-5185, -3674, -3782), (-170,
    -5185, 5270), (-5270, 3782,
    3551)), 4, 5, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0390 : BasePool := (.leaf ⟨((-4655, -2290, 5270), (4610,
    -5537, 1666), (3430, 4334,
    4913)), 4, 6, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0391 : BasePool := (.node gPool3p39_pool39_part_0389
    gPool3p39_pool39_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0392 : BasePool := (.leaf ⟨((-2735, 782, -6826), (3730,
    -6001, -2182), (-5770,
    -4250, 1825)), 4, 6, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0393 : BasePool := (.leaf ⟨((145, 5510, -4930), (-6250,
    -2543, -3026), (-3950, 4226,
    4607)), 4, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0394 : BasePool := (.node gPool3p39_pool39_part_0392
    gPool3p39_pool39_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0395 : BasePool := (.node gPool3p39_pool39_part_0391
    gPool3p39_pool39_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0396 : BasePool := (.node gPool3p39_pool39_part_0388
    gPool3p39_pool39_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0397 : BasePool := (.leaf ⟨((5665, 2462, -4066), (4370,
    -209,
    5962), (1870, -6970, -1615)), 4, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0398 : BasePool := (.leaf ⟨((1855, 350, -7150), (3730,
    6257,
    1274),
    (6110, -3926, 1393)), 4, 6, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0399 : BasePool := (.node gPool3p39_pool39_part_0397
    gPool3p39_pool39_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0400 : BasePool := (.leaf ⟨((4705, -5698, -286), (-5390,
    -4561,
    2198), (-1870, -1190, -7055)), 4, 6, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0401 : BasePool := (.leaf ⟨((625, 7358, -394), (5150,
    -719,
    -5258),
    (-5270, 170, -5185)), 4, 6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0402 : BasePool := (.node gPool3p39_pool39_part_0400
    gPool3p39_pool39_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0403 : BasePool := (.node gPool3p39_pool39_part_0399
    gPool3p39_pool39_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0404 : BasePool := (.leaf ⟨((1135, -1618, -7126), (4270,
    5999,
    -682), (5930, -4010, 1855)), 4, 6, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0405 : BasePool := (.leaf ⟨((145, 3422, 6554), (-7390,
    271,
    22),
    (-230, -6550, 3425)), 4, 6, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0406 : BasePool := (.node gPool3p39_pool39_part_0404
    gPool3p39_pool39_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0407 : BasePool := (.leaf ⟨((4655, -4994, 2842), (1630,
    4655, 5510),
    (-5510, -2842, 4031)), 4, 6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0408 : BasePool := (.leaf ⟨((-545, 4130, 6110), (-7090,
    1393, -1574),
    (-2030, -5974, 3857)), 4, 6, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0409 : BasePool := (.node gPool3p39_pool39_part_0407
    gPool3p39_pool39_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0410 : BasePool := (.node gPool3p39_pool39_part_0406
    gPool3p39_pool39_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0411 : BasePool := (.node gPool3p39_pool39_part_0403
    gPool3p39_pool39_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0412 : BasePool := (.node gPool3p39_pool39_part_0396
    gPool3p39_pool39_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0413 : BasePool := (.leaf ⟨((6815, 406,
    2842), (-70, -7295, 1210), (2870, -1142, -6719)), 4, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0414 : BasePool := (.leaf ⟨((6335, 1366, 3562),
    (-1670, -5215, 4970), (3430, -5062, -4159)), 4, 6, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0415 : BasePool := (.node gPool3p39_pool39_part_0413
    gPool3p39_pool39_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0416 : BasePool := (.leaf ⟨((-3905, 4370,
    -4510), (4930, 5423, 986), (3890, -2486, -5777)), 4, 6, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0417 : BasePool := (.leaf ⟨((-2465, -2378,
    -6554), (4930, 4321, -3422), (4930, -5510, 145)), 1, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0418 : BasePool := (.node gPool3p39_pool39_part_0416
    gPool3p39_pool39_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0419 : BasePool := (.node gPool3p39_pool39_part_0415
    gPool3p39_pool39_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0420 : BasePool := (.leaf ⟨((-1073, 986, 7250), (4814,
    -5423, 1450), (5510, 4930, 145)), 4, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0421 : BasePool := (.leaf ⟨((-4321,
    -2378, -5510), (-4930, -2465, 4930), (-3422, 6554, -145)), 4, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0422 : BasePool := (.node gPool3p39_pool39_part_0420
    gPool3p39_pool39_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0423 : BasePool := (.leaf ⟨((5423, -3190, -3886), (-4930,
    -4495, -3190), (-986, 4930, -5423)), 1, 2, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0424 : BasePool := (.leaf ⟨((-1073, -5510, -4814),
    (-7250,
    145, 1450), (-986, 4930, -5423)), 1, 2, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0425 : BasePool := (.node gPool3p39_pool39_part_0423
    gPool3p39_pool39_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0426 : BasePool := (.node gPool3p39_pool39_part_0422
    gPool3p39_pool39_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0427 : BasePool := (.node gPool3p39_pool39_part_0419
    gPool3p39_pool39_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0428 : BasePool := (.leaf ⟨((5729, -1190, 4522), (-1190,
    6545, 3230), (-4522, -3230, 4879)), 4, 2,
    0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0429 : BasePool := (.leaf ⟨((5729, 1190, 4522), (1190,
    6545,
    -3230), (-4522, 3230, 4879)), 2, 2, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0430 : BasePool := (.node gPool3p39_pool39_part_0428
    gPool3p39_pool39_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0431 : BasePool := (.leaf ⟨((-1615, -5270, -4930), (4454,
    3247, -4930), (5678, -4046, 2465)), 3, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0432 : BasePool := (.leaf ⟨((5729, 4522, 1190), (-4522,
    4879, 3230), (1190, -3230, 6545)), 3, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0433 : BasePool := (.node gPool3p39_pool39_part_0431
    gPool3p39_pool39_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0434 : BasePool := (.node gPool3p39_pool39_part_0430
    gPool3p39_pool39_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0435 : BasePool := (.leaf ⟨((1995, 6660, -2520), (1980,
    1995, 6840), (6840, -2520, -1245)), 0, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0436 : BasePool := (.leaf ⟨((2975, 5950, 3230), (-6766,
    2737, 1190), (-238, -3434, 6545)), 3, 1, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0437 : BasePool := (.node gPool3p39_pool39_part_0435
    gPool3p39_pool39_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0438 : BasePool := (.leaf ⟨((1615, 1870, 6970), (7106,
    833,
    -1870), (-1258, 7106, -1615)), 1, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0439 : BasePool := (.leaf ⟨((3555, 5040, 4080), (-4080,
    5355, -3060), (-5040, -780, 5355)), 0, 0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0440 : BasePool := (.node gPool3p39_pool39_part_0438
    gPool3p39_pool39_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0441 : BasePool := (.node gPool3p39_pool39_part_0437
    gPool3p39_pool39_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0442 : BasePool := (.node gPool3p39_pool39_part_0434
    gPool3p39_pool39_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0443 : BasePool := (.node gPool3p39_pool39_part_0427
    gPool3p39_pool39_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0444 : BasePool := (.node gPool3p39_pool39_part_0412
    gPool3p39_pool39_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0445 : BasePool := (.leaf ⟨((1055, 1370, -7190), (370,
    -7265, -1330), (-7310, -170,
    -1105)), 2, 0, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0446 : BasePool := (.leaf ⟨((-625, -4730, 5650), (-5150,
    -3775, -3730), (5270, -4250,
    -2975)), 4, 0, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0447 : BasePool := (.node gPool3p39_pool39_part_0445
    gPool3p39_pool39_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0448 : BasePool := (.leaf ⟨((-5427, 3564, 3540), (-2700,
    2325, -6480), (-4236,
    -6048, -405)), 0, 1, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0449 : BasePool := (.leaf ⟨((2095, 4790, 5230), (6610,
    -3295, 370), (2570, 4570,
    -5215)), 3, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0450 : BasePool := (.node gPool3p39_pool39_part_0448
    gPool3p39_pool39_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0451 : BasePool := (.node gPool3p39_pool39_part_0447
    gPool3p39_pool39_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0452 : BasePool := (.leaf ⟨((-1025, 6230, -3850), (-5950,
    -2975, -3230),
    (-4270, 2650, 5425)), 4, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0453 : BasePool := (.leaf ⟨((-5781, -1008, 4500), (4608,
    -981, 5700), (-180,
    7260, 1395)), 0, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0454 : BasePool := (.node gPool3p39_pool39_part_0452
    gPool3p39_pool39_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0455 : BasePool := (.leaf ⟨((1269, -2508, 6840), (-2508,
    -6669, -1980), (6840,
    -1980, -1995)), 0, 1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0456 : BasePool := (.leaf ⟨((-5835, 2520, -3780), (4536,
    3573, -4620), (252,
    -5964, -4365)), 0, 1, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0457 : BasePool := (.node gPool3p39_pool39_part_0455
    gPool3p39_pool39_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0458 : BasePool := (.node gPool3p39_pool39_part_0454
    gPool3p39_pool39_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0459 : BasePool := (.node gPool3p39_pool39_part_0451
    gPool3p39_pool39_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0460 : BasePool := (.leaf ⟨((3723, -4536, -4500), (-6120,
    -1035, -4020), (1836, 5748, -4275)), 0, 1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0461 : BasePool := (.leaf ⟨((-6655, 470, -3190), (-3170,
    385,
    6670), (590, 7370, -145)), 1, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0462 : BasePool := (.node gPool3p39_pool39_part_0460
    gPool3p39_pool39_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0463 : BasePool := (.leaf ⟨((5185, -2630, -4570), (4930,
    145,
    5510), (-1870, -6910, 1855)), 2, 0, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0464 : BasePool := (.leaf ⟨((1615, -1870, -6970), (-2330,
    -6895,
    1310), (-6830, 1910, -2095)), 4, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0465 : BasePool := (.node gPool3p39_pool39_part_0463
    gPool3p39_pool39_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0466 : BasePool := (.node gPool3p39_pool39_part_0462
    gPool3p39_pool39_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0467 : BasePool := (.leaf ⟨((-2975, -5650, -3730),
    (-5270, -625, 5150), (-4250, 4730, -3775)), 4, 0, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0468 : BasePool := (.leaf ⟨((2205, -5760, -4080),
    (2304, -3453, 6120), (-6672, -3096, 765)), 0, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0469 : BasePool := (.node gPool3p39_pool39_part_0467
    gPool3p39_pool39_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0470 : BasePool := (.leaf ⟨((-5781, -1008,
    -4500), (4608, -981, -5700), (180, -7260, 1395)), 0, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0471 : BasePool := (.leaf ⟨((3213, 4284, 5100),
    (3780, -5835, 2520), (5484, 1512, -4725)), 0, 1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0472 : BasePool := (.node gPool3p39_pool39_part_0470
    gPool3p39_pool39_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0473 : BasePool := (.node gPool3p39_pool39_part_0469
    gPool3p39_pool39_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0474 : BasePool := (.node gPool3p39_pool39_part_0466
    gPool3p39_pool39_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0475 : BasePool := (.node gPool3p39_pool39_part_0459
    gPool3p39_pool39_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0476 : BasePool := (.leaf ⟨((-117, -456, -7380), (7320,
    1035, -180), (1044, -7308, 435)), 0, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0477 : BasePool := (.leaf ⟨((2763, -3816, 5700), (6840,
    1995, -1980), (-516, 6012, 4275)), 0, 1, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0478 : BasePool := (.node gPool3p39_pool39_part_0476
    gPool3p39_pool39_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0479 : BasePool := (.leaf ⟨((4053, 3780, -4896), (5796,
    -4365, 1428), (-2160, -4620, -5355)), 0, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0480 : BasePool := (.leaf ⟨((-435, -5220, 5220), (-6012,
    3285, 2784), (-4284, -4080, -4437)), 0, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0481 : BasePool := (.node gPool3p39_pool39_part_0479
    gPool3p39_pool39_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0482 : BasePool := (.node gPool3p39_pool39_part_0478
    gPool3p39_pool39_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0483 : BasePool := (.leaf ⟨((5355, 4080, -3060), (4992,
    -3285, 4356), (1044, -5220, -5133)), 0, 2, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0484 : BasePool := (.leaf ⟨((-1395, -180, -7260), (-6732,
    2805, 1224), (2724, 6840, -693)), 0, 2, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0485 : BasePool := (.node gPool3p39_pool39_part_0483
    gPool3p39_pool39_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0486 : BasePool := (.leaf ⟨((-5397, -4500, -2304), (5004,
    -4275, -3372), (720, -4020, 6165)), 0, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0487 : BasePool := (.leaf ⟨((-3573, 4620, -4536), (-5964,
    -4365, 252), (-2520, 3780, 5835)), 0, 3, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0488 : BasePool := (.node gPool3p39_pool39_part_0486
    gPool3p39_pool39_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0489 : BasePool := (.node gPool3p39_pool39_part_0485
    gPool3p39_pool39_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0490 : BasePool := (.node gPool3p39_pool39_part_0482
    gPool3p39_pool39_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0491 : BasePool := (.leaf ⟨((-6477, 1836, 3060), (-3060,
    405, -6720), (-1836, -7152, 405)),
    0, 4, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0492 : BasePool := (.leaf ⟨((435, -4572, -5796), (-5220,
    3915, -3480), (5220, 4296, -2997)), 0, 5,
    5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0493 : BasePool := (.node gPool3p39_pool39_part_0491
    gPool3p39_pool39_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0494 : BasePool := (.leaf ⟨((6645, -2484, 2088), (3060,
    3213, -5916), (1080, 6180, 3915)), 0, 5,
    11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0495 : BasePool := (.leaf ⟨((765, 1104, 7272), (4080,
    -6147,
    504), (6120, 3960, -1245)), 0, 5, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0496 : BasePool := (.node gPool3p39_pool39_part_0494
    gPool3p39_pool39_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0497 : BasePool := (.node gPool3p39_pool39_part_0493
    gPool3p39_pool39_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0498 : BasePool := (.leaf ⟨((5235, 3276, -4068), (-180,
    -5643, -4776), (-5220, 3480, -3915)), 0, 6,
    8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0499 : BasePool := (.leaf ⟨((1105, 5230, 5110), (170,
    -5185,
    5270), (7310, -670, -895)), 1, 0, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0500 : BasePool := (.node gPool3p39_pool39_part_0498
    gPool3p39_pool39_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0501 : BasePool := (.leaf ⟨((5105, -50, -5350), (-1450,
    7105, -1450), (5150, 2050, 4895)), 3, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0502 : BasePool := (.leaf ⟨((-405, 3060, 6720), (-1836,
    6477, -3060), (-7152, -1836, 405)), 0, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0503 : BasePool := (.node gPool3p39_pool39_part_0501
    gPool3p39_pool39_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0504 : BasePool := (.node gPool3p39_pool39_part_0500
    gPool3p39_pool39_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0505 : BasePool := (.node gPool3p39_pool39_part_0497
    gPool3p39_pool39_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0506 : BasePool := (.node gPool3p39_pool39_part_0490
    gPool3p39_pool39_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0507 : BasePool := (.node gPool3p39_pool39_part_0475
    gPool3p39_pool39_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0508 : BasePool := (.node gPool3p39_pool39_part_0444
    gPool3p39_pool39_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0509 : BasePool := (.node gPool3p39_pool39_part_0381
    gPool3p39_pool39_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p39_pool39_part_0510 : BasePool := (.node gPool3p39_pool39_part_0254
    gPool3p39_pool39_part_0509)

/-- Generated certificate root. -/
noncomputable def pool39 : BasePool := gPool3p39_pool39_part_0510

theorem pool39_ok : poolValid 17 29 dirs17 dirs29 pool39 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
