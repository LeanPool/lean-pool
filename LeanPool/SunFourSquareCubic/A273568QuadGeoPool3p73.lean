/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p73 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool73` for the quad geo pool3p73 case. -/
noncomputable abbrev gPool3p73_pool73Part0000 : BasePool := (.leaf ⟨((51, -3060, 6732), (-4500,
    -5355, -2400), (5868, -4080, -1899)), 0, 3, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0001 : BasePool := (.leaf ⟨((1825, -5770, 4250), (-4006,
    2815, 5542), (-5942, -3670, -2431)), 4, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0002 : BasePool := (.node gPool3p73_pool73Part0000
    gPool3p73_pool73Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0003 : BasePool := (.leaf ⟨((2639, -3298, -6070),
    (-290, -6545, 3430), (-6902, -986, -2465)), 1, 1, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0004 : BasePool := (.leaf ⟨((2639, 4550, 5198), (-1798,
    5825, -4186), (-6670, 230, 3185)), 1, 3, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0005 : BasePool := (.node gPool3p73_pool73Part0003
    gPool3p73_pool73Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0006 : BasePool := (.node gPool3p73_pool73Part0002
    gPool3p73_pool73Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0007 : BasePool := (.leaf ⟨((-7105, 1610,
    -1270), (-1450, -7183, -994), (-1450, -706, 7217)), 1, 5, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0008 : BasePool := (.leaf ⟨((-1199, -470,
    -7282), (4618, 5665, -1126), (5650, -4730, -625)), 2, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0009 : BasePool := (.node gPool3p73_pool73Part0007
    gPool3p73_pool73Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0010 : BasePool := (.leaf ⟨((335, -3970,
    -6230), (-6034, -3745, 2062), (-4262, 4990, -3409)), 2, 3, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0011 : BasePool := (.leaf ⟨((6385, 3502,
    -1286), (3470, -6511, -502), (-1370, -170, -7265)), 1, 6, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0012 : BasePool := (.node gPool3p73_pool73Part0010
    gPool3p73_pool73Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0013 : BasePool := (.node gPool3p73_pool73Part0009
    gPool3p73_pool73Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0014 : BasePool := (.node gPool3p73_pool73Part0006
    gPool3p73_pool73Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0015 : BasePool := (.leaf ⟨((-1941, -2988, -6480),
    (-4212,
    -4941, 3540), (-5760, 4620, -405)), 0, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0016 : BasePool := (.leaf ⟨((6145, 3850, 1450), (-2470,
    5537, -4234), (-3290, 3034, 5887)), 1, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0017 : BasePool := (.node gPool3p73_pool73Part0015
    gPool3p73_pool73Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0018 : BasePool := (.leaf ⟨((-6001, 170, 4318), (-3382,
    4415, -4874), (-2690, -5930, -3505)), 2, 3, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0019 : BasePool := (.leaf ⟨((5375, -2750, 4270), (1358,
    6769, 2650), (-4894, -1142, 5425)), 4, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0020 : BasePool := (.node gPool3p73_pool73Part0018
    gPool3p73_pool73Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0021 : BasePool := (.node gPool3p73_pool73Part0017
    gPool3p73_pool73Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0022 : BasePool := (.leaf ⟨((-1105, 1118, 7226), (-7310,
    1,
    -1118), (-170, -7310, 1105)), 1, 6, 18,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0023 : BasePool := (.leaf ⟨((-2801, 3382, 5950), (-6650,
    175, -3230), (-1618, -6574, 2975)), 1, 1, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0024 : BasePool := (.node gPool3p73_pool73Part0022
    gPool3p73_pool73Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0025 : BasePool := (.leaf ⟨((-2095, 2074, -6782), (170,
    -7055, -2210), (-7090, -782, 1951)), 4, 6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0026 : BasePool := (.leaf ⟨((-4255, -5930, -1190), (5146,
    -2785, -4522), (3178, -3430, 5729)), 4, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0027 : BasePool := (.node gPool3p73_pool73Part0025
    gPool3p73_pool73Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0028 : BasePool := (.node gPool3p73_pool73Part0024
    gPool3p73_pool73Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0029 : BasePool := (.node gPool3p73_pool73Part0021
    gPool3p73_pool73Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0030 : BasePool := (.node gPool3p73_pool73Part0014
    gPool3p73_pool73Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0031 : BasePool := (.leaf ⟨((-4367, -4706, 3670), (-5794,
    4433, -1210), (-1430,
    -3590, -6305)), 1, 1, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0032 : BasePool := (.leaf ⟨((-6305, -2210, -3170), (3298,
    -6239, -2210), (-2014,
    -3298, 6305)), 1, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0033 : BasePool := (.node gPool3p73_pool73Part0031
    gPool3p73_pool73Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0034 : BasePool := (.leaf ⟨((847, 6754, 2890), (7154,
    -97,
    -1870), (-1670,
    3010, -6545)), 1, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0035 : BasePool := (.leaf ⟨((4433, 4706, 3590), (-5794,
    4367, 1430), (-1210, -3670,
    6305)), 1, 4, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0036 : BasePool := (.node gPool3p73_pool73Part0034
    gPool3p73_pool73Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0037 : BasePool := (.node gPool3p73_pool73Part0033
    gPool3p73_pool73Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0038 : BasePool := (.leaf ⟨((-671, -7322, 790), (-3850,
    1025, 6230),
    (-6278, 154, -3905)), 1, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0039 : BasePool := (.leaf ⟨((-1679, -5378, -4790), (3950,
    3425, -5230),
    (6022, -3746, 2095)), 1, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0040 : BasePool := (.node gPool3p73_pool73Part0038
    gPool3p73_pool73Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0041 : BasePool := (.leaf ⟨((-1457, -26, 7250), (7226,
    -607,
    1450),
    (590, 7370, 145)), 2, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0042 : BasePool := (.leaf ⟨((5713, 1666, -4390), (-4466,
    4063, -4270), (1450,
    5950, 4145)), 2, 4, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0043 : BasePool := (.node gPool3p73_pool73Part0041
    gPool3p73_pool73Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0044 : BasePool := (.node gPool3p73_pool73Part0040
    gPool3p73_pool73Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0045 : BasePool := (.node gPool3p73_pool73Part0037
    gPool3p73_pool73Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0046 : BasePool := (.leaf ⟨((2975, -5650, 3730), (-6562,
    -3409, 70), (1666, -3338, -6385)), 2, 4, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0047 : BasePool := (.leaf ⟨((-2465, 6670, 2030), (5678,
    671,
    4690), (4046, 3122, -5345)), 2, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0048 : BasePool := (.node gPool3p73_pool73Part0046
    gPool3p73_pool73Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0049 : BasePool := (.leaf ⟨((65, 6970, -2470), (-1142,
    -2431,
    -6890), (-7306, 442, 1055)), 3, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0050 : BasePool := (.leaf ⟨((6511, 1190, 3298), (-1498,
    -5345, 4886),
    (3170, -4970, -4465)), 3, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0051 : BasePool := (.node gPool3p73_pool73Part0049
    gPool3p73_pool73Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0052 : BasePool := (.node gPool3p73_pool73Part0048
    gPool3p73_pool73Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0053 : BasePool := (.leaf ⟨((-145, -7370, 590), (6554,
    145,
    3422), (-3422, 590, 6529)), 3, 2, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0054 : BasePool := (.leaf ⟨((1937, 1534, -6970), (-2834,
    -6463,
    -2210), (-6550, 3250, -1105)), 3, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0055 : BasePool := (.node gPool3p73_pool73Part0053
    gPool3p73_pool73Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0056 : BasePool := (.leaf ⟨((-5119, 5158, -1370), (-5270,
    -5185, 170), (-842, 1094, 7265)), 4, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0057 : BasePool := (.leaf ⟨((-3841, -2438, 5830), (5830,
    1265,
    4370), (-2438, 6866, 1265)), 4, 1, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0058 : BasePool := (.node gPool3p73_pool73Part0056
    gPool3p73_pool73Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0059 : BasePool := (.node gPool3p73_pool73Part0055
    gPool3p73_pool73Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0060 : BasePool := (.node gPool3p73_pool73Part0052
    gPool3p73_pool73Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0061 : BasePool := (.node gPool3p73_pool73Part0045
    gPool3p73_pool73Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0062 : BasePool := (.node gPool3p73_pool73Part0030
    gPool3p73_pool73Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0063 : BasePool := (.leaf ⟨((-527, -5986, 4310), (2414,
    -4223, -5570), (6970, 1010, 2255)), 4, 1, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0064 : BasePool := (.leaf ⟨((-3551, 5270, 3782), (3782,
    5185, -3674), (-5270, 170, -5185)), 4, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0065 : BasePool := (.node gPool3p73_pool73Part0063
    gPool3p73_pool73Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0066 : BasePool := (.leaf ⟨((-4607, -1870, 5474), (-4990,
    -2255, -4970), (2926, -6790, 143)), 4, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0067 : BasePool := (.leaf ⟨((-5999, -4270, -682), (1618,
    -1135, -7126), (4010, -5930, 1855)), 4, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0068 : BasePool := (.node gPool3p73_pool73Part0066
    gPool3p73_pool73Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0069 : BasePool := (.node gPool3p73_pool73Part0065
    gPool3p73_pool73Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0070 : BasePool := (.leaf ⟨((-5185, -5270, -170), (3782,
    -3551, -5270), (3674, -3782, 5185)), 4, 4, 1,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0071 : BasePool := (.leaf ⟨((463, -6034, 4250), (-1666,
    4063, 5950), (-7190, -1330, -1105)), 4, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0072 : BasePool := (.node gPool3p73_pool73Part0070
    gPool3p73_pool73Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0073 : BasePool := (.leaf ⟨((-5537, -3034, -3850), (4234,
    -5887, -1450), (-2470, -3290, 6145)), 4, 4, 5,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0074 : BasePool := (.leaf ⟨((-3073, -2486, 6250), (-5786,
    -2527, -3850), (3430, -6490, -895)), 4, 4, 14,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0075 : BasePool := (.node gPool3p73_pool73Part0073
    gPool3p73_pool73Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0076 : BasePool := (.node gPool3p73_pool73Part0072
    gPool3p73_pool73Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0077 : BasePool := (.node gPool3p73_pool73Part0069
    gPool3p73_pool73Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0078 : BasePool := (.leaf ⟨((5999, 1618, -4010), (4270,
    -1135, 5930), (682, -7126,
    -1855)), 4, 4, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0079 : BasePool := (.leaf ⟨((6319, -2210, 3142), (-2942,
    1105, 6694), (-2470, -6970,
    65)), 1, 2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0080 : BasePool := (.node gPool3p73_pool73Part0078
    gPool3p73_pool73Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0081 : BasePool := (.leaf ⟨((-6001, -4318, -170), (-1310,
    2095, -6970), (4118, -5626,
    -2465)), 2, 1, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0082 : BasePool := (.leaf ⟨((-5887, 1870, -4066), (-290,
    6545, 3430), (4466, 2890,
    -5137)), 3, 2, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0083 : BasePool := (.node gPool3p73_pool73Part0081
    gPool3p73_pool73Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0084 : BasePool := (.node gPool3p73_pool73Part0080
    gPool3p73_pool73Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0085 : BasePool := (.leaf ⟨((-7055, 1930, -1090), (-2074,
    -4465, 5518),
    (782, 5570, 4801)), 2, 2, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0086 : BasePool := (.leaf ⟨((-6385, -3130, -2030), (-986,
    -2465, 6902),
    (-3598, 6230, 1711)), 2, 2, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0087 : BasePool := (.node gPool3p73_pool73Part0085
    gPool3p73_pool73Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0088 : BasePool := (.leaf ⟨((-4913, -4334, -3430),
    (-1666,
    5537,
    -4610), (5270, -2290, -4655)), 2, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0089 : BasePool := (.leaf ⟨((-65, 3470, 6530), (4094,
    5455,
    -2858),
    (-6158, 3590, -1969)), 4, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0090 : BasePool := (.node gPool3p73_pool73Part0088
    gPool3p73_pool73Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0091 : BasePool := (.node gPool3p73_pool73Part0087
    gPool3p73_pool73Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0092 : BasePool := (.node gPool3p73_pool73Part0084
    gPool3p73_pool73Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0093 : BasePool := (.node gPool3p73_pool73Part0077
    gPool3p73_pool73Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0094 : BasePool := (.leaf ⟨((-6463, -2834,
    -2210), (1534, 1937, -6970), (3250, -6550, -1105)), 4, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0095 : BasePool := (.leaf ⟨((1343, 7174,
    -1190), (-5174, 1793, 4970), (5110, -70, 5345)), 4, 1, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0096 : BasePool := (.node gPool3p73_pool73Part0094
    gPool3p73_pool73Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0097 : BasePool := (.leaf ⟨((-4063,
    -6034, -1330), (-1666, -463, 7190), (-5950, 4250, -1105)), 1, 1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0098 : BasePool := (.leaf ⟨((-4913,
    -4334, 3430), (-1666, 5537, 4610), (-5270, 2290, -4655)), 1, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0099 : BasePool := (.node gPool3p73_pool73Part0097
    gPool3p73_pool73Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0100 : BasePool := (.node gPool3p73_pool73Part0096
    gPool3p73_pool73Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0101 : BasePool := (.leaf ⟨((5423, -1450, 4814), (-4250,
    -5105, 3250), (2686, -5150, -4577)), 1, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0102 : BasePool := (.leaf ⟨((5397, -396, -5040), (-1260,
    -7245, -780), (-4896, 1428, -5355)), 0, 4, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0103 : BasePool := (.node gPool3p73_pool73Part0101
    gPool3p73_pool73Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0104 : BasePool := (.leaf ⟨((4769, 958, -5570), (5650,
    -625,
    4730), (142, -7306, -1135)), 4, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0105 : BasePool := (.leaf ⟨((-4255, -5146, 3178), (-5930,
    2785, -3430), (1190, -4522, -5729)), 2, 6, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0106 : BasePool := (.node gPool3p73_pool73Part0104
    gPool3p73_pool73Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0107 : BasePool := (.node gPool3p73_pool73Part0103
    gPool3p73_pool73Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0108 : BasePool := (.node gPool3p73_pool73Part0100
    gPool3p73_pool73Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0109 : BasePool := (.leaf ⟨((-6305, -3170, -2210), (2014,
    -6305, 3298), (-3298, 2210,
    6239)), 1, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0110 : BasePool := (.leaf ⟨((335, 2270, -7030), (562,
    7009,
    2290), (7366, -638, 145)), 1, 4,
    7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0111 : BasePool := (.node gPool3p73_pool73Part0109
    gPool3p73_pool73Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0112 : BasePool := (.leaf ⟨((2465, -6862, -1234), (-4930,
    -2641, 4838), (-4930, -790, -5455)), 1,
    6, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0113 : BasePool := (.leaf ⟨((-6287, -166, -3890), (-1766,
    -6463, 3130), (-3470, 3590, 5455)), 3, 1,
    15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0114 : BasePool := (.node gPool3p73_pool73Part0112
    gPool3p73_pool73Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0115 : BasePool := (.node gPool3p73_pool73Part0111
    gPool3p73_pool73Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0116 : BasePool := (.leaf ⟨((-6001, -170, -4318), (-4118,
    2465, 5626), (1310, 6970,
    -2095)), 3, 2, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0117 : BasePool := (.leaf ⟨((4945, 2030, 5110), (5474,
    -2465, -4318), (518, 6670, -3151)),
    3, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0118 : BasePool := (.node gPool3p73_pool73Part0116
    gPool3p73_pool73Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0119 : BasePool := (.leaf ⟨((527, -2570, 6914), (-6970,
    2095, 1310), (-2414, -6610, -2273)),
    3, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0120 : BasePool := (.leaf ⟨((-1919, -1258, 7030), (-7030,
    1615, -1630), (-1258, -7106, -1615)), 3,
    4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0121 : BasePool := (.node gPool3p73_pool73Part0119
    gPool3p73_pool73Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0122 : BasePool := (.node gPool3p73_pool73Part0118
    gPool3p73_pool73Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0123 : BasePool := (.node gPool3p73_pool73Part0115
    gPool3p73_pool73Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0124 : BasePool := (.node gPool3p73_pool73Part0108
    gPool3p73_pool73Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0125 : BasePool := (.node gPool3p73_pool73Part0093
    gPool3p73_pool73Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0126 : BasePool := (.node gPool3p73_pool73Part0062
    gPool3p73_pool73Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0127 : BasePool := (.leaf ⟨((-4303, 4954, 3410), (5654,
    1903, 4370), (2050, 5150, -4895)), 3, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0128 : BasePool := (.leaf ⟨((-2161, -6698, -2270),
    (-6970,
    1615,
    1870), (-1198, 2686, -6785)), 4, 1, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0129 : BasePool := (.node gPool3p73_pool73Part0127
    gPool3p73_pool73Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0130 : BasePool := (.leaf ⟨((-3535, 1270, 6370), (-3718,
    5551, -3170), (-5326, -4718, -2015)), 4, 1, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0131 : BasePool := (.leaf ⟨((-3695, -5410, -3430),
    (-6398,
    3311, 1670), (314, 3802, -6335)), 4, 1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0132 : BasePool := (.node gPool3p73_pool73Part0130
    gPool3p73_pool73Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0133 : BasePool := (.node gPool3p73_pool73Part0129
    gPool3p73_pool73Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0134 : BasePool := (.leaf ⟨((-1727, -3886, 6050),
    (-2686, -5423, -4250), (6670, -3190, -145)), 4, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0135 : BasePool := (.leaf ⟨((-2767, -5606, -3950),
    (1594, 3617, -6250), (6670, -3190, -145)), 4, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0136 : BasePool := (.node gPool3p73_pool73Part0134
    gPool3p73_pool73Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0137 : BasePool := (.leaf ⟨((-2737, 4234, 5410),
    (3434, 5887, -2870), (-5950, 1450, -4145)), 4, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0138 : BasePool := (.leaf ⟨((-4415, 170, 5930), (-5626,
    -2465, -4118), (1882, -6970, 1601)), 4, 2, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0139 : BasePool := (.node gPool3p73_pool73Part0137
    gPool3p73_pool73Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0140 : BasePool := (.node gPool3p73_pool73Part0136
    gPool3p73_pool73Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0141 : BasePool := (.node gPool3p73_pool73Part0133
    gPool3p73_pool73Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0142 : BasePool := (.leaf ⟨((7105,
    2030, 290), (526, -2815, 6818), (1982, -6530, -2849)), 4, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0143 : BasePool := (.leaf ⟨((-1615, 4930,
    -5270), (7106, 145, -2042), (-1258, -5510, -4769)), 4, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0144 : BasePool := (.node gPool3p73_pool73Part0142
    gPool3p73_pool73Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0145 : BasePool := (.leaf ⟨((-673,
    -2330, -6986), (-5510, -4495, 2030), (-4886, 5390, -1327)), 4, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0146 : BasePool := (.leaf ⟨((-5423,
    -3190, -3886), (4250, 145, -6050), (2686, -6670, 1727)), 4, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0147 : BasePool := (.node gPool3p73_pool73Part0145
    gPool3p73_pool73Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0148 : BasePool := (.node gPool3p73_pool73Part0144
    gPool3p73_pool73Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0149 : BasePool := (.leaf ⟨((527, -986, -7310), (5014,
    5423,
    -370), (5410, -4930, 1055)), 4, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0150 : BasePool := (.leaf ⟨((-5537,
    3034, 3850), (-4234, -5887, -1450), (2470, -3290, 6145)), 1, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0151 : BasePool := (.node gPool3p73_pool73Part0149
    gPool3p73_pool73Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0152 : BasePool := (.leaf ⟨((1343, 1190, -7174), (-1450,
    -7105, -1450), (-7126, 1670, -1057)), 1, 3, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0153 : BasePool := (.leaf ⟨((5137, -4066, 3430), (-4466,
    -5887, -290), (2890, -1870, -6545)), 3, 4, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0154 : BasePool := (.node gPool3p73_pool73Part0152
    gPool3p73_pool73Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0155 : BasePool := (.node gPool3p73_pool73Part0151
    gPool3p73_pool73Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0156 : BasePool := (.node gPool3p73_pool73Part0148
    gPool3p73_pool73Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0157 : BasePool := (.node gPool3p73_pool73Part0141
    gPool3p73_pool73Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0158 : BasePool := (.leaf ⟨((3857, -2926, -5590), (3074,
    6593, -1330), (5510, -1630, 4655)),
    1, 4, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0159 : BasePool := (.leaf ⟨((4945, -2030, 5110), (-5474,
    -2465, 4318), (518, -6670, -3151)), 1, 2,
    5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0160 : BasePool := (.node gPool3p73_pool73Part0158
    gPool3p73_pool73Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0161 : BasePool := (.leaf ⟨((2095, 5930, -3890), (-6854,
    2735, 478), (1822, 3470, 6271)), 3, 2, 6,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0162 : BasePool := (.leaf ⟨((6769, 1142, -2750), (2650,
    -5425, 4270), (-1358, -4894, -5375)), 3, 1, 12,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0163 : BasePool := (.node gPool3p73_pool73Part0161
    gPool3p73_pool73Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0164 : BasePool := (.node gPool3p73_pool73Part0160
    gPool3p73_pool73Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0165 : BasePool := (.leaf ⟨((5375, 4270, 2750), (2674,
    1025,
    -6818), (-4318, 5950, -799)),
    3, 2, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0166 : BasePool := (.leaf ⟨((1057, -1450, -7174), (1670,
    7105, -1190), (7126, -1450, 1343)), 4, 2,
    4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0167 : BasePool := (.node gPool3p73_pool73Part0165
    gPool3p73_pool73Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0168 : BasePool := (.leaf ⟨((-2737, 5410, 4234), (-5950,
    -4145, 1450), (3434, -2870, 5887)), 4, 2,
    17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0169 : BasePool := (.leaf ⟨((-2815, -2030, -6530),
    (-6398,
    -1711, 3290), (-2414, 6902, -1105)), 4, 4, 14,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0170 : BasePool := (.node gPool3p73_pool73Part0168
    gPool3p73_pool73Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0171 : BasePool := (.node gPool3p73_pool73Part0167
    gPool3p73_pool73Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0172 : BasePool := (.node gPool3p73_pool73Part0164
    gPool3p73_pool73Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0173 : BasePool := (.leaf ⟨((6545, -3430, 290), (-2890,
    -5137, 4466), (-1870, -4066,
    -5887)), 1, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0174 : BasePool := (.leaf ⟨((-6511, 1498, -3170), (-1190,
    5345, 4970), (3298, 4886,
    -4465)), 4, 4, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0175 : BasePool := (.node gPool3p73_pool73Part0173
    gPool3p73_pool73Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0176 : BasePool := (.leaf ⟨((-5249, -782, -5150), (4930,
    1615, -5270), (1682,
    -7174, -625)), 1, 1, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0177 : BasePool := (.leaf ⟨((-625, 5150, 5270), (-7358,
    -719, -170), (394, -5258,
    5185)), 1, 1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0178 : BasePool := (.node gPool3p73_pool73Part0176
    gPool3p73_pool73Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0179 : BasePool := (.node gPool3p73_pool73Part0175
    gPool3p73_pool73Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0180 : BasePool := (.leaf ⟨((4063, -4466, 4270), (1666,
    5713, 4390), (-5950,
    -1450, 4145)), 1, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0181 : BasePool := (.leaf ⟨((5713, -2234, -4130), (-4234,
    -5263, -3010), (-2030,
    4690, -5345)), 1, 4, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0182 : BasePool := (.node gPool3p73_pool73Part0180
    gPool3p73_pool73Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0183 : BasePool := (.leaf ⟨((5713, 2234, -4130), (4234,
    -5263, 3010),
    (-2030, -4690, -5345)), 3, 1, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0184 : BasePool := (.leaf ⟨((6929, -2578, 170), (-1010,
    -2255, 6970),
    (-2378, -6554, -2465)), 1, 1, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0185 : BasePool := (.node gPool3p73_pool73Part0183
    gPool3p73_pool73Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0186 : BasePool := (.node gPool3p73_pool73Part0182
    gPool3p73_pool73Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0187 : BasePool := (.node gPool3p73_pool73Part0179
    gPool3p73_pool73Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0188 : BasePool := (.node gPool3p73_pool73Part0172
    gPool3p73_pool73Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0189 : BasePool := (.node gPool3p73_pool73Part0157
    gPool3p73_pool73Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0190 : BasePool := (.leaf ⟨((-1825,
    6770, -2350), (4250, 2975, 5270), (5770, -50, -4625)), 1, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0191 : BasePool := (.leaf ⟨((463, -4250,
    6034), (-7190, 1105, 1330), (-1666, -5950, -4063)), 1, 2, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0192 : BasePool := (.node gPool3p73_pool73Part0190
    gPool3p73_pool73Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0193 : BasePool := (.leaf ⟨((-497,
    -3590, -6446), (6170, -3745, 1610), (-4046, -5270, 3247)), 1, 2, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0194 : BasePool := (.leaf ⟨((-5857,
    4010, -2074), (890, -2305, -6970), (-4426, -5770, 1343)), 1, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0195 : BasePool := (.node gPool3p73_pool73Part0193
    gPool3p73_pool73Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0196 : BasePool := (.node gPool3p73_pool73Part0192
    gPool3p73_pool73Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0197 : BasePool := (.leaf ⟨((-671, 790, -7322), (-6278,
    -3905, 154), (-3850, 6230, 1025)), 1, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0198 : BasePool := (.leaf ⟨((-2975, -986, -6698), (-6230,
    -2465, 3130), (-2650, 6902, 161)), 1, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0199 : BasePool := (.node gPool3p73_pool73Part0197
    gPool3p73_pool73Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0200 : BasePool := (.leaf ⟨((4495, -3746, 4522), (-2030,
    -6335, -3230), (5510, 722, -4879)), 1, 5, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0201 : BasePool := (.leaf ⟨((527, 986, -7310), (-5014,
    5423,
    370), (5410, 4930, 1055)), 2, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0202 : BasePool := (.node gPool3p73_pool73Part0200
    gPool3p73_pool73Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0203 : BasePool := (.node gPool3p73_pool73Part0199
    gPool3p73_pool73Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0204 : BasePool := (.node gPool3p73_pool73Part0196
    gPool3p73_pool73Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0205 : BasePool := (.leaf ⟨((-4255, 2210, -5630), (5458,
    4369, -2410), (2606, -5542, -4145)), 2, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0206 : BasePool := (.leaf ⟨((-143, -5474, 4970), (2926,
    -4607, -4990), (6790, 1870, 2255)), 2, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0207 : BasePool := (.node gPool3p73_pool73Part0205
    gPool3p73_pool73Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0208 : BasePool := (.leaf ⟨((6511, 3298, 1190), (-3170,
    4465, 4970), (1498, -4886, 5345)), 2, 1, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0209 : BasePool := (.leaf ⟨((-1025, 4270, -5950), (-2674,
    5375, 4318), (6818, 2750, 799)), 2, 2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0210 : BasePool := (.node gPool3p73_pool73Part0208
    gPool3p73_pool73Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0211 : BasePool := (.node gPool3p73_pool73Part0207
    gPool3p73_pool73Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0212 : BasePool := (.leaf ⟨((3745, 3970, -4990), (-6034,
    335, -4262), (-2062, 6230, 3409)), 2, 2, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0213 : BasePool := (.leaf ⟨((-2735, 5770, -3730), (-6826,
    -1825, 2182), (782, 4250, 6001)), 2, 2, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0214 : BasePool := (.node gPool3p73_pool73Part0212
    gPool3p73_pool73Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0215 : BasePool := (.leaf ⟨((-5537, 3850, -3034), (-2470,
    -6145, -3290), (-4234, -1450, 5887)), 2, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0216 : BasePool := (.leaf ⟨((-2479, 6650, -2078), (-2822,
    -2975, -6154), (-6370, -1270, 3535)), 2, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0217 : BasePool := (.node gPool3p73_pool73Part0215
    gPool3p73_pool73Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0218 : BasePool := (.node gPool3p73_pool73Part0214
    gPool3p73_pool73Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0219 : BasePool := (.node gPool3p73_pool73Part0211
    gPool3p73_pool73Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0220 : BasePool := (.node gPool3p73_pool73Part0204
    gPool3p73_pool73Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0221 : BasePool := (.leaf ⟨((-2161, 6698, -2270), (6970,
    1615, -1870), (-1198, -2686,
    -6785)), 2, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0222 : BasePool := (.leaf ⟨((-6671, 3178, 290), (-3130,
    -6385, -2030), (-622, -1954,
    7105)), 2, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0223 : BasePool := (.node gPool3p73_pool73Part0221
    gPool3p73_pool73Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0224 : BasePool := (.leaf ⟨((-3535, -1270, 6370), (3718,
    5551, 3170), (-5326, 4718,
    -2015)), 2, 4, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0225 : BasePool := (.leaf ⟨((-3695, 5410, -3430), (6398,
    3311, -1670), (314, -3802,
    -6335)), 2, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0226 : BasePool := (.node gPool3p73_pool73Part0224
    gPool3p73_pool73Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0227 : BasePool := (.node gPool3p73_pool73Part0223
    gPool3p73_pool73Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0228 : BasePool := (.leaf ⟨((-1727, 3886, 6050), (2686,
    -5423, 4250),
    (6670, 3190, -145)), 2, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0229 : BasePool := (.leaf ⟨((-2737, -4234, 5410), (-3434,
    5887, 2870), (-5950,
    -1450, -4145)), 2, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0230 : BasePool := (.node gPool3p73_pool73Part0228
    gPool3p73_pool73Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0231 : BasePool := (.leaf ⟨((799, 782, -7310), (-6610,
    3295,
    -370), (3218,
    6574, 1055)), 3, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0232 : BasePool := (.leaf ⟨((5713, -4390, 1666), (1450,
    4145, 5950), (-4466, -4270,
    4063)), 3, 3, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0233 : BasePool := (.node gPool3p73_pool73Part0231
    gPool3p73_pool73Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0234 : BasePool := (.node gPool3p73_pool73Part0230
    gPool3p73_pool73Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0235 : BasePool := (.node gPool3p73_pool73Part0227
    gPool3p73_pool73Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0236 : BasePool := (.leaf ⟨((2975, 3730, -5650), (1666,
    -6385,
    -3338), (-6562, 70, -3409)), 3, 3, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0237 : BasePool := (.leaf ⟨((337, -1066, -7310), (6634,
    3263, -170),
    (3250, -6550, 1105)), 3, 4, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0238 : BasePool := (.node gPool3p73_pool73Part0236
    gPool3p73_pool73Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0239 : BasePool := (.leaf ⟨((-2735, -2662, 6334), (5770,
    -4591, 562),
    (3730, 5150, 3775)), 3, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0240 : BasePool := (.leaf ⟨((65, 2206, 7058), (6530,
    3295,
    -1090), (-3470,
    6242, -1919)), 3, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0241 : BasePool := (.node gPool3p73_pool73Part0239
    gPool3p73_pool73Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0242 : BasePool := (.node gPool3p73_pool73Part0238
    gPool3p73_pool73Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0243 : BasePool := (.leaf ⟨((-2465, -4930, 4930), (-3430,
    -3695,
    -5410), (6070, -4090, -1055)), 3, 0, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0244 : BasePool := (.leaf ⟨((-7327, 986, 170), (614,
    5423,
    -4990),
    (-790, -4930, -5455)), 1, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0245 : BasePool := (.node gPool3p73_pool73Part0243
    gPool3p73_pool73Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0246 : BasePool := (.leaf ⟨((-3695, 4090, 4930), (5410,
    -1055, 4930),
    (3430, 6070, -2465)), 1, 0, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0247 : BasePool := (.leaf ⟨((-6785, -2570, -1430), (-694,
    -2095, 7058),
    (-2858, 6610, 1681)), 1, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0248 : BasePool := (.node gPool3p73_pool73Part0246
    gPool3p73_pool73Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0249 : BasePool := (.node gPool3p73_pool73Part0245
    gPool3p73_pool73Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0250 : BasePool := (.node gPool3p73_pool73Part0242
    gPool3p73_pool73Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0251 : BasePool := (.node gPool3p73_pool73Part0235
    gPool3p73_pool73Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0252 : BasePool := (.node gPool3p73_pool73Part0220
    gPool3p73_pool73Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0253 : BasePool := (.node gPool3p73_pool73Part0189
    gPool3p73_pool73Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0254 : BasePool := (.node gPool3p73_pool73Part0126
    gPool3p73_pool73Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0255 : BasePool := (.leaf ⟨((-4255, 3178, -5146), (1190,
    -5729, -4522), (-5930, -3430, 2785)), 3, 5, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0256 : BasePool := (.leaf ⟨((1855, -2338, 6766), (6110,
    4159, -238), (-3730, 5650, 2975)), 3, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0257 : BasePool := (.node gPool3p73_pool73Part0255
    gPool3p73_pool73Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0258 : BasePool := (.leaf ⟨((5375, -4270, 2750), (-2674,
    1025, 6818), (-4318, -5950, -799)), 1, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0259 : BasePool := (.leaf ⟨((-1615, 5270, -4930), (-6602,
    961, 3190), (2914, 5098, 4495)), 1, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0260 : BasePool := (.node gPool3p73_pool73Part0258
    gPool3p73_pool73Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0261 : BasePool := (.node gPool3p73_pool73Part0257
    gPool3p73_pool73Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0262 : BasePool := (.leaf ⟨((545, -7366, 362), (2630,
    -145,
    -6910), (6890, 638, 2609)), 1, 5, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0263 : BasePool := (.leaf ⟨((-5423, 3886, -3190), (4114,
    6127, 470), (2890, -1430, -6655)), 2, 1, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0264 : BasePool := (.node gPool3p73_pool73Part0262
    gPool3p73_pool73Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0265 : BasePool := (.leaf ⟨((-2737, -5410, 4234), (5950,
    -4145, -1450), (3434, 2870, 5887)), 2, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0266 : BasePool := (.leaf ⟨((1729, -5590, 4522), (-22,
    -4655, -5746), (7190, 1330, -1105)), 3, 2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0267 : BasePool := (.node gPool3p73_pool73Part0265
    gPool3p73_pool73Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0268 : BasePool := (.node gPool3p73_pool73Part0264
    gPool3p73_pool73Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0269 : BasePool := (.node gPool3p73_pool73Part0261
    gPool3p73_pool73Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0270 : BasePool := (.leaf ⟨((-6385, -2030, -3130),
    (-3598,
    1711, 6230), (-986, 6902, -2465)), 3, 1,
    14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0271 : BasePool := (.leaf ⟨((-2465, -4930, 4930), (-6070,
    -1055, -4090), (3430, -5410, -3695)), 3, 0, 11,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0272 : BasePool := (.node gPool3p73_pool73Part0270
    gPool3p73_pool73Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0273 : BasePool := (.leaf ⟨((3425, 3746, 5378), (5230,
    2095,
    -4790), (-3950, 6022, -1679)), 1, 5, 8,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0274 : BasePool := (.leaf ⟨((6335, -3562, -1366), (-3430,
    -4159, -5062), (1670, 4970, -5215)), 1, 5, 9,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0275 : BasePool := (.node gPool3p73_pool73Part0273
    gPool3p73_pool73Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0276 : BasePool := (.node gPool3p73_pool73Part0272
    gPool3p73_pool73Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0277 : BasePool := (.leaf ⟨((545, -6238, -3934), (-6110,
    -2591, 3262), (-4130, 3010,
    -5345)), 1, 5, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0278 : BasePool := (.leaf ⟨((-3505, 5930, 2690), (-5510,
    -1073, -4814), (-3470, -4286,
    4927)), 1, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0279 : BasePool := (.node gPool3p73_pool73Part0277
    gPool3p73_pool73Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0280 : BasePool := (.leaf ⟨((7105, 526, -1982), (-2030,
    2815, -6530), (290, 6818,
    2849)), 1, 5, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0281 : BasePool := (.leaf ⟨((-895, -1150, 7250), (7310,
    527,
    986), (-670, 7286, 1073)), 1,
    5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0282 : BasePool := (.node gPool3p73_pool73Part0280
    gPool3p73_pool73Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0283 : BasePool := (.node gPool3p73_pool73Part0279
    gPool3p73_pool73Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0284 : BasePool := (.node gPool3p73_pool73Part0276
    gPool3p73_pool73Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0285 : BasePool := (.node gPool3p73_pool73Part0269
    gPool3p73_pool73Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0286 : BasePool := (.leaf ⟨((1105, -6530, -3290), (-5950,
    -2737,
    3434), (-4250, 2134, -5663)), 1, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0287 : BasePool := (.leaf ⟨((4255, -518, -6026), (1610,
    7199, 518),
    (5830, -1610, 4255)), 1, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0288 : BasePool := (.node gPool3p73_pool73Part0286
    gPool3p73_pool73Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0289 : BasePool := (.leaf ⟨((-6305, -134, 3862), (1430,
    6785, 2570),
    (-3590, 2938, -5759)), 1, 6, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0290 : BasePool := (.leaf ⟨((2641, 4838, 4930), (790,
    -5455,
    4930), (6862,
    -1234, -2465)), 3, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0291 : BasePool := (.node gPool3p73_pool73Part0289
    gPool3p73_pool73Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0292 : BasePool := (.node gPool3p73_pool73Part0288
    gPool3p73_pool73Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0293 : BasePool := (.leaf ⟨((-929, 5378, 4990), (7310,
    1105,
    170),
    (-622, 4954, -5455)), 3, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0294 : BasePool := (.leaf ⟨((-4145, -274, 6118), (-4270,
    5425, -2650),
    (-4390, -5018, -3199)), 3, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0295 : BasePool := (.node gPool3p73_pool73Part0293
    gPool3p73_pool73Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0296 : BasePool := (.leaf ⟨((-3745, -182, 6374), (3590,
    6049, 2282),
    (-5270, 4250, -2975)), 3, 5, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0297 : BasePool := (.leaf ⟨((-1105, -170, 7310), (950,
    7327,
    314), (-7250,
    986, -1073)), 3, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0298 : BasePool := (.node gPool3p73_pool73Part0296
    gPool3p73_pool73Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0299 : BasePool := (.node gPool3p73_pool73Part0295
    gPool3p73_pool73Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0300 : BasePool := (.node gPool3p73_pool73Part0292
    gPool3p73_pool73Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0301 : BasePool := (.leaf ⟨((6785, -134, -2938), (-1430,
    6305, -3590), (2570, 3862, 5759)), 3, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0302 : BasePool := (.leaf ⟨((-4895, 5150, 2050), (-2050,
    -4223,
    5714), (5150, 3214, 4223)), 3, 6, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0303 : BasePool := (.node gPool3p73_pool73Part0301
    gPool3p73_pool73Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0304 : BasePool := (.leaf ⟨((-3535, -4838, 4334), (6170,
    -959,
    3962), (-2030, 5510, 4495)), 3, 6, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0305 : BasePool := (.leaf ⟨((-3295, 1090, -6530), (6242,
    -1919,
    -3470), (-2206, -7058, -65)), 4, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0306 : BasePool := (.node gPool3p73_pool73Part0304
    gPool3p73_pool73Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0307 : BasePool := (.node gPool3p73_pool73Part0303
    gPool3p73_pool73Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0308 : BasePool := (.leaf ⟨((-3295, -4790, 4570),
    (4262, -5441, -2630), (5066, 1462, 5185)), 4, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0309 : BasePool := (.leaf ⟨((-6385, 3178, 1954),
    (-3130, -6671, 622), (2030, -290, 7105)), 4, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0310 : BasePool := (.node gPool3p73_pool73Part0308
    gPool3p73_pool73Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0311 : BasePool := (.leaf ⟨((895, 6830, 2690),
    (7250, -1247, 754), (1150, 2546, -6847)), 4, 5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0312 : BasePool := (.leaf ⟨((6145, -1450, -3850), (-1450,
    5713, -4466), (3850, 4466, 4463)), 4, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0313 : BasePool := (.node gPool3p73_pool73Part0311
    gPool3p73_pool73Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0314 : BasePool := (.node gPool3p73_pool73Part0310
    gPool3p73_pool73Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0315 : BasePool := (.node gPool3p73_pool73Part0307
    gPool3p73_pool73Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0316 : BasePool := (.node gPool3p73_pool73Part0300
    gPool3p73_pool73Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0317 : BasePool := (.node gPool3p73_pool73Part0285
    gPool3p73_pool73Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0318 : BasePool := (.leaf ⟨((545, 6238, 3934), (6110,
    -2591,
    3262), (4130, 3010, -5345)), 4, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0319 : BasePool := (.leaf ⟨((1615, -1258, 7106), (5270,
    -4769, -2042), (4930, 5510, -145)), 4, 5, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0320 : BasePool := (.node gPool3p73_pool73Part0318
    gPool3p73_pool73Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0321 : BasePool := (.leaf ⟨((-145, -3950, -6250), (-4930,
    -4607, 3026), (-5510, 4226, -2543)), 3, 6, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0322 : BasePool := (.leaf ⟨((-3535, 5326, -3718), (6370,
    2015, -3170), (-1270, -4718, -5551)), 3, 6, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0323 : BasePool := (.node gPool3p73_pool73Part0321
    gPool3p73_pool73Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0324 : BasePool := (.node gPool3p73_pool73Part0320
    gPool3p73_pool73Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0325 : BasePool := (.leaf ⟨((-6545, 3434, 238), (470,
    385,
    7370), (3410, 6538, -559)), 3, 6, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0326 : BasePool := (.leaf ⟨((-895, -926, 7282), (670,
    7295,
    1010), (-7310, 782, -799)), 4, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0327 : BasePool := (.node gPool3p73_pool73Part0325
    gPool3p73_pool73Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0328 : BasePool := (.leaf ⟨((-4495, -1090, -5770), (1682,
    -7201, 50), (-5626, -1282, 4625)), 1, 4, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0329 : BasePool := (.leaf ⟨((1073, 5510, 4814), (-4570,
    -3295, 4790), (5714, -3670, 2927)), 1, 2, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0330 : BasePool := (.node gPool3p73_pool73Part0328
    gPool3p73_pool73Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0331 : BasePool := (.node gPool3p73_pool73Part0327
    gPool3p73_pool73Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0332 : BasePool := (.node gPool3p73_pool73Part0324
    gPool3p73_pool73Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0333 : BasePool := (.leaf ⟨((-4321, -922, 5930), (-5510,
    3505, -3470), (-2378, -6446, -2735)), 1,
    4, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0334 : BasePool := (.leaf ⟨((2975, 5650, -3730), (6562,
    -3409, 70), (-1666, -3338, -6385)), 3, 1, 17,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0335 : BasePool := (.node gPool3p73_pool73Part0333
    gPool3p73_pool73Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0336 : BasePool := (.leaf ⟨((6815, 2842, -406), (-70,
    -881,
    -7342), (-2870, 6770, -785)), 3, 6, 16,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0337 : BasePool := (.leaf ⟨((-5185, 394, 5258), (-5270,
    -625, -5150), (170, -7358, 719)), 3, 6, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0338 : BasePool := (.node gPool3p73_pool73Part0336
    gPool3p73_pool73Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0339 : BasePool := (.node gPool3p73_pool73Part0335
    gPool3p73_pool73Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0340 : BasePool := (.leaf ⟨((6545, 290, -3430), (-1870,
    -5887, -4066), (-2890, 4466, -5137)), 1, 5,
    18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0341 : BasePool := (.leaf ⟨((7295, 1078, 554), (1190,
    -5729,
    -4522), (-230, 4550, -5825)), 3, 5, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0342 : BasePool := (.node gPool3p73_pool73Part0340
    gPool3p73_pool73Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0343 : BasePool := (.leaf ⟨((7295, -1078, 554), (-1190,
    -5729, 4522), (-230, -4550, -5825)), 1, 6, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0344 : BasePool := (.leaf ⟨((5825, 3778, 2546), (-3950,
    2129, 5878), (2270, -5990, 3695)), 3, 6, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0345 : BasePool := (.node gPool3p73_pool73Part0343
    gPool3p73_pool73Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0346 : BasePool := (.node gPool3p73_pool73Part0342
    gPool3p73_pool73Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0347 : BasePool := (.node gPool3p73_pool73Part0339
    gPool3p73_pool73Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0348 : BasePool := (.node gPool3p73_pool73Part0332
    gPool3p73_pool73Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0349 : BasePool := (.leaf ⟨((-2767, -6770, 1094), (-1490,
    1745, 7030), (-6694, 2410,
    -2017)), 3, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0350 : BasePool := (.leaf ⟨((-2547, 6396, -2700), (-1380,
    -3285, -6480), (-6804, -1728,
    2325)), 0, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0351 : BasePool := (.node gPool3p73_pool73Part0349
    gPool3p73_pool73Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0352 : BasePool := (.leaf ⟨((-5759, -3590, 2938), (3862,
    -6305, -134), (2570,
    1430, 6785)), 1, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0353 : BasePool := (.leaf ⟨((-4079, -5678, 2410), (1870,
    1615, 6970), (-5878, 4454,
    545)), 1, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0354 : BasePool := (.node gPool3p73_pool73Part0352
    gPool3p73_pool73Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0355 : BasePool := (.node gPool3p73_pool73Part0351
    gPool3p73_pool73Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0356 : BasePool := (.leaf ⟨((769, 7258, -1190), (6650,
    -175,
    3230), (3142,
    -1406, -6545)), 1, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0357 : BasePool := (.leaf ⟨((-929, -5378, 4990), (-7310,
    1105, -170), (-622, -4954,
    -5455)), 1, 4, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0358 : BasePool := (.node gPool3p73_pool73Part0356
    gPool3p73_pool73Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0359 : BasePool := (.leaf ⟨((-1105, 170, 7310), (-950,
    7327,
    -314), (-7250, -986,
    -1073)), 1, 5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0360 : BasePool := (.leaf ⟨((-4655, -5270, 2290), (-3430,
    4913, 4334), (-4610, 1666,
    -5537)), 1, 5, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0361 : BasePool := (.node gPool3p73_pool73Part0359
    gPool3p73_pool73Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0362 : BasePool := (.node gPool3p73_pool73Part0358
    gPool3p73_pool73Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0363 : BasePool := (.node gPool3p73_pool73Part0355
    gPool3p73_pool73Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0364 : BasePool := (.leaf ⟨((5665, 4066, -2462), (1870,
    1615,
    6970), (4370, -5962, 209)), 1, 5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0365 : BasePool := (.leaf ⟨((6305, -2014, -3298), (3170,
    6305, 2210),
    (2210, -3298, 6239)), 1, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0366 : BasePool := (.node gPool3p73_pool73Part0364
    gPool3p73_pool73Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0367 : BasePool := (.leaf ⟨((-4145, 274, 6118), (4270,
    5425,
    2650),
    (-4390, 5018, -3199)), 1, 6, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0368 : BasePool := (.leaf ⟨((2465, 986, 6902), (-6070,
    3905,
    1610), (-3430,
    -6202, 2111)), 1, 6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0369 : BasePool := (.node gPool3p73_pool73Part0367
    gPool3p73_pool73Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0370 : BasePool := (.node gPool3p73_pool73Part0366
    gPool3p73_pool73Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0371 : BasePool := (.leaf ⟨((2015, 3170, 6370), (4718,
    -5551, 1270),
    (5326, 3718, -3535)), 2, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0372 : BasePool := (.leaf ⟨((3521, 2030, 6178), (5678,
    2465,
    -4046), (-3170,
    6670, -385)), 2, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0373 : BasePool := (.node gPool3p73_pool73Part0371
    gPool3p73_pool73Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0374 : BasePool := (.leaf ⟨((2543, 3026, 6250), (4226,
    4607,
    -3950), (-5510,
    4930, -145)), 2, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0375 : BasePool := (.leaf ⟨((-1105, -6550, 3250), (-170,
    -3263, -6634), (7310, -1066,
    337)), 2, 5, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0376 : BasePool := (.node gPool3p73_pool73Part0374
    gPool3p73_pool73Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0377 : BasePool := (.node gPool3p73_pool73Part0373
    gPool3p73_pool73Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0378 : BasePool := (.node gPool3p73_pool73Part0370
    gPool3p73_pool73Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0379 : BasePool := (.node gPool3p73_pool73Part0363
    gPool3p73_pool73Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0380 : BasePool := (.node gPool3p73_pool73Part0348
    gPool3p73_pool73Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0381 : BasePool := (.node gPool3p73_pool73Part0317
    gPool3p73_pool73Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0382 : BasePool := (.leaf ⟨((-1855, 350,
    7150), (-6910, -2017, -1694), (1870, -7106, 833)), 2, 6, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0383 : BasePool := (.leaf ⟨((-3535, -5326,
    3718), (-6370, 2015, -3170), (1270, -4718, -5551)), 2, 6, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0384 : BasePool := (.node gPool3p73_pool73Part0382
    gPool3p73_pool73Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0385 : BasePool := (.leaf ⟨((-6385,
    -3178, 1954), (3130, -6671, -622), (2030, 290, 7105)), 2, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0386 : BasePool := (.leaf ⟨((2737, 1190,
    6766), (5830, -4255, -1610), (3634, 5930, -2513)), 3, 2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0387 : BasePool := (.node gPool3p73_pool73Part0385
    gPool3p73_pool73Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0388 : BasePool := (.node gPool3p73_pool73Part0384
    gPool3p73_pool73Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0389 : BasePool := (.leaf ⟨((2273, 6886, -1450), (-314,
    -1423, -7250), (-7030, 2290, -145)), 3, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0390 : BasePool := (.leaf ⟨((-3505, -5930, 2690), (5510,
    -1073, 4814), (-3470, 4286, 4927)), 3, 6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0391 : BasePool := (.node gPool3p73_pool73Part0389
    gPool3p73_pool73Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0392 : BasePool := (.leaf ⟨((-4415, 4642, 3694), (1870,
    -3281, 6358), (5630, 4730, 785)), 1, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0393 : BasePool := (.leaf ⟨((4255, -2210, -5630), (4030,
    -4097, 4654), (-4510, -5746, -1153)), 1, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0394 : BasePool := (.node gPool3p73_pool73Part0392
    gPool3p73_pool73Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0395 : BasePool := (.node gPool3p73_pool73Part0391
    gPool3p73_pool73Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0396 : BasePool := (.node gPool3p73_pool73Part0388
    gPool3p73_pool73Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0397 : BasePool := (.leaf ⟨((4625, 3422, 4646), (2350,
    4321,
    -5522), (-5270, 4930, 1615)), 1, 5, 8,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0398 : BasePool := (.leaf ⟨((-4577, -2114, 5410), (-5614,
    3377, -3430), (-1490, -6230, -3695)), 1, 4, 10,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0399 : BasePool := (.node gPool3p73_pool73Part0397
    gPool3p73_pool73Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0400 : BasePool := (.leaf ⟨((143, 2926, -6790), (5474,
    -4607, -1870), (-4970, -4990, -2255)), 3, 4,
    10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0401 : BasePool := (.leaf ⟨((-1855, 7126, -682), (5930,
    1135, -4270), (-4010, -1618, -5999)), 3, 5, 15,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0402 : BasePool := (.node gPool3p73_pool73Part0400
    gPool3p73_pool73Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0403 : BasePool := (.node gPool3p73_pool73Part0399
    gPool3p73_pool73Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0404 : BasePool := (.leaf ⟨((-4321, -4930, 3422), (-5522,
    1615, -4646), (2350, -5270,
    -4625)), 1, 2, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0405 : BasePool := (.leaf ⟨((-6529, 590, 3422), (-3422,
    145,
    -6554), (-590, -7370, 145)),
    1, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0406 : BasePool := (.node gPool3p73_pool73Part0404
    gPool3p73_pool73Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0407 : BasePool := (.leaf ⟨((2255, 3374, 6182), (-1870,
    6545, -2890), (-6790, -682, 2849)),
    1, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0408 : BasePool := (.leaf ⟨((-545, -7022, 2254), (7090,
    -1121, -1778), (2030, 2030, 6815)), 1, 5,
    12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0409 : BasePool := (.node gPool3p73_pool73Part0407
    gPool3p73_pool73Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0410 : BasePool := (.node gPool3p73_pool73Part0406
    gPool3p73_pool73Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0411 : BasePool := (.node gPool3p73_pool73Part0403
    gPool3p73_pool73Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0412 : BasePool := (.node gPool3p73_pool73Part0396
    gPool3p73_pool73Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0413 : BasePool := (.leaf ⟨((4415, 4874, -3382), (5930,
    -3505, 2690),
    (170, -4318, -6001)), 1, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0414 : BasePool := (.leaf ⟨((-161, 3130, 6698), (6902,
    2465,
    -986), (-2650,
    6230, -2975)), 2, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0415 : BasePool := (.node gPool3p73_pool73Part0413
    gPool3p73_pool73Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0416 : BasePool := (.leaf ⟨((1855, 3730, 6110), (-6766,
    2975, 238), (-2338,
    -5650, 4159)), 2, 3, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0417 : BasePool := (.leaf ⟨((1105, -170, 7310), (4954,
    5455,
    -622), (-5378, 4990,
    929)), 2, 3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0418 : BasePool := (.node gPool3p73_pool73Part0416
    gPool3p73_pool73Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0419 : BasePool := (.node gPool3p73_pool73Part0415
    gPool3p73_pool73Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0420 : BasePool := (.leaf ⟨((785, 4730, -5630), (1766,
    5375,
    4762), (7138,
    -1850, -559)), 2, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0421 : BasePool := (.leaf ⟨((-785, -6770, 2870), (-7342,
    881, 70), (-406, -2842,
    -6815)), 2, 4, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0422 : BasePool := (.node gPool3p73_pool73Part0420
    gPool3p73_pool73Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0423 : BasePool := (.leaf ⟨((385, -7238, 1466), (470,
    -1441,
    -7238), (7370, 470,
    385)), 2, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0424 : BasePool := (.leaf ⟨((1615, -782, -7174), (-4930,
    5249, -1682), (5270, 5150, 625)),
    2, 6, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0425 : BasePool := (.node gPool3p73_pool73Part0423
    gPool3p73_pool73Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0426 : BasePool := (.node gPool3p73_pool73Part0422
    gPool3p73_pool73Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0427 : BasePool := (.node gPool3p73_pool73Part0419
    gPool3p73_pool73Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0428 : BasePool := (.leaf ⟨((-2641, 790, -6862), (-4838,
    -5455, 1234),
    (-4930, 4930, 2465)), 3, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0429 : BasePool := (.leaf ⟨((2015, -3170, -6370), (-4718,
    -5551, 1270),
    (-5326, 3718, -3535)), 3, 4, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0430 : BasePool := (.node gPool3p73_pool73Part0428
    gPool3p73_pool73Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0431 : BasePool := (.leaf ⟨((-3361, 1930, 6298), (-698,
    -7135,
    1814), (6550, 230, 3425)), 4, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0432 : BasePool := (.leaf ⟨((-3023, 4814, 4730), (4114,
    5423, -2890),
    (-5350, 1450, -4895)), 4, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0433 : BasePool := (.node gPool3p73_pool73Part0431
    gPool3p73_pool73Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0434 : BasePool := (.node gPool3p73_pool73Part0430
    gPool3p73_pool73Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0435 : BasePool := (.leaf ⟨((385, 470, 7370), (-7238,
    -1441,
    470), (1466, -7238, 385)), 4, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0436 : BasePool := (.leaf ⟨((4063, 4466, -4270), (-1666,
    5713, 4390),
    (5950, -1450, 4145)), 4, 4, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0437 : BasePool := (.node gPool3p73_pool73Part0435
    gPool3p73_pool73Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0438 : BasePool := (.leaf ⟨((-1105, 5950, -4250), (5230,
    3647, 3746),
    (5110, -2446, -4753)), 4, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0439 : BasePool := (.leaf ⟨((-2095, -5570, 4390), (6670,
    -3103, -754),
    (2410, 3746, 5903)), 4, 5, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0440 : BasePool := (.node gPool3p73_pool73Part0438
    gPool3p73_pool73Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0441 : BasePool := (.node gPool3p73_pool73Part0437
    gPool3p73_pool73Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0442 : BasePool := (.node gPool3p73_pool73Part0434
    gPool3p73_pool73Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0443 : BasePool := (.node gPool3p73_pool73Part0427
    gPool3p73_pool73Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0444 : BasePool := (.node gPool3p73_pool73Part0412
    gPool3p73_pool73Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0445 : BasePool := (.leaf ⟨((1135,
    6974, -2182), (-5570, 2255, 4310), (4730, 982, 5599)), 4, 6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0446 : BasePool := (.leaf ⟨((3295, 4790,
    -4570), (3670, 2927, 5714), (5510, -4814, -1073)), 4, 6, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0447 : BasePool := (.node gPool3p73_pool73Part0445
    gPool3p73_pool73Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0448 : BasePool := (.leaf ⟨((-1105,
    -5950, 4250), (-5230, 3647, 3746), (-5110, -2446, -4753)), 1, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0449 : BasePool := (.leaf ⟨((625, -7174,
    -1682), (-5270, -1615, 4930), (-5150, 782, -5249)), 3, 5, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0450 : BasePool := (.node gPool3p73_pool73Part0448
    gPool3p73_pool73Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0451 : BasePool := (.node gPool3p73_pool73Part0447
    gPool3p73_pool73Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0452 : BasePool := (.leaf ⟨((5105, -4250, -3250), (-5350,
    -4097, -3046), (-50, 4454, -5903)), 3, 5, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0453 : BasePool := (.leaf ⟨((145, -230, 7390), (-6554,
    -3425, 22), (3422, -6550, -271)), 1, 3, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0454 : BasePool := (.node gPool3p73_pool73Part0452
    gPool3p73_pool73Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0455 : BasePool := (.leaf ⟨((-5105, -4310, -3170),
    (-1450,
    -3103, 6554), (-5150, 5146, 1297)), 1, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0456 : BasePool := (.leaf ⟨((5375, -1766, -4762), (-4730,
    785, -5630), (1850, 7138, -559)), 3, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0457 : BasePool := (.node gPool3p73_pool73Part0455
    gPool3p73_pool73Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0458 : BasePool := (.node gPool3p73_pool73Part0454
    gPool3p73_pool73Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0459 : BasePool := (.node gPool3p73_pool73Part0451
    gPool3p73_pool73Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0460 : BasePool := (.leaf ⟨((-1105, -1118, -7226), (7310,
    1,
    -1118), (170, -7310, 1105)), 4, 6, 18,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0461 : BasePool := (.leaf ⟨((-4801, 5518, 1090), (5570,
    4465, 1930), (782, 2074, -7055)), 4, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0462 : BasePool := (.node gPool3p73_pool73Part0460
    gPool3p73_pool73Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0463 : BasePool := (.leaf ⟨((6145, -314, 4102), (-2470,
    5615, 4130), (-3290, -4802, 4561)), 1, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0464 : BasePool := (.leaf ⟨((785, -3694, -6358), (5630,
    4415, -1870), (4730, -4642, 3281)), 1, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0465 : BasePool := (.node gPool3p73_pool73Part0463
    gPool3p73_pool73Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0466 : BasePool := (.node gPool3p73_pool73Part0462
    gPool3p73_pool73Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0467 : BasePool := (.leaf ⟨((-3915, -1080, -6180), (2088,
    6645, -2484), (5916, -3060, -3213)), 0,
    3, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0468 : BasePool := (.leaf ⟨((3695, -502, 6386), (-4090,
    5489, 2798), (-4930, -4930, 2465)), 1, 6, 16,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0469 : BasePool := (.node gPool3p73_pool73Part0467
    gPool3p73_pool73Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0470 : BasePool := (.leaf ⟨((-2465, 4318, -5474), (-2030,
    -5999, -3818), (-6670, 230, 3185)), 1, 6,
    16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0471 : BasePool := (.leaf ⟨((-4207, -5474, 2650), (5774,
    -4607, -350), (1910, 1870, 6895)), 4, 4, 2,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0472 : BasePool := (.node gPool3p73_pool73Part0470
    gPool3p73_pool73Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0473 : BasePool := (.node gPool3p73_pool73Part0469
    gPool3p73_pool73Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0474 : BasePool := (.node gPool3p73_pool73Part0466
    gPool3p73_pool73Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0475 : BasePool := (.node gPool3p73_pool73Part0459
    gPool3p73_pool73Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0476 : BasePool := (.leaf ⟨((-6895, 2642, -406), (1310,
    4319, 5858), (2330,
    5390, -4495)), 1, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0477 : BasePool := (.leaf ⟨((1539, -2352, 6840), (7152,
    1539, -1080), (-1080, 6840,
    2595)), 0, 4, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0478 : BasePool := (.node gPool3p73_pool73Part0476
    gPool3p73_pool73Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0479 : BasePool := (.leaf ⟨((3185, -6670, -230), (-5474,
    -2465, -4318), (3818,
    2030, -5999)), 2, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0480 : BasePool := (.leaf ⟨((6545, -2422, 2446), (-2890,
    -6721, 1078), (1870, -1910,
    -6895)), 2, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0481 : BasePool := (.node gPool3p73_pool73Part0479
    gPool3p73_pool73Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0482 : BasePool := (.node gPool3p73_pool73Part0478
    gPool3p73_pool73Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0483 : BasePool := (.leaf ⟨((5329, 1178, 4990), (230,
    7135,
    -1930),
    (-5122, 1546, 5105)), 3, 4, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0484 : BasePool := (.leaf ⟨((1729, -22, 7190), (-5590,
    -4655, 1330), (4522,
    -5746, -1105)), 4, 4, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0485 : BasePool := (.node gPool3p73_pool73Part0483
    gPool3p73_pool73Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0486 : BasePool := (.leaf ⟨((145, 7390, -230), (3190,
    145,
    6670), (6670,
    -230, -3185)), 1, 0, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0487 : BasePool := (.leaf ⟨((-175, 6574, 3382), (3230,
    -2975, 5950), (6650, 1618,
    -2801)), 4, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0488 : BasePool := (.node gPool3p73_pool73Part0486
    gPool3p73_pool73Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0489 : BasePool := (.node gPool3p73_pool73Part0485
    gPool3p73_pool73Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0490 : BasePool := (.node gPool3p73_pool73Part0482
    gPool3p73_pool73Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0491 : BasePool := (.leaf ⟨((-2273, -2414, 6610), (6914,
    527,
    2570), (-1310, 6970, 2095)), 1, 1, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0492 : BasePool := (.leaf ⟨((-3103, -754, -6670), (5746,
    -4097,
    -2210), (-3470, -6110, 2305)), 1, 1, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0493 : BasePool := (.node gPool3p73_pool73Part0491
    gPool3p73_pool73Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0494 : BasePool := (.leaf ⟨((-3073, 2486, -6250), (5786,
    -2527, -3850), (-3430, -6490, -895)), 1, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0495 : BasePool := (.leaf ⟨((4193, 890, 6026), (1190,
    7055,
    -1870), (-5974, 2030, 3857)), 1, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0496 : BasePool := (.node gPool3p73_pool73Part0494
    gPool3p73_pool73Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0497 : BasePool := (.node gPool3p73_pool73Part0493
    gPool3p73_pool73Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0498 : BasePool := (.leaf ⟨((-145, -1450, 7250),
    (7030, -2273, -314), (2290, 6886, 1423)), 1, 5, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0499 : BasePool := (.leaf ⟨((-3905, 3106, 5458), (-4930,
    2465, -4930), (-3890, -6242, 769)), 1, 5, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0500 : BasePool := (.node gPool3p73_pool73Part0498
    gPool3p73_pool73Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0501 : BasePool := (.leaf ⟨((6719, 1142, -2870),
    (1210, -7295, -70), (-2842, -406, -6815)), 2, 1, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0502 : BasePool := (.leaf ⟨((5375, 2750, 4270), (-4318,
    -799, 5950), (2674, -6818, 1025)), 2, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0503 : BasePool := (.node gPool3p73_pool73Part0501
    gPool3p73_pool73Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0504 : BasePool := (.node gPool3p73_pool73Part0500
    gPool3p73_pool73Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0505 : BasePool := (.node gPool3p73_pool73Part0497
    gPool3p73_pool73Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0506 : BasePool := (.node gPool3p73_pool73Part0490
    gPool3p73_pool73Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0507 : BasePool := (.node gPool3p73_pool73Part0475
    gPool3p73_pool73Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0508 : BasePool := (.node gPool3p73_pool73Part0444
    gPool3p73_pool73Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0509 : BasePool := (.node gPool3p73_pool73Part0381
    gPool3p73_pool73Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p73_pool73Part0510 : BasePool := (.node gPool3p73_pool73Part0254
    gPool3p73_pool73Part0509)

/-- Generated certificate root. -/
noncomputable def pool73 : BasePool := gPool3p73_pool73Part0510

theorem pool73_ok : poolValid 17 29 dirs17 dirs29 pool73 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
