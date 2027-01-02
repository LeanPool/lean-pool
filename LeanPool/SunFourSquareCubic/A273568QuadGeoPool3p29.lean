/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p29 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool29` for the quad geo pool3p29 case. -/
noncomputable abbrev gPool3p29_pool29Part0000 : BasePool := (.leaf ⟨((-2805, -3060, -6120), (5364,
    3123, -4020), (4248, -5964, 1035)), 0, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0001 : BasePool := (.leaf ⟨((4655, 5270, 2290), (5386,
    -2975,
    -4102), (-2002, 4250, -5711)), 2, 2, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0002 : BasePool := (.node gPool3p29_pool29Part0000
    gPool3p29_pool29Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0003 : BasePool := (.leaf ⟨((-6305, 3862, 134), (-3590,
    -5759, -2938), (-1430, -2570, 6785)), 2, 6, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0004 : BasePool := (.leaf ⟨((-673, -2330, 6986), (-5510,
    -4495, -2030), (4886, -5390, -1327)), 3, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0005 : BasePool := (.node gPool3p29_pool29Part0003
    gPool3p29_pool29Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0006 : BasePool := (.node gPool3p29_pool29Part0002
    gPool3p29_pool29Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0007 : BasePool := (.leaf ⟨((-4625, -2350,
    5270), (-3422, -4321, -4930), (4646, -5522, 1615)), 4, 1, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0008 : BasePool := (.leaf ⟨((-5887, -2870,
    -3434), (1450, 4145, -5950), (4234, -5410, -2737)), 4, 3, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0009 : BasePool := (.node gPool3p29_pool29Part0007
    gPool3p29_pool29Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0010 : BasePool := (.leaf ⟨((-5185,
    -170, -5270), (1094, -7265, -842), (-5158, -1370, 5119)), 4, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0011 : BasePool := (.leaf ⟨((-671, 2378,
    -6970), (6970, 2465, 170), (2378, -6554, -2465)), 4, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0012 : BasePool := (.node gPool3p29_pool29Part0010
    gPool3p29_pool29Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0013 : BasePool := (.node gPool3p29_pool29Part0009
    gPool3p29_pool29Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0014 : BasePool := (.node gPool3p29_pool29Part0006
    gPool3p29_pool29Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0015 : BasePool := (.leaf ⟨((5375, -2750, 4270), (4318,
    -799, -5950), (2674, 6818, 1025)), 4, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0016 : BasePool := (.leaf ⟨((1827,
    -6264, 3480), (3480, 3915, 5220), (-6264, 348, 3915)), 0, 1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0017 : BasePool := (.node gPool3p29_pool29Part0015
    gPool3p29_pool29Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0018 : BasePool := (.leaf ⟨((-5185,
    170, -5270), (-4930, 2465, 4930), (1870, 6970, -1615)), 2, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0019 : BasePool := (.leaf ⟨((-2431, 6970,
    -442), (4250, 1105, -5950), (-5542, -2210, -4369)), 3, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0020 : BasePool := (.node gPool3p29_pool29Part0018
    gPool3p29_pool29Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0021 : BasePool := (.node gPool3p29_pool29Part0017
    gPool3p29_pool29Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0022 : BasePool := (.leaf ⟨((7265, 1370, -170), (-370,
    1055,
    -7310), (-1330, 7190, 1105)), 2, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0023 : BasePool := (.leaf ⟨((4495,
    -4930, -3190), (2330, 5185, -4730), (5390, 1870, 4705)), 4, 0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0024 : BasePool := (.node gPool3p29_pool29Part0022
    gPool3p29_pool29Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0025 : BasePool := (.leaf ⟨((-2255, 1010, -6970), (-6790,
    -2255, 1870), (-1870, 6970, 1615)), 4, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0026 : BasePool := (.leaf ⟨((-6305, -1210, -3670),
    (-1010,
    7295, -670), (3730, -70, -6385)), 4, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0027 : BasePool := (.node gPool3p29_pool29Part0025
    gPool3p29_pool29Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0028 : BasePool := (.node gPool3p29_pool29Part0024
    gPool3p29_pool29Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0029 : BasePool := (.node gPool3p29_pool29Part0021
    gPool3p29_pool29Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0030 : BasePool := (.node gPool3p29_pool29Part0014
    gPool3p29_pool29Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0031 : BasePool := (.leaf ⟨((5397, 4896, 1260), (5040,
    -5355, -780), (396, 1428, -7245)), 0,
    1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0032 : BasePool := (.leaf ⟨((-6645, 180, 3240), (972,
    7155,
    1596), (-3096, 1860, -6453)), 0, 2, 8,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0033 : BasePool := (.node gPool3p29_pool29Part0031
    gPool3p29_pool29Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0034 : BasePool := (.leaf ⟨((765, 7272, 1104), (6120,
    -1245,
    3960), (4080, 504, -6147)), 0, 6, 17,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0035 : BasePool := (.leaf ⟨((2255, -4970, -4990), (5570,
    4465, -1930), (4310, -3170, 5105)), 3, 0, 11,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0036 : BasePool := (.node gPool3p29_pool29Part0034
    gPool3p29_pool29Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0037 : BasePool := (.node gPool3p29_pool29Part0033
    gPool3p29_pool29Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0038 : BasePool := (.leaf ⟨((5345, -2030, -4690), (70,
    6815,
    -2870), (5110, 2030, 4945)), 3,
    0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0039 : BasePool := (.leaf ⟨((1615, -6970, 1870), (-1870,
    -2255, -6790), (6970, 1010, -2255)), 3, 0,
    17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0040 : BasePool := (.node gPool3p29_pool29Part0038
    gPool3p29_pool29Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0041 : BasePool := (.leaf ⟨((5619, -3708, 3060), (-1692,
    -5931, -4080), (4500, 2400, -5355)), 0,
    1, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0042 : BasePool := (.leaf ⟨((1899, 6732, 2400), (5868,
    -51,
    -4500), (-4080, 3060, -5355)), 0, 1, 2,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0043 : BasePool := (.node gPool3p29_pool29Part0041
    gPool3p29_pool29Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0044 : BasePool := (.node gPool3p29_pool29Part0040
    gPool3p29_pool29Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0045 : BasePool := (.node gPool3p29_pool29Part0037
    gPool3p29_pool29Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0046 : BasePool := (.leaf ⟨((4941, 2988, 4620), (-4212,
    -1941, 5760), (3540, -6480,
    405)), 0, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0047 : BasePool := (.leaf ⟨((-6165, 180, 4080), (-2988,
    -5235, -4284), (2784, -5220, 4437)),
    0, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0048 : BasePool := (.node gPool3p29_pool29Part0046
    gPool3p29_pool29Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0049 : BasePool := (.leaf ⟨((-1293, -4500, -5724),
    (-5076,
    4725, -2568), (5220, 3480,
    -3915)), 0, 2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0050 : BasePool := (.leaf ⟨((-4149, -1860, -5832), (5700,
    1395, -4500), (2232, -7020,
    651)), 0, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0051 : BasePool := (.node gPool3p29_pool29Part0049
    gPool3p29_pool29Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0052 : BasePool := (.node gPool3p29_pool29Part0048
    gPool3p29_pool29Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0053 : BasePool := (.leaf ⟨((4275, -4020, 4500), (-3372,
    -6165, -2304),
    (5004, -720, -5397)), 0, 3, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0054 : BasePool := (.leaf ⟨((-3843, 4824, -4080), (-3240,
    2595, 6120),
    (5424, 4968, 765)), 0, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0055 : BasePool := (.node gPool3p29_pool29Part0053
    gPool3p29_pool29Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0056 : BasePool := (.leaf ⟨((6645, 1800, 2700), (-3240,
    3339, 5748),
    (180, -6348, 3789)), 0, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0057 : BasePool := (.leaf ⟨((-405, 6480, -3540), (5760,
    -1941, -4212), (-4620,
    -2988, -4941)), 0, 6, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0058 : BasePool := (.node gPool3p29_pool29Part0056
    gPool3p29_pool29Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0059 : BasePool := (.node gPool3p29_pool29Part0055
    gPool3p29_pool29Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0060 : BasePool := (.node gPool3p29_pool29Part0052
    gPool3p29_pool29Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0061 : BasePool := (.node gPool3p29_pool29Part0045
    gPool3p29_pool29Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0062 : BasePool := (.node gPool3p29_pool29Part0030
    gPool3p29_pool29Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0063 : BasePool := (.leaf ⟨((799, 7282,
    1010), (7310, -895, 670), (782, 926, -7295)), 2, 1, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0064 : BasePool := (.leaf ⟨((3263, 170, 6634),
    (6550, 1105, -3250), (-1066, 7310, 337)), 2, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0065 : BasePool := (.node gPool3p29_pool29Part0063
    gPool3p29_pool29Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0066 : BasePool := (.leaf ⟨((-1297, 3890, 6154),
    (7090, 2095, 170), (-1654, 5930, -4097)), 2, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0067 : BasePool := (.leaf ⟨((-559, 3410, 6538), (238,
    -6545, 3434), (7370, 470, 385)), 2, 2, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0068 : BasePool := (.node gPool3p29_pool29Part0066
    gPool3p29_pool29Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0069 : BasePool := (.node gPool3p29_pool29Part0065
    gPool3p29_pool29Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0070 : BasePool := (.leaf ⟨((-5567, -2270, -4306),
    (-3170, 6655, 590), (3694, 2290, -5983)), 2, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0071 : BasePool := (.leaf ⟨((2975, -2650, -6230),
    (-6698, -161, -3130), (986, 6902, -2465)), 2, 4, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0072 : BasePool := (.node gPool3p29_pool29Part0070
    gPool3p29_pool29Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0073 : BasePool := (.leaf ⟨((-5663, 3290,
    -3434), (4250, 1105, -5950), (-2134, -6530, -2737)), 3, 2, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0074 : BasePool := (.leaf ⟨((-6239, 2210,
    3298), (2, 6145, -4114), (-3970, -3470, -5185)), 3, 2, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0075 : BasePool := (.node gPool3p29_pool29Part0073
    gPool3p29_pool29Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0076 : BasePool := (.node gPool3p29_pool29Part0072
    gPool3p29_pool29Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0077 : BasePool := (.node gPool3p29_pool29Part0069
    gPool3p29_pool29Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0078 : BasePool := (.leaf ⟨((-5839, 4510, -502), (3698,
    4255, -4786), (-2630, -4030, -5615)), 3, 2, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0079 : BasePool := (.leaf ⟨((6545, -2570, -2290), (-3434,
    -5215, -3962), (-238, 4570, -5809)), 3, 2, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0080 : BasePool := (.node gPool3p29_pool29Part0078
    gPool3p29_pool29Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0081 : BasePool := (.leaf ⟨((5729, -1190, -4522), (-3178,
    4255, -5146), (3430, 5930, 2785)), 3, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0082 : BasePool := (.leaf ⟨((4465, -1930, -5570), (-2074,
    -7055, 782), (-5518, 1090, -4801)), 3, 3, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0083 : BasePool := (.node gPool3p29_pool29Part0081
    gPool3p29_pool29Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0084 : BasePool := (.node gPool3p29_pool29Part0080
    gPool3p29_pool29Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0085 : BasePool := (.leaf ⟨((-4495, 5770, -1090), (5626,
    4625, 1282), (1682, -50, -7201)), 3, 3, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0086 : BasePool := (.leaf ⟨((-6815, 2870, 70), (-406,
    -785,
    -7342), (-2842, -6770, 881)), 3, 3, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0087 : BasePool := (.node gPool3p29_pool29Part0085
    gPool3p29_pool29Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0088 : BasePool := (.leaf ⟨((-6463, -2666, -2410),
    (-3466,
    3313, 5630), (-950, 6050, -4145)), 3, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0089 : BasePool := (.leaf ⟨((1057, -7126, -1670), (-7174,
    -1343, 1190), (-1450, 1450, -7105)), 3, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0090 : BasePool := (.node gPool3p29_pool29Part0088
    gPool3p29_pool29Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0091 : BasePool := (.node gPool3p29_pool29Part0087
    gPool3p29_pool29Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0092 : BasePool := (.node gPool3p29_pool29Part0084
    gPool3p29_pool29Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0093 : BasePool := (.node gPool3p29_pool29Part0077
    gPool3p29_pool29Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0094 : BasePool := (.leaf ⟨((1615, -6970, 1870), (-5962,
    -209, 4370), (-4066, -2462,
    -5665)), 3, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0095 : BasePool := (.leaf ⟨((545, 6238, -3934), (6110,
    -2591, -3262), (-4130, -3010,
    -5345)), 3, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0096 : BasePool := (.node gPool3p29_pool29Part0094
    gPool3p29_pool29Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0097 : BasePool := (.leaf ⟨((-895, 6250, -3850), (3430,
    -3073, -5786), (-6490,
    -2486, -2527)), 3, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0098 : BasePool := (.leaf ⟨((145, 7250, 1450), (-7390,
    97,
    254), (230, -1454,
    7247)), 3, 6, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0099 : BasePool := (.node gPool3p29_pool29Part0097
    gPool3p29_pool29Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0100 : BasePool := (.node gPool3p29_pool29Part0096
    gPool3p29_pool29Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0101 : BasePool := (.leaf ⟨((-1025, 6986, -2198), (6230,
    -335, -3970),
    (-3850, -2402, -5839)), 3, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0102 : BasePool := (.leaf ⟨((2465, -4118, -5626), (-170,
    -6001, 4318),
    (-6970, -1310, -2095)), 3, 6, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0103 : BasePool := (.node gPool3p29_pool29Part0101
    gPool3p29_pool29Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0104 : BasePool := (.leaf ⟨((-5105, -4990, -1930), (5122,
    -5329,
    230), (-1546, -1178, 7135)), 4, 1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0105 : BasePool := (.leaf ⟨((-5951, -418, 4370), (4370,
    -1265, 5830),
    (418, 7274, 1265)), 4, 1, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0106 : BasePool := (.node gPool3p29_pool29Part0104
    gPool3p29_pool29Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0107 : BasePool := (.node gPool3p29_pool29Part0103
    gPool3p29_pool29Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0108 : BasePool := (.node gPool3p29_pool29Part0100
    gPool3p29_pool29Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0109 : BasePool := (.leaf ⟨((6545, 1870, 2890),
    (-3374, 2255, 6182), (682, -6790, 2849)), 4, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0110 : BasePool := (.leaf ⟨((-1919, 3470, 6242), (-7058,
    65, -2206), (-1090, -6530, 3295)), 4, 3, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0111 : BasePool := (.node gPool3p29_pool29Part0109
    gPool3p29_pool29Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0112 : BasePool := (.leaf ⟨((5633, 106, -4790), (4394,
    2833, 5230), (1910, -6830, 2095)), 4, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0113 : BasePool := (.leaf ⟨((1777, -4786, -5350), (-6914,
    -2623,
    50), (-1930, 4990, -5105)), 4, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0114 : BasePool := (.node gPool3p29_pool29Part0112
    gPool3p29_pool29Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0115 : BasePool := (.node gPool3p29_pool29Part0111
    gPool3p29_pool29Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0116 : BasePool := (.leaf ⟨((-2815, 4006, 5542),
    (5770, -1825, 4250), (3670, 5942, -2431)), 4, 6, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0117 : BasePool := (.leaf ⟨((-2095, -6362, -3134),
    (-1910, -2641, 6638), (-6830, 2690, -895)), 4, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0118 : BasePool := (.node gPool3p29_pool29Part0116
    gPool3p29_pool29Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0119 : BasePool := (.leaf ⟨((1105, -6970,
    -2210), (4522, -1105, 5746), (-5746, -2210, 4097)), 3, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0120 : BasePool := (.leaf ⟨((-1745, 6770,
    -2410), (4730, -785, -5630), (-5410, -2870, -4145)), 4, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0121 : BasePool := (.node gPool3p29_pool29Part0119
    gPool3p29_pool29Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0122 : BasePool := (.node gPool3p29_pool29Part0118
    gPool3p29_pool29Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0123 : BasePool := (.node gPool3p29_pool29Part0115
    gPool3p29_pool29Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0124 : BasePool := (.node gPool3p29_pool29Part0108
    gPool3p29_pool29Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0125 : BasePool := (.node gPool3p29_pool29Part0093
    gPool3p29_pool29Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0126 : BasePool := (.node gPool3p29_pool29Part0062
    gPool3p29_pool29Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0127 : BasePool := (.leaf ⟨((145, -6250, 3950), (-7250,
    -895, -1150), (1450, -3850, -6145)),
    4, 0, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0128 : BasePool := (.leaf ⟨((7055, 1462, -1666), (-170,
    -5185, -5270), (-2210, 5066, -4913)), 3, 6,
    0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0129 : BasePool := (.node gPool3p29_pool29Part0127
    gPool3p29_pool29Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0130 : BasePool := (.leaf ⟨((-1855, -6910, 1870), (-5510,
    145, -4930), (4570, -2630, -5185)), 2,
    0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0131 : BasePool := (.leaf ⟨((1615, -2330, 6830), (1870,
    6895, 1910), (-6970, 1310, 2095)), 2, 0, 18,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0132 : BasePool := (.node gPool3p29_pool29Part0130
    gPool3p29_pool29Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0133 : BasePool := (.node gPool3p29_pool29Part0129
    gPool3p29_pool29Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0134 : BasePool := (.leaf ⟨((5355, -2160, 4620), (-4896,
    -4053, 3780), (1428, -5796, -4365)),
    0, 1, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0135 : BasePool := (.leaf ⟨((765, 720, 7320), (-2448,
    -6915,
    936), (6936, -2520, -477)), 0, 2, 17,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0136 : BasePool := (.node gPool3p29_pool29Part0134
    gPool3p29_pool29Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0137 : BasePool := (.leaf ⟨((-6645, -1080, 3060), (-2088,
    -3915, -5916), (2484, -6180, 3213)), 0, 3,
    4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0138 : BasePool := (.leaf ⟨((-1077, 7236, -1080), (3780,
    1485, 6180), (6264, 348, -3915)), 0, 4, 11,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0139 : BasePool := (.node gPool3p29_pool29Part0137
    gPool3p29_pool29Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0140 : BasePool := (.node gPool3p29_pool29Part0136
    gPool3p29_pool29Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0141 : BasePool := (.node gPool3p29_pool29Part0133
    gPool3p29_pool29Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0142 : BasePool := (.leaf ⟨((1841, -2870, -6562), (7162,
    785, 1666), (50, -6770,
    2975)), 3, 2, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0143 : BasePool := (.leaf ⟨((-4927, 3514, -4250), (4186,
    -1327, -5950), (-3590, -6370,
    -1105)), 4, 1, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0144 : BasePool := (.node gPool3p29_pool29Part0142
    gPool3p29_pool29Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0145 : BasePool := (.leaf ⟨((-2689, -1610, -6698),
    (-1798,
    7105, -986), (6650,
    1270, -2975)), 4, 3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0146 : BasePool := (.leaf ⟨((6767, -1406, -2630), (2606,
    -383, 6910), (-1450, -7250,
    145)), 4, 4, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0147 : BasePool := (.node gPool3p29_pool29Part0145
    gPool3p29_pool29Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0148 : BasePool := (.node gPool3p29_pool29Part0144
    gPool3p29_pool29Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0149 : BasePool := (.leaf ⟨((-3103, 6554, 1450), (-754,
    1247, -7250),
    (-6670, -3190, 145)), 2, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0150 : BasePool := (.leaf ⟨((-4255, 4510, 4030), (1610,
    -3905, 6070), (5830,
    4370, 1265)), 4, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0151 : BasePool := (.node gPool3p29_pool29Part0149
    gPool3p29_pool29Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0152 : BasePool := (.leaf ⟨((-1615, -4930, -5270), (5678,
    2465, -4046),
    (4454, -4930, 3247)), 2, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0153 : BasePool := (.leaf ⟨((-145, 3190, -6670), (7390,
    -145, -230), (-230,
    -6670, -3185)), 3, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0154 : BasePool := (.node gPool3p29_pool29Part0152
    gPool3p29_pool29Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0155 : BasePool := (.node gPool3p29_pool29Part0151
    gPool3p29_pool29Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0156 : BasePool := (.node gPool3p29_pool29Part0148
    gPool3p29_pool29Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0157 : BasePool := (.node gPool3p29_pool29Part0141
    gPool3p29_pool29Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0158 : BasePool := (.leaf ⟨((-4275, 4020, -4500),
    (-1980, 4275, 5700), (5700, 4500, -1395)), 0, 0, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0159 : BasePool := (.leaf ⟨((-1055, 6070, -4090),
    (4930, -2465, -4930), (-5410, -3430, -3695)), 2, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0160 : BasePool := (.node gPool3p29_pool29Part0158
    gPool3p29_pool29Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0161 : BasePool := (.leaf ⟨((3295, -4570,
    4790), (-370, 5215, 5230), (-6610, -2570, 2095)), 4, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0162 : BasePool := (.leaf ⟨((1073, 7250, -986),
    (-7310, 1105, 170), (314, 950, 7327)), 2, 2, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0163 : BasePool := (.node gPool3p29_pool29Part0161
    gPool3p29_pool29Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0164 : BasePool := (.node gPool3p29_pool29Part0160
    gPool3p29_pool29Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0165 : BasePool := (.leaf ⟨((4369, 4558,
    -3850), (-5950, 2975, -3230), (-442, 5006, 5425)), 2, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0166 : BasePool := (.leaf ⟨((-5455, -3890,
    -3130), (-3470, 6287, -1766), (3590, 166, -6463)), 3, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0167 : BasePool := (.node gPool3p29_pool29Part0165
    gPool3p29_pool29Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0168 : BasePool := (.leaf ⟨((-1105,
    -170, 7310), (-6550, -3263, -1066), (3250, -6634, 337)), 3, 6, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0169 : BasePool := (.leaf ⟨((4913, -5066,
    -2210), (-3866, -5263, 3470), (-3950, -1150, -6145)), 4, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0170 : BasePool := (.node gPool3p29_pool29Part0168
    gPool3p29_pool29Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0171 : BasePool := (.node gPool3p29_pool29Part0167
    gPool3p29_pool29Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0172 : BasePool := (.node gPool3p29_pool29Part0164
    gPool3p29_pool29Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0173 : BasePool := (.leaf ⟨((5263, -1150, 5066), (3470,
    6145, -2210), (-3866, 3950, 4913)), 4, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0174 : BasePool := (.leaf ⟨((-3103, 6670, 754), (3470,
    2305,
    -6110), (-5746, -2210, -4097)), 4, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0175 : BasePool := (.node gPool3p29_pool29Part0173
    gPool3p29_pool29Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0176 : BasePool := (.leaf ⟨((-5455, -4094, -2858),
    (-3470,
    65, 6530), (-3590, 6158, -1969)), 4, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0177 : BasePool := (.leaf ⟨((7055, -1190, 1870), (-890,
    4193, 6026), (-2030, -5974, 3857)), 4, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0178 : BasePool := (.node gPool3p29_pool29Part0176
    gPool3p29_pool29Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0179 : BasePool := (.node gPool3p29_pool29Part0175
    gPool3p29_pool29Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0180 : BasePool := (.leaf ⟨((3905, -6278, 154), (790,
    671,
    7322), (-6230, -3850, 1025)), 4, 6, 11,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0181 : BasePool := (.leaf ⟨((3555, 4080, -5040), (-5040,
    5355, 780), (4080, 3060, 5355)), 0, 0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0182 : BasePool := (.node gPool3p29_pool29Part0180
    gPool3p29_pool29Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0183 : BasePool := (.leaf ⟨((-4145, 2870, -5410), (5630,
    -785, -4730), (-2410, -6770, -1745)), 4, 0, 13,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0184 : BasePool := (.leaf ⟨((-145, 6670, -3190), (-1450,
    3103, 6554), (7250, 754, 1247)), 3, 5, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0185 : BasePool := (.node gPool3p29_pool29Part0183
    gPool3p29_pool29Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0186 : BasePool := (.node gPool3p29_pool29Part0182
    gPool3p29_pool29Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0187 : BasePool := (.node gPool3p29_pool29Part0179
    gPool3p29_pool29Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0188 : BasePool := (.node gPool3p29_pool29Part0172
    gPool3p29_pool29Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0189 : BasePool := (.node gPool3p29_pool29Part0157
    gPool3p29_pool29Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0190 : BasePool := (.leaf ⟨((-1105, 5746, -4522), (-2210,
    4097, 5746), (6970,
    2210, 1105)), 3, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0191 : BasePool := (.leaf ⟨((-1105, 6970, 2210), (-4250,
    -2431, 5542), (5950, -442,
    4369)), 3, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0192 : BasePool := (.node gPool3p29_pool29Part0190
    gPool3p29_pool29Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0193 : BasePool := (.leaf ⟨((3555, -4080, 5040), (5040,
    5355, 780), (-4080, 3060,
    5355)), 0, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0194 : BasePool := (.leaf ⟨((-1025, -6230, -3850), (5950,
    -2975, 3230), (-4270, -2650,
    5425)), 2, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0195 : BasePool := (.node gPool3p29_pool29Part0193
    gPool3p29_pool29Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0196 : BasePool := (.node gPool3p29_pool29Part0192
    gPool3p29_pool29Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0197 : BasePool := (.leaf ⟨((4255, 2210, -5630), (-1190,
    7055, 1870), (5930,
    -170, 4415)), 3, 0, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0198 : BasePool := (.leaf ⟨((-3905, -4930, -3890), (6230,
    -2465, -3130), (790, -4930,
    5455)), 3, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0199 : BasePool := (.node gPool3p29_pool29Part0197
    gPool3p29_pool29Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0200 : BasePool := (.leaf ⟨((-765, -4080, -6120), (7344,
    -765, -408), (-408, -6120,
    4131)), 0, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0201 : BasePool := (.leaf ⟨((1615, 6970, -1870), (1258,
    1615, 7106), (7106, -1870, -833)),
    2, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0202 : BasePool := (.node gPool3p29_pool29Part0200
    gPool3p29_pool29Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0203 : BasePool := (.node gPool3p29_pool29Part0199
    gPool3p29_pool29Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0204 : BasePool := (.node gPool3p29_pool29Part0196
    gPool3p29_pool29Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0205 : BasePool := (.leaf ⟨((-3775, -4250, 4730), (-3730,
    -2975, -5650),
    (5150, -5270, -625)), 3, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0206 : BasePool := (.leaf ⟨((2095, -6970, 1310), (6830,
    1615, -2330), (1910,
    1870, 6895)), 4, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0207 : BasePool := (.node gPool3p29_pool29Part0205
    gPool3p29_pool29Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0208 : BasePool := (.leaf ⟨((145, -4930, 5510), (7030,
    -1615, -1630), (2290,
    5270, 4655)), 4, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0209 : BasePool := (.leaf ⟨((-3775, -4250, -4730),
    (-3730,
    -2975, 5650), (-5150, 5270,
    -625)), 4, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0210 : BasePool := (.node gPool3p29_pool29Part0208
    gPool3p29_pool29Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0211 : BasePool := (.node gPool3p29_pool29Part0207
    gPool3p29_pool29Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0212 : BasePool := (.leaf ⟨((2465, -170, 6970), (-2030,
    7055, 890), (-6670,
    -2210, 2305)), 4, 0, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0213 : BasePool := (.leaf ⟨((3745, -4990, -3970), (-3590,
    -5455, 3470), (-5270, 170,
    -5185)), 4, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0214 : BasePool := (.node gPool3p29_pool29Part0212
    gPool3p29_pool29Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0215 : BasePool := (.leaf ⟨((2421, -6840, 1428), (6120,
    2805, 3060), (-3372, 180,
    6579)), 0, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0216 : BasePool := (.leaf ⟨((-3915, -6180, -1080), (5916,
    -3213, -3060), (2088, -2484,
    6645)), 0, 4, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0217 : BasePool := (.node gPool3p29_pool29Part0215
    gPool3p29_pool29Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0218 : BasePool := (.node gPool3p29_pool29Part0214
    gPool3p29_pool29Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0219 : BasePool := (.node gPool3p29_pool29Part0211
    gPool3p29_pool29Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0220 : BasePool := (.node gPool3p29_pool29Part0204
    gPool3p29_pool29Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0221 : BasePool := (.leaf ⟨((-3075, 6264, -2448), (1800,
    -1827, -6936), (-6480, -3480, -765)), 0, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0222 : BasePool := (.leaf ⟨((-4275, 5748, -1836), (4020,
    1035,
    -6120), (-4500, -4536, -3723)), 0, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0223 : BasePool := (.node gPool3p29_pool29Part0221
    gPool3p29_pool29Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0224 : BasePool := (.leaf ⟨((6435, -3432, 1224), (3480,
    6525, 0), (-1080, 576, 7293)), 0, 5, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0225 : BasePool := (.leaf ⟨((5355, 5040, -780), (-4080,
    3555,
    -5040), (-3060, 4080, 5355)), 0, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0226 : BasePool := (.node gPool3p29_pool29Part0224
    gPool3p29_pool29Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0227 : BasePool := (.node gPool3p29_pool29Part0223
    gPool3p29_pool29Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0228 : BasePool := (.leaf ⟨((2805, 3960, -5580),
    (-6120, -1245, -3960), (-3060, 6120, 2805)), 0, 0, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0229 : BasePool := (.leaf ⟨((5215, -3230, 4130),
    (-1670, -6545, -3010), (4970, 1190, -5345)), 2, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0230 : BasePool := (.node gPool3p29_pool29Part0228
    gPool3p29_pool29Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0231 : BasePool := (.leaf ⟨((-2465, 6070,
    -3430), (4930, -1055, -5410), (-4930, -4090, -3695)), 2, 0, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0232 : BasePool := (.leaf ⟨((-6655, 3190,
    470), (-590, -145, -7370), (-3170, -6670, 385)), 3, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0233 : BasePool := (.node gPool3p29_pool29Part0231
    gPool3p29_pool29Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0234 : BasePool := (.node gPool3p29_pool29Part0230
    gPool3p29_pool29Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0235 : BasePool := (.node gPool3p29_pool29Part0227
    gPool3p29_pool29Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0236 : BasePool := (.leaf ⟨((4053, -4896, 3780), (-2160,
    -5355, -4620), (5796, 1428, -4365)), 0, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0237 : BasePool := (.leaf ⟨((-4437, 2784, 5220), (4080,
    6165, 180), (-4284, 2988, -5235)), 0, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0238 : BasePool := (.node gPool3p29_pool29Part0236
    gPool3p29_pool29Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0239 : BasePool := (.leaf ⟨((-3915, 3480, 5220), (-2568,
    4725, -5076), (-5724, -4500, -1293)), 0, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0240 : BasePool := (.leaf ⟨((2325, 0, -7020), (5616,
    4437,
    1860), (4212, -5916, 1395)), 0, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0241 : BasePool := (.node gPool3p29_pool29Part0239
    gPool3p29_pool29Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0242 : BasePool := (.node gPool3p29_pool29Part0238
    gPool3p29_pool29Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0243 : BasePool := (.leaf ⟨((-2805, 6840, 180), (1224,
    693,
    -7260), (-6732, -2724, -1395)), 0, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0244 : BasePool := (.leaf ⟨((1035, 5964, -4248), (-4020,
    -3123, -5364), (-6120, 3060, 2805)), 0, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0245 : BasePool := (.node gPool3p29_pool29Part0243
    gPool3p29_pool29Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0246 : BasePool := (.leaf ⟨((1395, -5916, -4212), (-1860,
    -4437, 5616), (-7020, 0, -2325)), 0, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0247 : BasePool := (.leaf ⟨((-5835, 4284, -1512), (3780,
    3213, -5484), (-2520, -5100, -4725)), 0, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0248 : BasePool := (.node gPool3p29_pool29Part0246
    gPool3p29_pool29Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0249 : BasePool := (.node gPool3p29_pool29Part0245
    gPool3p29_pool29Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0250 : BasePool := (.node gPool3p29_pool29Part0242
    gPool3p29_pool29Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0251 : BasePool := (.node gPool3p29_pool29Part0235
    gPool3p29_pool29Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0252 : BasePool := (.node gPool3p29_pool29Part0220
    gPool3p29_pool29Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0253 : BasePool := (.node gPool3p29_pool29Part0189
    gPool3p29_pool29Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0254 : BasePool := (.node gPool3p29_pool29Part0126
    gPool3p29_pool29Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0255 : BasePool := (.leaf ⟨((-2595, 6840, 1080), (1080,
    1539,
    -7152), (-6840, -2352, -1539)), 0, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0256 : BasePool := (.leaf ⟨((-2595, -6840, -1080),
    (-1080,
    1539,
    -7152), (6840, -2352, -1539)), 0, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0257 : BasePool := (.node gPool3p29_pool29Part0255
    gPool3p29_pool29Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0258 : BasePool := (.leaf ⟨((4433, 3590, -4706), (-1210,
    6305, 3670), (5794, -1430, 4367)), 2, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0259 : BasePool := (.leaf ⟨((-5455, -4930, 790), (-1234,
    2465,
    6862), (-4838, 4930, -2641)), 2, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0260 : BasePool := (.node gPool3p29_pool29Part0258
    gPool3p29_pool29Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0261 : BasePool := (.node gPool3p29_pool29Part0257
    gPool3p29_pool29Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0262 : BasePool := (.leaf ⟨((959, 6170, -3962),
    (-4838, 3535, 4334), (5510, 2030, 4495)), 2, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0263 : BasePool := (.leaf ⟨((-6593, 2074, 2630), (2326,
    -1343, 6890), (2410, 6970, 545)), 2, 4, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0264 : BasePool := (.node gPool3p29_pool29Part0262
    gPool3p29_pool29Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0265 : BasePool := (.leaf ⟨((145, 3190, -6670), (-5542,
    -4369, -2210), (-4894, 5042, 2305)), 2, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0266 : BasePool := (.leaf ⟨((-1855, 6962, 1666), (-6910,
    -2191, 1462), (1870, -1190, 7055)), 2, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0267 : BasePool := (.node gPool3p29_pool29Part0265
    gPool3p29_pool29Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0268 : BasePool := (.node gPool3p29_pool29Part0264
    gPool3p29_pool29Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0269 : BasePool := (.node gPool3p29_pool29Part0261
    gPool3p29_pool29Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0270 : BasePool := (.leaf ⟨((-5345,
    4438, 2534), (-5110, -4591, -2738), (-70, -3730, 6385)), 2, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0271 : BasePool := (.leaf ⟨((3425, 6554,
    22), (230, -145, 7390), (6550, -3422, -271)), 2, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0272 : BasePool := (.node gPool3p29_pool29Part0270
    gPool3p29_pool29Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0273 : BasePool := (.leaf ⟨((-5185, 5258,
    394), (170, 719, -7358), (-5270, -5150, -625)), 2, 5, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0274 : BasePool := (.leaf ⟨((-385, -6178, -4046),
    (3170, 3521, -5678), (6670, -2030, 2465)), 2, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0275 : BasePool := (.node gPool3p29_pool29Part0273
    gPool3p29_pool29Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0276 : BasePool := (.node gPool3p29_pool29Part0272
    gPool3p29_pool29Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0277 : BasePool := (.leaf ⟨((-2735,
    6826, 782), (-5770, -1825, -4250), (-3730, -2182, 6001)), 2, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0278 : BasePool := (.leaf ⟨((3377, 3430,
    -5614), (-6230, 3695, -1490), (2114, 5410, 4577)), 3, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0279 : BasePool := (.node gPool3p29_pool29Part0277
    gPool3p29_pool29Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0280 : BasePool := (.leaf ⟨((-2575,
    5230, 4550), (2114, 5215, -4798), (-6602, -370, -3311)), 3, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0281 : BasePool := (.leaf ⟨((-1, -7310,
    1118), (1118, 1105, 7226), (-7310, 170, 1105)), 3, 3, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0282 : BasePool := (.node gPool3p29_pool29Part0280
    gPool3p29_pool29Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0283 : BasePool := (.node gPool3p29_pool29Part0279
    gPool3p29_pool29Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0284 : BasePool := (.node gPool3p29_pool29Part0276
    gPool3p29_pool29Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0285 : BasePool := (.node gPool3p29_pool29Part0269
    gPool3p29_pool29Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0286 : BasePool := (.leaf ⟨((-3521, 5678, -3170), (2030,
    -2465, -6670), (-6178, -4046, -385)), 3, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0287 : BasePool := (.leaf ⟨((497, -4046, 6170), (6446,
    3247,
    1610), (-3590, 5270, 3745)), 3, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0288 : BasePool := (.node gPool3p29_pool29Part0286
    gPool3p29_pool29Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0289 : BasePool := (.leaf ⟨((2815, 2414, -6398), (-6530,
    -1105, -3290), (-2030, 6902, 1711)), 3, 5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0290 : BasePool := (.leaf ⟨((2785, -6802, 814), (6830,
    2689,
    -898), (530, 1090, 7295)), 3, 5, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0291 : BasePool := (.node gPool3p29_pool29Part0289
    gPool3p29_pool29Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0292 : BasePool := (.node gPool3p29_pool29Part0288
    gPool3p29_pool29Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0293 : BasePool := (.leaf ⟨((3425, -6554, -22), (-230,
    -145,
    7390), (-6550, -3422, -271)), 3, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0294 : BasePool := (.leaf ⟨((-3295, 6610, -370), (-6530,
    -3313, -1034), (-1090, -134, 7313)), 3, 5, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0295 : BasePool := (.node gPool3p29_pool29Part0293
    gPool3p29_pool29Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0296 : BasePool := (.leaf ⟨((-2975, 5858, 3394), (-5950,
    -4031, 1742), (3230, -2030, 6335)), 3, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0297 : BasePool := (.leaf ⟨((65, -7058, -2206), (3470,
    -1919, 6242), (-6530, -1090, 3295)), 3, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0298 : BasePool := (.node gPool3p29_pool29Part0296
    gPool3p29_pool29Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0299 : BasePool := (.node gPool3p29_pool29Part0295
    gPool3p29_pool29Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0300 : BasePool := (.node gPool3p29_pool29Part0292
    gPool3p29_pool29Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0301 : BasePool := (.leaf ⟨((-5455, -2858, 4094), (-3590,
    -1969, -6158), (3470, -6530, 65)),
    3, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0302 : BasePool := (.leaf ⟨((2015, -4718, -5326), (3170,
    5551, -3718), (6370, -1270, 3535)), 3, 6,
    14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0303 : BasePool := (.node gPool3p29_pool29Part0301
    gPool3p29_pool29Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0304 : BasePool := (.leaf ⟨((-2465, 5474, 4318), (2030,
    4945, -5110), (-6670, -518, -3151)), 3,
    6, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0305 : BasePool := (.leaf ⟨((6545, -290, -3430), (1870,
    -5887, 4066), (-2890, -4466, -5137)), 3, 6,
    17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0306 : BasePool := (.node gPool3p29_pool29Part0304
    gPool3p29_pool29Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0307 : BasePool := (.node gPool3p29_pool29Part0303
    gPool3p29_pool29Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0308 : BasePool := (.leaf ⟨((-5425, -3230, 3850), (-1826,
    6545, 2918), (-4682, 1190,
    -5599)), 4, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0309 : BasePool := (.leaf ⟨((4769, -5570, 958), (-142,
    1135,
    7306), (-5650, -4730, 625)),
    4, 3, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0310 : BasePool := (.node gPool3p29_pool29Part0308
    gPool3p29_pool29Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0311 : BasePool := (.leaf ⟨((-2849, 6530, 1982), (-6818,
    -2815, -526), (290, -2030, 7105)),
    4, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0312 : BasePool := (.leaf ⟨((2849, -6182, 2890), (-6790,
    -2255, 1870), (-682, -3374, -6545)), 4,
    4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0313 : BasePool := (.node gPool3p29_pool29Part0311
    gPool3p29_pool29Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0314 : BasePool := (.node gPool3p29_pool29Part0310
    gPool3p29_pool29Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0315 : BasePool := (.node gPool3p29_pool29Part0307
    gPool3p29_pool29Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0316 : BasePool := (.node gPool3p29_pool29Part0300
    gPool3p29_pool29Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0317 : BasePool := (.node gPool3p29_pool29Part0285
    gPool3p29_pool29Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0318 : BasePool := (.leaf ⟨((-625, 5650, -4730), (-7282,
    -1199, -470), (-1126, 4618, 5665)), 4, 4, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0319 : BasePool := (.leaf ⟨((-5839, -2198, 3970), (-3850,
    -1025, -6230), (2402, -6986, -335)), 4, 4, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0320 : BasePool := (.node gPool3p29_pool29Part0318
    gPool3p29_pool29Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0321 : BasePool := (.leaf ⟨((-847, 7246, 1210),
    (7346, 847, 70), (-70, 1210, -7295)), 4, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0322 : BasePool := (.leaf ⟨((4495, -4522, 3746), (-5510,
    -4879, 722), (2030, -3230, -6335)), 4, 6, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0323 : BasePool := (.node gPool3p29_pool29Part0321
    gPool3p29_pool29Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0324 : BasePool := (.node gPool3p29_pool29Part0320
    gPool3p29_pool29Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0325 : BasePool := (.leaf ⟨((4255, 5630, 2210),
    (4510, -1153, -5746), (-4030, 4654, -4097)), 4, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0326 : BasePool := (.leaf ⟨((2735, 3470, -5930),
    (5770, 2305, 4010), (3730, -6110, -1855)), 2, 0, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0327 : BasePool := (.node gPool3p29_pool29Part0325
    gPool3p29_pool29Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0328 : BasePool := (.leaf ⟨((-625, -5270, 5150),
    (-5650, -2975, -3730), (4730, -4250, -3775)), 3, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0329 : BasePool := (.leaf ⟨((1105, 170, 7310), (-5230,
    5185, 670), (-5110, -5270, 895)), 4, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0330 : BasePool := (.node gPool3p29_pool29Part0328
    gPool3p29_pool29Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0331 : BasePool := (.node gPool3p29_pool29Part0327
    gPool3p29_pool29Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0332 : BasePool := (.node gPool3p29_pool29Part0324
    gPool3p29_pool29Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0333 : BasePool := (.leaf ⟨((1265, 5830,
    -4370), (4030, -4255, -4510), (-6070, -1610, -3905)), 4, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0334 : BasePool := (.leaf ⟨((3745, 290,
    -6370), (-1610, -7105, -1270), (-6170, 2030, -3535)), 4, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0335 : BasePool := (.node gPool3p29_pool29Part0333
    gPool3p29_pool29Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0336 : BasePool := (.leaf ⟨((-6165,
    4080, -180), (2784, 4437, 5220), (2988, 4284, -5235)), 0, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0337 : BasePool := (.leaf ⟨((3213, 6180,
    -2484), (5916, -3915, -2088), (-3060, -1080, -6645)), 0, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0338 : BasePool := (.node gPool3p29_pool29Part0336
    gPool3p29_pool29Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0339 : BasePool := (.node gPool3p29_pool29Part0335
    gPool3p29_pool29Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0340 : BasePool := (.leaf ⟨((2589, 2448, 6480), (-4752,
    5661, -240), (-5040, -4080, 3555)), 0, 4, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0341 : BasePool := (.leaf ⟨((-3089, -530, 6698), (6302,
    -2785, 2686), (2330, 6830, 1615)), 2, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0342 : BasePool := (.node gPool3p29_pool29Part0340
    gPool3p29_pool29Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0343 : BasePool := (.leaf ⟨((-2095, -170, -7090), (2074,
    7055, -782), (6782, -2210, -1951)), 3, 3, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0344 : BasePool := (.leaf ⟨((1729, -4522, 5590), (7190,
    1105, -1330), (-22, 5746, 4655)), 3, 4, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0345 : BasePool := (.node gPool3p29_pool29Part0343
    gPool3p29_pool29Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0346 : BasePool := (.node gPool3p29_pool29Part0342
    gPool3p29_pool29Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0347 : BasePool := (.node gPool3p29_pool29Part0339
    gPool3p29_pool29Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0348 : BasePool := (.node gPool3p29_pool29Part0332
    gPool3p29_pool29Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0349 : BasePool := (.leaf ⟨((7265, -1370, -170), (842,
    5119,
    -5270), (1094, 5158, 5185)), 4,
    4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0350 : BasePool := (.leaf ⟨((-4495, 2590, -5270), (-2030,
    -6913, -1666), (-5510, 434, 4913)), 4, 6, 4,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0351 : BasePool := (.node gPool3p29_pool29Part0349
    gPool3p29_pool29Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0352 : BasePool := (.leaf ⟨((-2465, 6902, -986), (6970,
    2465, -170), (170, -986, -7327)), 3, 6, 0,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0353 : BasePool := (.leaf ⟨((1245, 6120, -3960), (2520,
    -4131, -5592), (-6840, -408, -2781)), 0, 6, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0354 : BasePool := (.node gPool3p29_pool29Part0352
    gPool3p29_pool29Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0355 : BasePool := (.node gPool3p29_pool29Part0351
    gPool3p29_pool29Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0356 : BasePool := (.leaf ⟨((-7105, -1798, -986), (290,
    2639, -6902), (2030, -6670, -2465)), 2, 6,
    4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0357 : BasePool := (.leaf ⟨((-6165, -180, 4080), (4020,
    1035, 6120), (-720, 7320, -765)), 0, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0358 : BasePool := (.node gPool3p29_pool29Part0356
    gPool3p29_pool29Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0359 : BasePool := (.leaf ⟨((-145, -6670, 3190), (1450,
    3103, 6554), (-7250, 754, 1247)), 2, 5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0360 : BasePool := (.leaf ⟨((-1105, -7250, 950), (-4250,
    -145, -6050), (5950, -1450, -4145)), 3, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0361 : BasePool := (.node gPool3p29_pool29Part0359
    gPool3p29_pool29Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0362 : BasePool := (.node gPool3p29_pool29Part0358
    gPool3p29_pool29Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0363 : BasePool := (.node gPool3p29_pool29Part0355
    gPool3p29_pool29Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0364 : BasePool := (.leaf ⟨((-2465, -986, 6902), (-6970,
    527, -2414), (-170, -7310, -1105)),
    2, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0365 : BasePool := (.leaf ⟨((-5931, -4080, -1692), (2400,
    -5355, 4500), (-3708, 3060, 5619)), 0, 3,
    3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0366 : BasePool := (.node gPool3p29_pool29Part0364
    gPool3p29_pool29Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0367 : BasePool := (.leaf ⟨((-405, -3060, 6720), (1836,
    6477, 3060), (-7152, 1836, 405)), 0, 4,
    2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0368 : BasePool := (.leaf ⟨((-4437, -2784, -5220),
    (-4080,
    6165, 180), (4284, 2988, -5235)), 0, 4, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0369 : BasePool := (.node gPool3p29_pool29Part0367
    gPool3p29_pool29Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0370 : BasePool := (.node gPool3p29_pool29Part0366
    gPool3p29_pool29Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0371 : BasePool := (.leaf ⟨((-2595, -3240, -6120), (6120,
    -4131, -408), (-3240, -5208,
    4131)), 0, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0372 : BasePool := (.leaf ⟨((-1995, -6012, -3816), (1980,
    -4275, 5700), (-6840, 516,
    2763)), 0, 5, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0373 : BasePool := (.node gPool3p29_pool29Part0371
    gPool3p29_pool29Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0374 : BasePool := (.leaf ⟨((405, 6720, -3060), (240,
    3051,
    6732), (7380, -468,
    -51)), 0, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0375 : BasePool := (.leaf ⟨((-1457, -7250, 26), (590,
    -145,
    -7370), (7226, -1450, 607)), 2,
    3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0376 : BasePool := (.node gPool3p29_pool29Part0374
    gPool3p29_pool29Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0377 : BasePool := (.node gPool3p29_pool29Part0373
    gPool3p29_pool29Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0378 : BasePool := (.node gPool3p29_pool29Part0370
    gPool3p29_pool29Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0379 : BasePool := (.node gPool3p29_pool29Part0363
    gPool3p29_pool29Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0380 : BasePool := (.node gPool3p29_pool29Part0348
    gPool3p29_pool29Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0381 : BasePool := (.node gPool3p29_pool29Part0317
    gPool3p29_pool29Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0382 : BasePool := (.leaf ⟨((-2975, -5858, -3394),
    (5950, -4031, 1742), (-3230, -2030, 6335)), 2, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0383 : BasePool := (.leaf ⟨((-3679, -4550, -4522),
    (-3878, -2575, 5746), (-5110, 5230, -1105)), 3, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0384 : BasePool := (.node gPool3p29_pool29Part0382
    gPool3p29_pool29Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0385 : BasePool := (.leaf ⟨((1727, -7190, 86),
    (-4090, -1055, -6070), (5914, 1370, -4223)), 3, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0386 : BasePool := (.leaf ⟨((5263, 5066, 1150), (3866,
    -4913, 3950), (3470, -2210, -6145)), 3, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0387 : BasePool := (.node gPool3p29_pool29Part0385
    gPool3p29_pool29Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0388 : BasePool := (.node gPool3p29_pool29Part0384
    gPool3p29_pool29Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0389 : BasePool := (.leaf ⟨((-2975, -6154,
    -2822), (6230, -3695, 1490), (-2650, -1778, 6671)), 3, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0390 : BasePool := (.leaf ⟨((-5185, -5258,
    -394), (-170, 719, -7358), (5270, -5150, -625)), 3, 5, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0391 : BasePool := (.node gPool3p29_pool29Part0389
    gPool3p29_pool29Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0392 : BasePool := (.leaf ⟨((-385, 6178,
    4046), (-3170, 3521, -5678), (-6670, -2030, 2465)), 3, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0393 : BasePool := (.leaf ⟨((3775, -6238,
    1234), (5150, 3841, 3662), (-3730, -1010, 6305)), 3, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0394 : BasePool := (.node gPool3p29_pool29Part0392
    gPool3p29_pool29Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0395 : BasePool := (.node gPool3p29_pool29Part0391
    gPool3p29_pool29Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0396 : BasePool := (.node gPool3p29_pool29Part0388
    gPool3p29_pool29Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0397 : BasePool := (.leaf ⟨((-1073, -986, 7250), (-4814,
    -5423, -1450), (5510, -4930, 145)), 2, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0398 : BasePool := (.leaf ⟨((-145, 1450, 7250), (-4930,
    -5423, 986), (5510, -4814, 1073)), 3, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0399 : BasePool := (.node gPool3p29_pool29Part0397
    gPool3p29_pool29Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0400 : BasePool := (.leaf ⟨((-2465, 6554, -2378), (-4930,
    145, 5510), (4930, 3422, 4321)), 3, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0401 : BasePool := (.leaf ⟨((-527,
    -6970, -2414), (-986, 2465, -6902), (7310, -170, -1105)), 3, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0402 : BasePool := (.node gPool3p29_pool29Part0400
    gPool3p29_pool29Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0403 : BasePool := (.node gPool3p29_pool29Part0399
    gPool3p29_pool29Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0404 : BasePool := (.leaf ⟨((765, 1104, -7272), (4080,
    -6147, -504), (-6120, -3960, -1245)), 0, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0405 : BasePool := (.leaf ⟨((4495, 1090, -5770), (-5510,
    3295, -3670), (2030, 6530, 2815)), 2, 0, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0406 : BasePool := (.node gPool3p29_pool29Part0404
    gPool3p29_pool29Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0407 : BasePool := (.leaf ⟨((-145, -4250, 6050), (-7250,
    -1105, -950), (1450, -5950, -4145)), 3, 0, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0408 : BasePool := (.leaf ⟨((6305, 3730, 1010), (3670,
    -6385, 670), (1210, -70, -7295)), 3, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0409 : BasePool := (.node gPool3p29_pool29Part0407
    gPool3p29_pool29Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0410 : BasePool := (.node gPool3p29_pool29Part0406
    gPool3p29_pool29Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0411 : BasePool := (.node gPool3p29_pool29Part0403
    gPool3p29_pool29Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0412 : BasePool := (.node gPool3p29_pool29Part0396
    gPool3p29_pool29Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0413 : BasePool := (.leaf ⟨((6435, 3480, 1080), (3432,
    -6525, 576), (1224, 0, -7293)), 0, 2,
    15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0414 : BasePool := (.leaf ⟨((-693, 1224, 7260), (6840,
    2805,
    180), (-2724, 6732, -1395)), 0, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0415 : BasePool := (.node gPool3p29_pool29Part0413
    gPool3p29_pool29Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0416 : BasePool := (.leaf ⟨((5619, 3708, -3060), (1692,
    -5931, -4080), (-4500, 2400, -5355)), 0, 4, 4,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0417 : BasePool := (.leaf ⟨((4851, 132, -5580), (4668,
    -4149, 3960), (-3060, -6120, -2805)), 0, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0418 : BasePool := (.node gPool3p29_pool29Part0416
    gPool3p29_pool29Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0419 : BasePool := (.node gPool3p29_pool29Part0415
    gPool3p29_pool29Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0420 : BasePool := (.leaf ⟨((-1995, -6660, 2520), (6660,
    -819, 3108), (-2520, 3108, 6219)), 0, 5,
    8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0421 : BasePool := (.leaf ⟨((5355, 0, -5100), (-2160,
    6699,
    -2268), (4620, 3132, 4851)), 0, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0422 : BasePool := (.node gPool3p29_pool29Part0420
    gPool3p29_pool29Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0423 : BasePool := (.leaf ⟨((1245, -6120, 3960), (-2520,
    -4131, -5592), (6840, -408, -2781)), 0, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0424 : BasePool := (.leaf ⟨((-799, -5950, 4318), (6818,
    1025, 2674), (-2750, 4270, 5375)), 2, 2, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0425 : BasePool := (.node gPool3p29_pool29Part0423
    gPool3p29_pool29Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0426 : BasePool := (.node gPool3p29_pool29Part0422
    gPool3p29_pool29Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0427 : BasePool := (.node gPool3p29_pool29Part0419
    gPool3p29_pool29Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0428 : BasePool := (.leaf ⟨((3313, -5630, -3466), (-6050,
    -4145, 950), (-2666, 2410,
    -6463)), 2, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0429 : BasePool := (.leaf ⟨((959, -6170, 3962), (4838,
    3535,
    4334), (-5510, 2030, 4495)),
    3, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0430 : BasePool := (.node gPool3p29_pool29Part0428
    gPool3p29_pool29Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0431 : BasePool := (.leaf ⟨((-5423, -3190, 3886), (4250,
    145, 6050), (-2686, 6670, 1727)),
    3, 2, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0432 : BasePool := (.leaf ⟨((1615, -1870, 6970), (-7106,
    833, 1870), (-1258, -7106, -1615)), 3, 4,
    0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0433 : BasePool := (.node gPool3p29_pool29Part0431
    gPool3p29_pool29Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0434 : BasePool := (.node gPool3p29_pool29Part0430
    gPool3p29_pool29Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0435 : BasePool := (.leaf ⟨((-1055, -5410, 4930), (-4090,
    -3695, -4930), (6070, -3430,
    -2465)), 3, 0, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0436 : BasePool := (.leaf ⟨((5355, -780, -5040), (3060,
    -5355, 4080), (-4080, -5040,
    -3555)), 0, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0437 : BasePool := (.node gPool3p29_pool29Part0435
    gPool3p29_pool29Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0438 : BasePool := (.leaf ⟨((-6239, -2210, -3298),
    (-1870,
    7055, -1190), (3502,
    -170, -6511)), 2, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0439 : BasePool := (.leaf ⟨((-4895, -2050, -5150),
    (-1450,
    7105, -1450), (5350, 50,
    -5105)), 3, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0440 : BasePool := (.node gPool3p29_pool29Part0438
    gPool3p29_pool29Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0441 : BasePool := (.node gPool3p29_pool29Part0437
    gPool3p29_pool29Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0442 : BasePool := (.node gPool3p29_pool29Part0434
    gPool3p29_pool29Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0443 : BasePool := (.node gPool3p29_pool29Part0427
    gPool3p29_pool29Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0444 : BasePool := (.node gPool3p29_pool29Part0412
    gPool3p29_pool29Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0445 : BasePool := (.leaf ⟨((-2465, -3430, 6070),
    (-4930, -3695, -4090), (4930, -5410, -1055)), 3, 0, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0446 : BasePool := (.leaf ⟨((175, 6650, -3230),
    (-3230, 2975, 5950), (6650, 1270, 2975)), 3, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0447 : BasePool := (.node gPool3p29_pool29Part0445
    gPool3p29_pool29Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0448 : BasePool := (.leaf ⟨((335, -2270, -7030),
    (-6230, 3695, -1490), (3970, 5990, -1745)), 3, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0449 : BasePool := (.leaf ⟨((-1135, -4730, 5570),
    (-4270, -4145, -4390), (5930, -3890, -2095)), 3, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0450 : BasePool := (.node gPool3p29_pool29Part0448
    gPool3p29_pool29Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0451 : BasePool := (.node gPool3p29_pool29Part0447
    gPool3p29_pool29Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0452 : BasePool := (.leaf ⟨((2095,
    170, -7090), (-6670, -2465, -2030), (-2410, 6970, -545)), 4, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0453 : BasePool := (.leaf ⟨((-6579, 180,
    -3372), (-3060, 2805, 6120), (1428, 6840, -2421)), 0, 2, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0454 : BasePool := (.node gPool3p29_pool29Part0452
    gPool3p29_pool29Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0455 : BasePool := (.leaf ⟨((-1131, 0,
    7308), (-5040, 5355, -780), (-5292, -5100, -819)), 0, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0456 : BasePool := (.leaf ⟨((-2465, 3430, -6070),
    (4930, -3695, -4090), (-4930, -5410, -1055)), 2, 0, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0457 : BasePool := (.node gPool3p29_pool29Part0455
    gPool3p29_pool29Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0458 : BasePool := (.node gPool3p29_pool29Part0454
    gPool3p29_pool29Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0459 : BasePool := (.node gPool3p29_pool29Part0451
    gPool3p29_pool29Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0460 : BasePool := (.leaf ⟨((5215, 3230, -4130), (1670,
    -6545, -3010), (-4970, 1190, -5345)), 3, 0, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0461 : BasePool := (.leaf ⟨((6335, 3430, -1670), (3230,
    -6545, -1190), (-2030, 290, -7105)), 4, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0462 : BasePool := (.node gPool3p29_pool29Part0460
    gPool3p29_pool29Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0463 : BasePool := (.leaf ⟨((819, 5292, -5100), (7308,
    -1131, 0), (-780, -5040, -5355)), 0, 1, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0464 : BasePool := (.leaf ⟨((-3837, 1584, -6120), (5040,
    -3555, -4080), (-3816, -6288, 765)), 0, 1, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0465 : BasePool := (.node gPool3p29_pool29Part0463
    gPool3p29_pool29Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0466 : BasePool := (.node gPool3p29_pool29Part0462
    gPool3p29_pool29Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0467 : BasePool := (.leaf ⟨((4851, -132, 5580), (-4668,
    -4149, 3960), (3060, -6120, -2805)), 0, 1, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0468 : BasePool := (.leaf ⟨((-483, 7056, 2160), (2160,
    2205,
    -6720), (-7056, 192, -2205)), 0, 1, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0469 : BasePool := (.node gPool3p29_pool29Part0467
    gPool3p29_pool29Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0470 : BasePool := (.leaf ⟨((1035, 4020, -6120), (5748,
    -4275, -1836), (-4536, -4500, -3723)), 0, 2, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0471 : BasePool := (.leaf ⟨((2763, -5700, -3816), (516,
    4275, -6012), (6840, 1980, 1995)), 0, 2, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0472 : BasePool := (.node gPool3p29_pool29Part0470
    gPool3p29_pool29Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0473 : BasePool := (.node gPool3p29_pool29Part0469
    gPool3p29_pool29Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0474 : BasePool := (.node gPool3p29_pool29Part0466
    gPool3p29_pool29Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0475 : BasePool := (.node gPool3p29_pool29Part0459
    gPool3p29_pool29Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0476 : BasePool := (.leaf ⟨((819, 5100, -5292), (780,
    -5355,
    -5040), (-7308, 0,
    -1131)), 0, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0477 : BasePool := (.leaf ⟨((405, -1836, -7152), (3060,
    -6477, 1836), (-6720, -3060,
    405)), 0, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0478 : BasePool := (.node gPool3p29_pool29Part0476
    gPool3p29_pool29Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0479 : BasePool := (.leaf ⟨((-5355, 4992, 1044), (4080,
    3285, 5220), (3060, 4356,
    -5133)), 0, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0480 : BasePool := (.leaf ⟨((1025, -5950, 4270), (-658,
    -4369, -5930), (7294, 442,
    -1135)), 2, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0481 : BasePool := (.node gPool3p29_pool29Part0479
    gPool3p29_pool29Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0482 : BasePool := (.node gPool3p29_pool29Part0478
    gPool3p29_pool29Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0483 : BasePool := (.leaf ⟨((-2273, -2414, -6610), (6914,
    527, -2570),
    (1310, -6970, 2095)), 2, 1, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0484 : BasePool := (.leaf ⟨((-2431, 1142, -6890), (-6970,
    65, 2470), (442,
    7306, 1055)), 2, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0485 : BasePool := (.node gPool3p29_pool29Part0483
    gPool3p29_pool29Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0486 : BasePool := (.leaf ⟨((1343, 1190, 7174), (-1450,
    -7105, 1450), (7126,
    -1670, -1057)), 2, 2, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0487 : BasePool := (.leaf ⟨((-1441, -2350, 6862), (-6862,
    -1825, -2066), (2350,
    -6770, -1825)), 2, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0488 : BasePool := (.node gPool3p29_pool29Part0486
    gPool3p29_pool29Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0489 : BasePool := (.node gPool3p29_pool29Part0485
    gPool3p29_pool29Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0490 : BasePool := (.node gPool3p29_pool29Part0482
    gPool3p29_pool29Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0491 : BasePool := (.leaf ⟨((-5663, -3290, 3434), (-4250,
    1105, -5950), (2134, -6530, -2737)), 2, 3, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0492 : BasePool := (.leaf ⟨((-3263, 6550, -1066), (170,
    -1105,
    -7310), (-6634, -3250, 337)), 2, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0493 : BasePool := (.node gPool3p29_pool29Part0491
    gPool3p29_pool29Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0494 : BasePool := (.leaf ⟨((-4223, -86, -6070), (-5914,
    1727,
    4090), (1370, 7190, -1055)), 2, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0495 : BasePool := (.leaf ⟨((-2815, -5542, 4006), (-3670,
    -2431,
    -5942), (5770, -4250, -1825)), 2, 6, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0496 : BasePool := (.node gPool3p29_pool29Part0494
    gPool3p29_pool29Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0497 : BasePool := (.node gPool3p29_pool29Part0493
    gPool3p29_pool29Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0498 : BasePool := (.leaf ⟨((5185, -4454, 2822),
    (2330, -1615, -6830), (4730, 5678, 271)), 2, 6, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0499 : BasePool := (.leaf ⟨((-799, 4318, -5950), (-4130,
    -5215, -3230), (-6082, 2974, 2975)), 3, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0500 : BasePool := (.node gPool3p29_pool29Part0498
    gPool3p29_pool29Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0501 : BasePool := (.leaf ⟨((97, 7250, -1454), (-7390,
    145, 230), (254, 1450, 7247)), 3, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0502 : BasePool := (.leaf ⟨((6481, -3430, 958), (3542,
    6415,
    -994),
    (-370, 1330, 7265)), 3, 2, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0503 : BasePool := (.node gPool3p29_pool29Part0501
    gPool3p29_pool29Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0504 : BasePool := (.node gPool3p29_pool29Part0500
    gPool3p29_pool29Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0505 : BasePool := (.node gPool3p29_pool29Part0497
    gPool3p29_pool29Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0506 : BasePool := (.node gPool3p29_pool29Part0490
    gPool3p29_pool29Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0507 : BasePool := (.node gPool3p29_pool29Part0475
    gPool3p29_pool29Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0508 : BasePool := (.node gPool3p29_pool29Part0444
    gPool3p29_pool29Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0509 : BasePool := (.node gPool3p29_pool29Part0381
    gPool3p29_pool29Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29Part0510 : BasePool := (.node gPool3p29_pool29Part0254
    gPool3p29_pool29Part0509)

/-- Generated certificate root. -/
noncomputable def pool29 : BasePool := gPool3p29_pool29Part0510

theorem pool29_ok : poolValid 17 29 dirs17 dirs29 pool29 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
