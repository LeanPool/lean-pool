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
noncomputable abbrev gPool3p29_pool29_part_0000 : BasePool := (.leaf ⟨((-2805, -3060, -6120), (5364,
    3123, -4020), (4248, -5964, 1035)), 0, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0001 : BasePool := (.leaf ⟨((4655, 5270, 2290), (5386,
    -2975,
    -4102), (-2002, 4250, -5711)), 2, 2, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0002 : BasePool := (.node gPool3p29_pool29_part_0000
    gPool3p29_pool29_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0003 : BasePool := (.leaf ⟨((-6305, 3862, 134), (-3590,
    -5759, -2938), (-1430, -2570, 6785)), 2, 6, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0004 : BasePool := (.leaf ⟨((-673, -2330, 6986), (-5510,
    -4495, -2030), (4886, -5390, -1327)), 3, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0005 : BasePool := (.node gPool3p29_pool29_part_0003
    gPool3p29_pool29_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0006 : BasePool := (.node gPool3p29_pool29_part_0002
    gPool3p29_pool29_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0007 : BasePool := (.leaf ⟨((-4625, -2350,
    5270), (-3422, -4321, -4930), (4646, -5522, 1615)), 4, 1, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0008 : BasePool := (.leaf ⟨((-5887, -2870,
    -3434), (1450, 4145, -5950), (4234, -5410, -2737)), 4, 3, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0009 : BasePool := (.node gPool3p29_pool29_part_0007
    gPool3p29_pool29_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0010 : BasePool := (.leaf ⟨((-5185,
    -170, -5270), (1094, -7265, -842), (-5158, -1370, 5119)), 4, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0011 : BasePool := (.leaf ⟨((-671, 2378,
    -6970), (6970, 2465, 170), (2378, -6554, -2465)), 4, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0012 : BasePool := (.node gPool3p29_pool29_part_0010
    gPool3p29_pool29_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0013 : BasePool := (.node gPool3p29_pool29_part_0009
    gPool3p29_pool29_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0014 : BasePool := (.node gPool3p29_pool29_part_0006
    gPool3p29_pool29_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0015 : BasePool := (.leaf ⟨((5375, -2750, 4270), (4318,
    -799, -5950), (2674, 6818, 1025)), 4, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0016 : BasePool := (.leaf ⟨((1827,
    -6264, 3480), (3480, 3915, 5220), (-6264, 348, 3915)), 0, 1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0017 : BasePool := (.node gPool3p29_pool29_part_0015
    gPool3p29_pool29_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0018 : BasePool := (.leaf ⟨((-5185,
    170, -5270), (-4930, 2465, 4930), (1870, 6970, -1615)), 2, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0019 : BasePool := (.leaf ⟨((-2431, 6970,
    -442), (4250, 1105, -5950), (-5542, -2210, -4369)), 3, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0020 : BasePool := (.node gPool3p29_pool29_part_0018
    gPool3p29_pool29_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0021 : BasePool := (.node gPool3p29_pool29_part_0017
    gPool3p29_pool29_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0022 : BasePool := (.leaf ⟨((7265, 1370, -170), (-370,
    1055,
    -7310), (-1330, 7190, 1105)), 2, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0023 : BasePool := (.leaf ⟨((4495,
    -4930, -3190), (2330, 5185, -4730), (5390, 1870, 4705)), 4, 0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0024 : BasePool := (.node gPool3p29_pool29_part_0022
    gPool3p29_pool29_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0025 : BasePool := (.leaf ⟨((-2255, 1010, -6970), (-6790,
    -2255, 1870), (-1870, 6970, 1615)), 4, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0026 : BasePool := (.leaf ⟨((-6305, -1210, -3670),
    (-1010,
    7295, -670), (3730, -70, -6385)), 4, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0027 : BasePool := (.node gPool3p29_pool29_part_0025
    gPool3p29_pool29_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0028 : BasePool := (.node gPool3p29_pool29_part_0024
    gPool3p29_pool29_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0029 : BasePool := (.node gPool3p29_pool29_part_0021
    gPool3p29_pool29_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0030 : BasePool := (.node gPool3p29_pool29_part_0014
    gPool3p29_pool29_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0031 : BasePool := (.leaf ⟨((5397, 4896, 1260), (5040,
    -5355, -780), (396, 1428, -7245)), 0,
    1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0032 : BasePool := (.leaf ⟨((-6645, 180, 3240), (972,
    7155,
    1596), (-3096, 1860, -6453)), 0, 2, 8,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0033 : BasePool := (.node gPool3p29_pool29_part_0031
    gPool3p29_pool29_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0034 : BasePool := (.leaf ⟨((765, 7272, 1104), (6120,
    -1245,
    3960), (4080, 504, -6147)), 0, 6, 17,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0035 : BasePool := (.leaf ⟨((2255, -4970, -4990), (5570,
    4465, -1930), (4310, -3170, 5105)), 3, 0, 11,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0036 : BasePool := (.node gPool3p29_pool29_part_0034
    gPool3p29_pool29_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0037 : BasePool := (.node gPool3p29_pool29_part_0033
    gPool3p29_pool29_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0038 : BasePool := (.leaf ⟨((5345, -2030, -4690), (70,
    6815,
    -2870), (5110, 2030, 4945)), 3,
    0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0039 : BasePool := (.leaf ⟨((1615, -6970, 1870), (-1870,
    -2255, -6790), (6970, 1010, -2255)), 3, 0,
    17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0040 : BasePool := (.node gPool3p29_pool29_part_0038
    gPool3p29_pool29_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0041 : BasePool := (.leaf ⟨((5619, -3708, 3060), (-1692,
    -5931, -4080), (4500, 2400, -5355)), 0,
    1, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0042 : BasePool := (.leaf ⟨((1899, 6732, 2400), (5868,
    -51,
    -4500), (-4080, 3060, -5355)), 0, 1, 2,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0043 : BasePool := (.node gPool3p29_pool29_part_0041
    gPool3p29_pool29_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0044 : BasePool := (.node gPool3p29_pool29_part_0040
    gPool3p29_pool29_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0045 : BasePool := (.node gPool3p29_pool29_part_0037
    gPool3p29_pool29_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0046 : BasePool := (.leaf ⟨((4941, 2988, 4620), (-4212,
    -1941, 5760), (3540, -6480,
    405)), 0, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0047 : BasePool := (.leaf ⟨((-6165, 180, 4080), (-2988,
    -5235, -4284), (2784, -5220, 4437)),
    0, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0048 : BasePool := (.node gPool3p29_pool29_part_0046
    gPool3p29_pool29_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0049 : BasePool := (.leaf ⟨((-1293, -4500, -5724),
    (-5076,
    4725, -2568), (5220, 3480,
    -3915)), 0, 2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0050 : BasePool := (.leaf ⟨((-4149, -1860, -5832), (5700,
    1395, -4500), (2232, -7020,
    651)), 0, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0051 : BasePool := (.node gPool3p29_pool29_part_0049
    gPool3p29_pool29_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0052 : BasePool := (.node gPool3p29_pool29_part_0048
    gPool3p29_pool29_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0053 : BasePool := (.leaf ⟨((4275, -4020, 4500), (-3372,
    -6165, -2304),
    (5004, -720, -5397)), 0, 3, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0054 : BasePool := (.leaf ⟨((-3843, 4824, -4080), (-3240,
    2595, 6120),
    (5424, 4968, 765)), 0, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0055 : BasePool := (.node gPool3p29_pool29_part_0053
    gPool3p29_pool29_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0056 : BasePool := (.leaf ⟨((6645, 1800, 2700), (-3240,
    3339, 5748),
    (180, -6348, 3789)), 0, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0057 : BasePool := (.leaf ⟨((-405, 6480, -3540), (5760,
    -1941, -4212), (-4620,
    -2988, -4941)), 0, 6, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0058 : BasePool := (.node gPool3p29_pool29_part_0056
    gPool3p29_pool29_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0059 : BasePool := (.node gPool3p29_pool29_part_0055
    gPool3p29_pool29_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0060 : BasePool := (.node gPool3p29_pool29_part_0052
    gPool3p29_pool29_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0061 : BasePool := (.node gPool3p29_pool29_part_0045
    gPool3p29_pool29_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0062 : BasePool := (.node gPool3p29_pool29_part_0030
    gPool3p29_pool29_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0063 : BasePool := (.leaf ⟨((799, 7282,
    1010), (7310, -895, 670), (782, 926, -7295)), 2, 1, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0064 : BasePool := (.leaf ⟨((3263, 170, 6634),
    (6550, 1105, -3250), (-1066, 7310, 337)), 2, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0065 : BasePool := (.node gPool3p29_pool29_part_0063
    gPool3p29_pool29_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0066 : BasePool := (.leaf ⟨((-1297, 3890, 6154),
    (7090, 2095, 170), (-1654, 5930, -4097)), 2, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0067 : BasePool := (.leaf ⟨((-559, 3410, 6538), (238,
    -6545, 3434), (7370, 470, 385)), 2, 2, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0068 : BasePool := (.node gPool3p29_pool29_part_0066
    gPool3p29_pool29_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0069 : BasePool := (.node gPool3p29_pool29_part_0065
    gPool3p29_pool29_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0070 : BasePool := (.leaf ⟨((-5567, -2270, -4306),
    (-3170, 6655, 590), (3694, 2290, -5983)), 2, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0071 : BasePool := (.leaf ⟨((2975, -2650, -6230),
    (-6698, -161, -3130), (986, 6902, -2465)), 2, 4, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0072 : BasePool := (.node gPool3p29_pool29_part_0070
    gPool3p29_pool29_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0073 : BasePool := (.leaf ⟨((-5663, 3290,
    -3434), (4250, 1105, -5950), (-2134, -6530, -2737)), 3, 2, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0074 : BasePool := (.leaf ⟨((-6239, 2210,
    3298), (2, 6145, -4114), (-3970, -3470, -5185)), 3, 2, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0075 : BasePool := (.node gPool3p29_pool29_part_0073
    gPool3p29_pool29_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0076 : BasePool := (.node gPool3p29_pool29_part_0072
    gPool3p29_pool29_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0077 : BasePool := (.node gPool3p29_pool29_part_0069
    gPool3p29_pool29_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0078 : BasePool := (.leaf ⟨((-5839, 4510, -502), (3698,
    4255, -4786), (-2630, -4030, -5615)), 3, 2, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0079 : BasePool := (.leaf ⟨((6545, -2570, -2290), (-3434,
    -5215, -3962), (-238, 4570, -5809)), 3, 2, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0080 : BasePool := (.node gPool3p29_pool29_part_0078
    gPool3p29_pool29_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0081 : BasePool := (.leaf ⟨((5729, -1190, -4522), (-3178,
    4255, -5146), (3430, 5930, 2785)), 3, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0082 : BasePool := (.leaf ⟨((4465, -1930, -5570), (-2074,
    -7055, 782), (-5518, 1090, -4801)), 3, 3, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0083 : BasePool := (.node gPool3p29_pool29_part_0081
    gPool3p29_pool29_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0084 : BasePool := (.node gPool3p29_pool29_part_0080
    gPool3p29_pool29_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0085 : BasePool := (.leaf ⟨((-4495, 5770, -1090), (5626,
    4625, 1282), (1682, -50, -7201)), 3, 3, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0086 : BasePool := (.leaf ⟨((-6815, 2870, 70), (-406,
    -785,
    -7342), (-2842, -6770, 881)), 3, 3, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0087 : BasePool := (.node gPool3p29_pool29_part_0085
    gPool3p29_pool29_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0088 : BasePool := (.leaf ⟨((-6463, -2666, -2410),
    (-3466,
    3313, 5630), (-950, 6050, -4145)), 3, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0089 : BasePool := (.leaf ⟨((1057, -7126, -1670), (-7174,
    -1343, 1190), (-1450, 1450, -7105)), 3, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0090 : BasePool := (.node gPool3p29_pool29_part_0088
    gPool3p29_pool29_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0091 : BasePool := (.node gPool3p29_pool29_part_0087
    gPool3p29_pool29_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0092 : BasePool := (.node gPool3p29_pool29_part_0084
    gPool3p29_pool29_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0093 : BasePool := (.node gPool3p29_pool29_part_0077
    gPool3p29_pool29_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0094 : BasePool := (.leaf ⟨((1615, -6970, 1870), (-5962,
    -209, 4370), (-4066, -2462,
    -5665)), 3, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0095 : BasePool := (.leaf ⟨((545, 6238, -3934), (6110,
    -2591, -3262), (-4130, -3010,
    -5345)), 3, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0096 : BasePool := (.node gPool3p29_pool29_part_0094
    gPool3p29_pool29_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0097 : BasePool := (.leaf ⟨((-895, 6250, -3850), (3430,
    -3073, -5786), (-6490,
    -2486, -2527)), 3, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0098 : BasePool := (.leaf ⟨((145, 7250, 1450), (-7390,
    97,
    254), (230, -1454,
    7247)), 3, 6, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0099 : BasePool := (.node gPool3p29_pool29_part_0097
    gPool3p29_pool29_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0100 : BasePool := (.node gPool3p29_pool29_part_0096
    gPool3p29_pool29_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0101 : BasePool := (.leaf ⟨((-1025, 6986, -2198), (6230,
    -335, -3970),
    (-3850, -2402, -5839)), 3, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0102 : BasePool := (.leaf ⟨((2465, -4118, -5626), (-170,
    -6001, 4318),
    (-6970, -1310, -2095)), 3, 6, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0103 : BasePool := (.node gPool3p29_pool29_part_0101
    gPool3p29_pool29_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0104 : BasePool := (.leaf ⟨((-5105, -4990, -1930), (5122,
    -5329,
    230), (-1546, -1178, 7135)), 4, 1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0105 : BasePool := (.leaf ⟨((-5951, -418, 4370), (4370,
    -1265, 5830),
    (418, 7274, 1265)), 4, 1, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0106 : BasePool := (.node gPool3p29_pool29_part_0104
    gPool3p29_pool29_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0107 : BasePool := (.node gPool3p29_pool29_part_0103
    gPool3p29_pool29_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0108 : BasePool := (.node gPool3p29_pool29_part_0100
    gPool3p29_pool29_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0109 : BasePool := (.leaf ⟨((6545, 1870, 2890),
    (-3374, 2255, 6182), (682, -6790, 2849)), 4, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0110 : BasePool := (.leaf ⟨((-1919, 3470, 6242), (-7058,
    65, -2206), (-1090, -6530, 3295)), 4, 3, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0111 : BasePool := (.node gPool3p29_pool29_part_0109
    gPool3p29_pool29_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0112 : BasePool := (.leaf ⟨((5633, 106, -4790), (4394,
    2833, 5230), (1910, -6830, 2095)), 4, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0113 : BasePool := (.leaf ⟨((1777, -4786, -5350), (-6914,
    -2623,
    50), (-1930, 4990, -5105)), 4, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0114 : BasePool := (.node gPool3p29_pool29_part_0112
    gPool3p29_pool29_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0115 : BasePool := (.node gPool3p29_pool29_part_0111
    gPool3p29_pool29_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0116 : BasePool := (.leaf ⟨((-2815, 4006, 5542),
    (5770, -1825, 4250), (3670, 5942, -2431)), 4, 6, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0117 : BasePool := (.leaf ⟨((-2095, -6362, -3134),
    (-1910, -2641, 6638), (-6830, 2690, -895)), 4, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0118 : BasePool := (.node gPool3p29_pool29_part_0116
    gPool3p29_pool29_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0119 : BasePool := (.leaf ⟨((1105, -6970,
    -2210), (4522, -1105, 5746), (-5746, -2210, 4097)), 3, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0120 : BasePool := (.leaf ⟨((-1745, 6770,
    -2410), (4730, -785, -5630), (-5410, -2870, -4145)), 4, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0121 : BasePool := (.node gPool3p29_pool29_part_0119
    gPool3p29_pool29_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0122 : BasePool := (.node gPool3p29_pool29_part_0118
    gPool3p29_pool29_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0123 : BasePool := (.node gPool3p29_pool29_part_0115
    gPool3p29_pool29_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0124 : BasePool := (.node gPool3p29_pool29_part_0108
    gPool3p29_pool29_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0125 : BasePool := (.node gPool3p29_pool29_part_0093
    gPool3p29_pool29_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0126 : BasePool := (.node gPool3p29_pool29_part_0062
    gPool3p29_pool29_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0127 : BasePool := (.leaf ⟨((145, -6250, 3950), (-7250,
    -895, -1150), (1450, -3850, -6145)),
    4, 0, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0128 : BasePool := (.leaf ⟨((7055, 1462, -1666), (-170,
    -5185, -5270), (-2210, 5066, -4913)), 3, 6,
    0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0129 : BasePool := (.node gPool3p29_pool29_part_0127
    gPool3p29_pool29_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0130 : BasePool := (.leaf ⟨((-1855, -6910, 1870), (-5510,
    145, -4930), (4570, -2630, -5185)), 2,
    0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0131 : BasePool := (.leaf ⟨((1615, -2330, 6830), (1870,
    6895, 1910), (-6970, 1310, 2095)), 2, 0, 18,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0132 : BasePool := (.node gPool3p29_pool29_part_0130
    gPool3p29_pool29_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0133 : BasePool := (.node gPool3p29_pool29_part_0129
    gPool3p29_pool29_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0134 : BasePool := (.leaf ⟨((5355, -2160, 4620), (-4896,
    -4053, 3780), (1428, -5796, -4365)),
    0, 1, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0135 : BasePool := (.leaf ⟨((765, 720, 7320), (-2448,
    -6915,
    936), (6936, -2520, -477)), 0, 2, 17,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0136 : BasePool := (.node gPool3p29_pool29_part_0134
    gPool3p29_pool29_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0137 : BasePool := (.leaf ⟨((-6645, -1080, 3060), (-2088,
    -3915, -5916), (2484, -6180, 3213)), 0, 3,
    4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0138 : BasePool := (.leaf ⟨((-1077, 7236, -1080), (3780,
    1485, 6180), (6264, 348, -3915)), 0, 4, 11,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0139 : BasePool := (.node gPool3p29_pool29_part_0137
    gPool3p29_pool29_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0140 : BasePool := (.node gPool3p29_pool29_part_0136
    gPool3p29_pool29_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0141 : BasePool := (.node gPool3p29_pool29_part_0133
    gPool3p29_pool29_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0142 : BasePool := (.leaf ⟨((1841, -2870, -6562), (7162,
    785, 1666), (50, -6770,
    2975)), 3, 2, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0143 : BasePool := (.leaf ⟨((-4927, 3514, -4250), (4186,
    -1327, -5950), (-3590, -6370,
    -1105)), 4, 1, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0144 : BasePool := (.node gPool3p29_pool29_part_0142
    gPool3p29_pool29_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0145 : BasePool := (.leaf ⟨((-2689, -1610, -6698),
    (-1798,
    7105, -986), (6650,
    1270, -2975)), 4, 3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0146 : BasePool := (.leaf ⟨((6767, -1406, -2630), (2606,
    -383, 6910), (-1450, -7250,
    145)), 4, 4, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0147 : BasePool := (.node gPool3p29_pool29_part_0145
    gPool3p29_pool29_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0148 : BasePool := (.node gPool3p29_pool29_part_0144
    gPool3p29_pool29_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0149 : BasePool := (.leaf ⟨((-3103, 6554, 1450), (-754,
    1247, -7250),
    (-6670, -3190, 145)), 2, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0150 : BasePool := (.leaf ⟨((-4255, 4510, 4030), (1610,
    -3905, 6070), (5830,
    4370, 1265)), 4, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0151 : BasePool := (.node gPool3p29_pool29_part_0149
    gPool3p29_pool29_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0152 : BasePool := (.leaf ⟨((-1615, -4930, -5270), (5678,
    2465, -4046),
    (4454, -4930, 3247)), 2, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0153 : BasePool := (.leaf ⟨((-145, 3190, -6670), (7390,
    -145, -230), (-230,
    -6670, -3185)), 3, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0154 : BasePool := (.node gPool3p29_pool29_part_0152
    gPool3p29_pool29_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0155 : BasePool := (.node gPool3p29_pool29_part_0151
    gPool3p29_pool29_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0156 : BasePool := (.node gPool3p29_pool29_part_0148
    gPool3p29_pool29_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0157 : BasePool := (.node gPool3p29_pool29_part_0141
    gPool3p29_pool29_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0158 : BasePool := (.leaf ⟨((-4275, 4020, -4500),
    (-1980, 4275, 5700), (5700, 4500, -1395)), 0, 0, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0159 : BasePool := (.leaf ⟨((-1055, 6070, -4090),
    (4930, -2465, -4930), (-5410, -3430, -3695)), 2, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0160 : BasePool := (.node gPool3p29_pool29_part_0158
    gPool3p29_pool29_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0161 : BasePool := (.leaf ⟨((3295, -4570,
    4790), (-370, 5215, 5230), (-6610, -2570, 2095)), 4, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0162 : BasePool := (.leaf ⟨((1073, 7250, -986),
    (-7310, 1105, 170), (314, 950, 7327)), 2, 2, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0163 : BasePool := (.node gPool3p29_pool29_part_0161
    gPool3p29_pool29_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0164 : BasePool := (.node gPool3p29_pool29_part_0160
    gPool3p29_pool29_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0165 : BasePool := (.leaf ⟨((4369, 4558,
    -3850), (-5950, 2975, -3230), (-442, 5006, 5425)), 2, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0166 : BasePool := (.leaf ⟨((-5455, -3890,
    -3130), (-3470, 6287, -1766), (3590, 166, -6463)), 3, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0167 : BasePool := (.node gPool3p29_pool29_part_0165
    gPool3p29_pool29_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0168 : BasePool := (.leaf ⟨((-1105,
    -170, 7310), (-6550, -3263, -1066), (3250, -6634, 337)), 3, 6, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0169 : BasePool := (.leaf ⟨((4913, -5066,
    -2210), (-3866, -5263, 3470), (-3950, -1150, -6145)), 4, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0170 : BasePool := (.node gPool3p29_pool29_part_0168
    gPool3p29_pool29_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0171 : BasePool := (.node gPool3p29_pool29_part_0167
    gPool3p29_pool29_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0172 : BasePool := (.node gPool3p29_pool29_part_0164
    gPool3p29_pool29_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0173 : BasePool := (.leaf ⟨((5263, -1150, 5066), (3470,
    6145, -2210), (-3866, 3950, 4913)), 4, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0174 : BasePool := (.leaf ⟨((-3103, 6670, 754), (3470,
    2305,
    -6110), (-5746, -2210, -4097)), 4, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0175 : BasePool := (.node gPool3p29_pool29_part_0173
    gPool3p29_pool29_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0176 : BasePool := (.leaf ⟨((-5455, -4094, -2858),
    (-3470,
    65, 6530), (-3590, 6158, -1969)), 4, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0177 : BasePool := (.leaf ⟨((7055, -1190, 1870), (-890,
    4193, 6026), (-2030, -5974, 3857)), 4, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0178 : BasePool := (.node gPool3p29_pool29_part_0176
    gPool3p29_pool29_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0179 : BasePool := (.node gPool3p29_pool29_part_0175
    gPool3p29_pool29_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0180 : BasePool := (.leaf ⟨((3905, -6278, 154), (790,
    671,
    7322), (-6230, -3850, 1025)), 4, 6, 11,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0181 : BasePool := (.leaf ⟨((3555, 4080, -5040), (-5040,
    5355, 780), (4080, 3060, 5355)), 0, 0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0182 : BasePool := (.node gPool3p29_pool29_part_0180
    gPool3p29_pool29_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0183 : BasePool := (.leaf ⟨((-4145, 2870, -5410), (5630,
    -785, -4730), (-2410, -6770, -1745)), 4, 0, 13,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0184 : BasePool := (.leaf ⟨((-145, 6670, -3190), (-1450,
    3103, 6554), (7250, 754, 1247)), 3, 5, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0185 : BasePool := (.node gPool3p29_pool29_part_0183
    gPool3p29_pool29_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0186 : BasePool := (.node gPool3p29_pool29_part_0182
    gPool3p29_pool29_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0187 : BasePool := (.node gPool3p29_pool29_part_0179
    gPool3p29_pool29_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0188 : BasePool := (.node gPool3p29_pool29_part_0172
    gPool3p29_pool29_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0189 : BasePool := (.node gPool3p29_pool29_part_0157
    gPool3p29_pool29_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0190 : BasePool := (.leaf ⟨((-1105, 5746, -4522), (-2210,
    4097, 5746), (6970,
    2210, 1105)), 3, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0191 : BasePool := (.leaf ⟨((-1105, 6970, 2210), (-4250,
    -2431, 5542), (5950, -442,
    4369)), 3, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0192 : BasePool := (.node gPool3p29_pool29_part_0190
    gPool3p29_pool29_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0193 : BasePool := (.leaf ⟨((3555, -4080, 5040), (5040,
    5355, 780), (-4080, 3060,
    5355)), 0, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0194 : BasePool := (.leaf ⟨((-1025, -6230, -3850), (5950,
    -2975, 3230), (-4270, -2650,
    5425)), 2, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0195 : BasePool := (.node gPool3p29_pool29_part_0193
    gPool3p29_pool29_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0196 : BasePool := (.node gPool3p29_pool29_part_0192
    gPool3p29_pool29_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0197 : BasePool := (.leaf ⟨((4255, 2210, -5630), (-1190,
    7055, 1870), (5930,
    -170, 4415)), 3, 0, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0198 : BasePool := (.leaf ⟨((-3905, -4930, -3890), (6230,
    -2465, -3130), (790, -4930,
    5455)), 3, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0199 : BasePool := (.node gPool3p29_pool29_part_0197
    gPool3p29_pool29_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0200 : BasePool := (.leaf ⟨((-765, -4080, -6120), (7344,
    -765, -408), (-408, -6120,
    4131)), 0, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0201 : BasePool := (.leaf ⟨((1615, 6970, -1870), (1258,
    1615, 7106), (7106, -1870, -833)),
    2, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0202 : BasePool := (.node gPool3p29_pool29_part_0200
    gPool3p29_pool29_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0203 : BasePool := (.node gPool3p29_pool29_part_0199
    gPool3p29_pool29_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0204 : BasePool := (.node gPool3p29_pool29_part_0196
    gPool3p29_pool29_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0205 : BasePool := (.leaf ⟨((-3775, -4250, 4730), (-3730,
    -2975, -5650),
    (5150, -5270, -625)), 3, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0206 : BasePool := (.leaf ⟨((2095, -6970, 1310), (6830,
    1615, -2330), (1910,
    1870, 6895)), 4, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0207 : BasePool := (.node gPool3p29_pool29_part_0205
    gPool3p29_pool29_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0208 : BasePool := (.leaf ⟨((145, -4930, 5510), (7030,
    -1615, -1630), (2290,
    5270, 4655)), 4, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0209 : BasePool := (.leaf ⟨((-3775, -4250, -4730),
    (-3730,
    -2975, 5650), (-5150, 5270,
    -625)), 4, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0210 : BasePool := (.node gPool3p29_pool29_part_0208
    gPool3p29_pool29_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0211 : BasePool := (.node gPool3p29_pool29_part_0207
    gPool3p29_pool29_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0212 : BasePool := (.leaf ⟨((2465, -170, 6970), (-2030,
    7055, 890), (-6670,
    -2210, 2305)), 4, 0, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0213 : BasePool := (.leaf ⟨((3745, -4990, -3970), (-3590,
    -5455, 3470), (-5270, 170,
    -5185)), 4, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0214 : BasePool := (.node gPool3p29_pool29_part_0212
    gPool3p29_pool29_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0215 : BasePool := (.leaf ⟨((2421, -6840, 1428), (6120,
    2805, 3060), (-3372, 180,
    6579)), 0, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0216 : BasePool := (.leaf ⟨((-3915, -6180, -1080), (5916,
    -3213, -3060), (2088, -2484,
    6645)), 0, 4, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0217 : BasePool := (.node gPool3p29_pool29_part_0215
    gPool3p29_pool29_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0218 : BasePool := (.node gPool3p29_pool29_part_0214
    gPool3p29_pool29_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0219 : BasePool := (.node gPool3p29_pool29_part_0211
    gPool3p29_pool29_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0220 : BasePool := (.node gPool3p29_pool29_part_0204
    gPool3p29_pool29_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0221 : BasePool := (.leaf ⟨((-3075, 6264, -2448), (1800,
    -1827, -6936), (-6480, -3480, -765)), 0, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0222 : BasePool := (.leaf ⟨((-4275, 5748, -1836), (4020,
    1035,
    -6120), (-4500, -4536, -3723)), 0, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0223 : BasePool := (.node gPool3p29_pool29_part_0221
    gPool3p29_pool29_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0224 : BasePool := (.leaf ⟨((6435, -3432, 1224), (3480,
    6525, 0), (-1080, 576, 7293)), 0, 5, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0225 : BasePool := (.leaf ⟨((5355, 5040, -780), (-4080,
    3555,
    -5040), (-3060, 4080, 5355)), 0, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0226 : BasePool := (.node gPool3p29_pool29_part_0224
    gPool3p29_pool29_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0227 : BasePool := (.node gPool3p29_pool29_part_0223
    gPool3p29_pool29_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0228 : BasePool := (.leaf ⟨((2805, 3960, -5580),
    (-6120, -1245, -3960), (-3060, 6120, 2805)), 0, 0, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0229 : BasePool := (.leaf ⟨((5215, -3230, 4130),
    (-1670, -6545, -3010), (4970, 1190, -5345)), 2, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0230 : BasePool := (.node gPool3p29_pool29_part_0228
    gPool3p29_pool29_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0231 : BasePool := (.leaf ⟨((-2465, 6070,
    -3430), (4930, -1055, -5410), (-4930, -4090, -3695)), 2, 0, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0232 : BasePool := (.leaf ⟨((-6655, 3190,
    470), (-590, -145, -7370), (-3170, -6670, 385)), 3, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0233 : BasePool := (.node gPool3p29_pool29_part_0231
    gPool3p29_pool29_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0234 : BasePool := (.node gPool3p29_pool29_part_0230
    gPool3p29_pool29_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0235 : BasePool := (.node gPool3p29_pool29_part_0227
    gPool3p29_pool29_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0236 : BasePool := (.leaf ⟨((4053, -4896, 3780), (-2160,
    -5355, -4620), (5796, 1428, -4365)), 0, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0237 : BasePool := (.leaf ⟨((-4437, 2784, 5220), (4080,
    6165, 180), (-4284, 2988, -5235)), 0, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0238 : BasePool := (.node gPool3p29_pool29_part_0236
    gPool3p29_pool29_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0239 : BasePool := (.leaf ⟨((-3915, 3480, 5220), (-2568,
    4725, -5076), (-5724, -4500, -1293)), 0, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0240 : BasePool := (.leaf ⟨((2325, 0, -7020), (5616,
    4437,
    1860), (4212, -5916, 1395)), 0, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0241 : BasePool := (.node gPool3p29_pool29_part_0239
    gPool3p29_pool29_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0242 : BasePool := (.node gPool3p29_pool29_part_0238
    gPool3p29_pool29_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0243 : BasePool := (.leaf ⟨((-2805, 6840, 180), (1224,
    693,
    -7260), (-6732, -2724, -1395)), 0, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0244 : BasePool := (.leaf ⟨((1035, 5964, -4248), (-4020,
    -3123, -5364), (-6120, 3060, 2805)), 0, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0245 : BasePool := (.node gPool3p29_pool29_part_0243
    gPool3p29_pool29_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0246 : BasePool := (.leaf ⟨((1395, -5916, -4212), (-1860,
    -4437, 5616), (-7020, 0, -2325)), 0, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0247 : BasePool := (.leaf ⟨((-5835, 4284, -1512), (3780,
    3213, -5484), (-2520, -5100, -4725)), 0, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0248 : BasePool := (.node gPool3p29_pool29_part_0246
    gPool3p29_pool29_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0249 : BasePool := (.node gPool3p29_pool29_part_0245
    gPool3p29_pool29_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0250 : BasePool := (.node gPool3p29_pool29_part_0242
    gPool3p29_pool29_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0251 : BasePool := (.node gPool3p29_pool29_part_0235
    gPool3p29_pool29_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0252 : BasePool := (.node gPool3p29_pool29_part_0220
    gPool3p29_pool29_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0253 : BasePool := (.node gPool3p29_pool29_part_0189
    gPool3p29_pool29_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0254 : BasePool := (.node gPool3p29_pool29_part_0126
    gPool3p29_pool29_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0255 : BasePool := (.leaf ⟨((-2595, 6840, 1080), (1080,
    1539,
    -7152), (-6840, -2352, -1539)), 0, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0256 : BasePool := (.leaf ⟨((-2595, -6840, -1080),
    (-1080,
    1539,
    -7152), (6840, -2352, -1539)), 0, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0257 : BasePool := (.node gPool3p29_pool29_part_0255
    gPool3p29_pool29_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0258 : BasePool := (.leaf ⟨((4433, 3590, -4706), (-1210,
    6305, 3670), (5794, -1430, 4367)), 2, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0259 : BasePool := (.leaf ⟨((-5455, -4930, 790), (-1234,
    2465,
    6862), (-4838, 4930, -2641)), 2, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0260 : BasePool := (.node gPool3p29_pool29_part_0258
    gPool3p29_pool29_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0261 : BasePool := (.node gPool3p29_pool29_part_0257
    gPool3p29_pool29_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0262 : BasePool := (.leaf ⟨((959, 6170, -3962),
    (-4838, 3535, 4334), (5510, 2030, 4495)), 2, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0263 : BasePool := (.leaf ⟨((-6593, 2074, 2630), (2326,
    -1343, 6890), (2410, 6970, 545)), 2, 4, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0264 : BasePool := (.node gPool3p29_pool29_part_0262
    gPool3p29_pool29_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0265 : BasePool := (.leaf ⟨((145, 3190, -6670), (-5542,
    -4369, -2210), (-4894, 5042, 2305)), 2, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0266 : BasePool := (.leaf ⟨((-1855, 6962, 1666), (-6910,
    -2191, 1462), (1870, -1190, 7055)), 2, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0267 : BasePool := (.node gPool3p29_pool29_part_0265
    gPool3p29_pool29_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0268 : BasePool := (.node gPool3p29_pool29_part_0264
    gPool3p29_pool29_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0269 : BasePool := (.node gPool3p29_pool29_part_0261
    gPool3p29_pool29_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0270 : BasePool := (.leaf ⟨((-5345,
    4438, 2534), (-5110, -4591, -2738), (-70, -3730, 6385)), 2, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0271 : BasePool := (.leaf ⟨((3425, 6554,
    22), (230, -145, 7390), (6550, -3422, -271)), 2, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0272 : BasePool := (.node gPool3p29_pool29_part_0270
    gPool3p29_pool29_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0273 : BasePool := (.leaf ⟨((-5185, 5258,
    394), (170, 719, -7358), (-5270, -5150, -625)), 2, 5, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0274 : BasePool := (.leaf ⟨((-385, -6178, -4046),
    (3170, 3521, -5678), (6670, -2030, 2465)), 2, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0275 : BasePool := (.node gPool3p29_pool29_part_0273
    gPool3p29_pool29_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0276 : BasePool := (.node gPool3p29_pool29_part_0272
    gPool3p29_pool29_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0277 : BasePool := (.leaf ⟨((-2735,
    6826, 782), (-5770, -1825, -4250), (-3730, -2182, 6001)), 2, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0278 : BasePool := (.leaf ⟨((3377, 3430,
    -5614), (-6230, 3695, -1490), (2114, 5410, 4577)), 3, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0279 : BasePool := (.node gPool3p29_pool29_part_0277
    gPool3p29_pool29_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0280 : BasePool := (.leaf ⟨((-2575,
    5230, 4550), (2114, 5215, -4798), (-6602, -370, -3311)), 3, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0281 : BasePool := (.leaf ⟨((-1, -7310,
    1118), (1118, 1105, 7226), (-7310, 170, 1105)), 3, 3, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0282 : BasePool := (.node gPool3p29_pool29_part_0280
    gPool3p29_pool29_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0283 : BasePool := (.node gPool3p29_pool29_part_0279
    gPool3p29_pool29_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0284 : BasePool := (.node gPool3p29_pool29_part_0276
    gPool3p29_pool29_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0285 : BasePool := (.node gPool3p29_pool29_part_0269
    gPool3p29_pool29_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0286 : BasePool := (.leaf ⟨((-3521, 5678, -3170), (2030,
    -2465, -6670), (-6178, -4046, -385)), 3, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0287 : BasePool := (.leaf ⟨((497, -4046, 6170), (6446,
    3247,
    1610), (-3590, 5270, 3745)), 3, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0288 : BasePool := (.node gPool3p29_pool29_part_0286
    gPool3p29_pool29_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0289 : BasePool := (.leaf ⟨((2815, 2414, -6398), (-6530,
    -1105, -3290), (-2030, 6902, 1711)), 3, 5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0290 : BasePool := (.leaf ⟨((2785, -6802, 814), (6830,
    2689,
    -898), (530, 1090, 7295)), 3, 5, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0291 : BasePool := (.node gPool3p29_pool29_part_0289
    gPool3p29_pool29_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0292 : BasePool := (.node gPool3p29_pool29_part_0288
    gPool3p29_pool29_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0293 : BasePool := (.leaf ⟨((3425, -6554, -22), (-230,
    -145,
    7390), (-6550, -3422, -271)), 3, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0294 : BasePool := (.leaf ⟨((-3295, 6610, -370), (-6530,
    -3313, -1034), (-1090, -134, 7313)), 3, 5, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0295 : BasePool := (.node gPool3p29_pool29_part_0293
    gPool3p29_pool29_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0296 : BasePool := (.leaf ⟨((-2975, 5858, 3394), (-5950,
    -4031, 1742), (3230, -2030, 6335)), 3, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0297 : BasePool := (.leaf ⟨((65, -7058, -2206), (3470,
    -1919, 6242), (-6530, -1090, 3295)), 3, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0298 : BasePool := (.node gPool3p29_pool29_part_0296
    gPool3p29_pool29_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0299 : BasePool := (.node gPool3p29_pool29_part_0295
    gPool3p29_pool29_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0300 : BasePool := (.node gPool3p29_pool29_part_0292
    gPool3p29_pool29_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0301 : BasePool := (.leaf ⟨((-5455, -2858, 4094), (-3590,
    -1969, -6158), (3470, -6530, 65)),
    3, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0302 : BasePool := (.leaf ⟨((2015, -4718, -5326), (3170,
    5551, -3718), (6370, -1270, 3535)), 3, 6,
    14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0303 : BasePool := (.node gPool3p29_pool29_part_0301
    gPool3p29_pool29_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0304 : BasePool := (.leaf ⟨((-2465, 5474, 4318), (2030,
    4945, -5110), (-6670, -518, -3151)), 3,
    6, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0305 : BasePool := (.leaf ⟨((6545, -290, -3430), (1870,
    -5887, 4066), (-2890, -4466, -5137)), 3, 6,
    17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0306 : BasePool := (.node gPool3p29_pool29_part_0304
    gPool3p29_pool29_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0307 : BasePool := (.node gPool3p29_pool29_part_0303
    gPool3p29_pool29_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0308 : BasePool := (.leaf ⟨((-5425, -3230, 3850), (-1826,
    6545, 2918), (-4682, 1190,
    -5599)), 4, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0309 : BasePool := (.leaf ⟨((4769, -5570, 958), (-142,
    1135,
    7306), (-5650, -4730, 625)),
    4, 3, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0310 : BasePool := (.node gPool3p29_pool29_part_0308
    gPool3p29_pool29_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0311 : BasePool := (.leaf ⟨((-2849, 6530, 1982), (-6818,
    -2815, -526), (290, -2030, 7105)),
    4, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0312 : BasePool := (.leaf ⟨((2849, -6182, 2890), (-6790,
    -2255, 1870), (-682, -3374, -6545)), 4,
    4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0313 : BasePool := (.node gPool3p29_pool29_part_0311
    gPool3p29_pool29_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0314 : BasePool := (.node gPool3p29_pool29_part_0310
    gPool3p29_pool29_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0315 : BasePool := (.node gPool3p29_pool29_part_0307
    gPool3p29_pool29_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0316 : BasePool := (.node gPool3p29_pool29_part_0300
    gPool3p29_pool29_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0317 : BasePool := (.node gPool3p29_pool29_part_0285
    gPool3p29_pool29_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0318 : BasePool := (.leaf ⟨((-625, 5650, -4730), (-7282,
    -1199, -470), (-1126, 4618, 5665)), 4, 4, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0319 : BasePool := (.leaf ⟨((-5839, -2198, 3970), (-3850,
    -1025, -6230), (2402, -6986, -335)), 4, 4, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0320 : BasePool := (.node gPool3p29_pool29_part_0318
    gPool3p29_pool29_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0321 : BasePool := (.leaf ⟨((-847, 7246, 1210),
    (7346, 847, 70), (-70, 1210, -7295)), 4, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0322 : BasePool := (.leaf ⟨((4495, -4522, 3746), (-5510,
    -4879, 722), (2030, -3230, -6335)), 4, 6, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0323 : BasePool := (.node gPool3p29_pool29_part_0321
    gPool3p29_pool29_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0324 : BasePool := (.node gPool3p29_pool29_part_0320
    gPool3p29_pool29_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0325 : BasePool := (.leaf ⟨((4255, 5630, 2210),
    (4510, -1153, -5746), (-4030, 4654, -4097)), 4, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0326 : BasePool := (.leaf ⟨((2735, 3470, -5930),
    (5770, 2305, 4010), (3730, -6110, -1855)), 2, 0, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0327 : BasePool := (.node gPool3p29_pool29_part_0325
    gPool3p29_pool29_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0328 : BasePool := (.leaf ⟨((-625, -5270, 5150),
    (-5650, -2975, -3730), (4730, -4250, -3775)), 3, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0329 : BasePool := (.leaf ⟨((1105, 170, 7310), (-5230,
    5185, 670), (-5110, -5270, 895)), 4, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0330 : BasePool := (.node gPool3p29_pool29_part_0328
    gPool3p29_pool29_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0331 : BasePool := (.node gPool3p29_pool29_part_0327
    gPool3p29_pool29_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0332 : BasePool := (.node gPool3p29_pool29_part_0324
    gPool3p29_pool29_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0333 : BasePool := (.leaf ⟨((1265, 5830,
    -4370), (4030, -4255, -4510), (-6070, -1610, -3905)), 4, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0334 : BasePool := (.leaf ⟨((3745, 290,
    -6370), (-1610, -7105, -1270), (-6170, 2030, -3535)), 4, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0335 : BasePool := (.node gPool3p29_pool29_part_0333
    gPool3p29_pool29_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0336 : BasePool := (.leaf ⟨((-6165,
    4080, -180), (2784, 4437, 5220), (2988, 4284, -5235)), 0, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0337 : BasePool := (.leaf ⟨((3213, 6180,
    -2484), (5916, -3915, -2088), (-3060, -1080, -6645)), 0, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0338 : BasePool := (.node gPool3p29_pool29_part_0336
    gPool3p29_pool29_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0339 : BasePool := (.node gPool3p29_pool29_part_0335
    gPool3p29_pool29_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0340 : BasePool := (.leaf ⟨((2589, 2448, 6480), (-4752,
    5661, -240), (-5040, -4080, 3555)), 0, 4, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0341 : BasePool := (.leaf ⟨((-3089, -530, 6698), (6302,
    -2785, 2686), (2330, 6830, 1615)), 2, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0342 : BasePool := (.node gPool3p29_pool29_part_0340
    gPool3p29_pool29_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0343 : BasePool := (.leaf ⟨((-2095, -170, -7090), (2074,
    7055, -782), (6782, -2210, -1951)), 3, 3, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0344 : BasePool := (.leaf ⟨((1729, -4522, 5590), (7190,
    1105, -1330), (-22, 5746, 4655)), 3, 4, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0345 : BasePool := (.node gPool3p29_pool29_part_0343
    gPool3p29_pool29_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0346 : BasePool := (.node gPool3p29_pool29_part_0342
    gPool3p29_pool29_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0347 : BasePool := (.node gPool3p29_pool29_part_0339
    gPool3p29_pool29_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0348 : BasePool := (.node gPool3p29_pool29_part_0332
    gPool3p29_pool29_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0349 : BasePool := (.leaf ⟨((7265, -1370, -170), (842,
    5119,
    -5270), (1094, 5158, 5185)), 4,
    4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0350 : BasePool := (.leaf ⟨((-4495, 2590, -5270), (-2030,
    -6913, -1666), (-5510, 434, 4913)), 4, 6, 4,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0351 : BasePool := (.node gPool3p29_pool29_part_0349
    gPool3p29_pool29_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0352 : BasePool := (.leaf ⟨((-2465, 6902, -986), (6970,
    2465, -170), (170, -986, -7327)), 3, 6, 0,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0353 : BasePool := (.leaf ⟨((1245, 6120, -3960), (2520,
    -4131, -5592), (-6840, -408, -2781)), 0, 6, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0354 : BasePool := (.node gPool3p29_pool29_part_0352
    gPool3p29_pool29_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0355 : BasePool := (.node gPool3p29_pool29_part_0351
    gPool3p29_pool29_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0356 : BasePool := (.leaf ⟨((-7105, -1798, -986), (290,
    2639, -6902), (2030, -6670, -2465)), 2, 6,
    4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0357 : BasePool := (.leaf ⟨((-6165, -180, 4080), (4020,
    1035, 6120), (-720, 7320, -765)), 0, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0358 : BasePool := (.node gPool3p29_pool29_part_0356
    gPool3p29_pool29_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0359 : BasePool := (.leaf ⟨((-145, -6670, 3190), (1450,
    3103, 6554), (-7250, 754, 1247)), 2, 5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0360 : BasePool := (.leaf ⟨((-1105, -7250, 950), (-4250,
    -145, -6050), (5950, -1450, -4145)), 3, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0361 : BasePool := (.node gPool3p29_pool29_part_0359
    gPool3p29_pool29_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0362 : BasePool := (.node gPool3p29_pool29_part_0358
    gPool3p29_pool29_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0363 : BasePool := (.node gPool3p29_pool29_part_0355
    gPool3p29_pool29_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0364 : BasePool := (.leaf ⟨((-2465, -986, 6902), (-6970,
    527, -2414), (-170, -7310, -1105)),
    2, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0365 : BasePool := (.leaf ⟨((-5931, -4080, -1692), (2400,
    -5355, 4500), (-3708, 3060, 5619)), 0, 3,
    3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0366 : BasePool := (.node gPool3p29_pool29_part_0364
    gPool3p29_pool29_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0367 : BasePool := (.leaf ⟨((-405, -3060, 6720), (1836,
    6477, 3060), (-7152, 1836, 405)), 0, 4,
    2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0368 : BasePool := (.leaf ⟨((-4437, -2784, -5220),
    (-4080,
    6165, 180), (4284, 2988, -5235)), 0, 4, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0369 : BasePool := (.node gPool3p29_pool29_part_0367
    gPool3p29_pool29_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0370 : BasePool := (.node gPool3p29_pool29_part_0366
    gPool3p29_pool29_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0371 : BasePool := (.leaf ⟨((-2595, -3240, -6120), (6120,
    -4131, -408), (-3240, -5208,
    4131)), 0, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0372 : BasePool := (.leaf ⟨((-1995, -6012, -3816), (1980,
    -4275, 5700), (-6840, 516,
    2763)), 0, 5, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0373 : BasePool := (.node gPool3p29_pool29_part_0371
    gPool3p29_pool29_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0374 : BasePool := (.leaf ⟨((405, 6720, -3060), (240,
    3051,
    6732), (7380, -468,
    -51)), 0, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0375 : BasePool := (.leaf ⟨((-1457, -7250, 26), (590,
    -145,
    -7370), (7226, -1450, 607)), 2,
    3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0376 : BasePool := (.node gPool3p29_pool29_part_0374
    gPool3p29_pool29_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0377 : BasePool := (.node gPool3p29_pool29_part_0373
    gPool3p29_pool29_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0378 : BasePool := (.node gPool3p29_pool29_part_0370
    gPool3p29_pool29_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0379 : BasePool := (.node gPool3p29_pool29_part_0363
    gPool3p29_pool29_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0380 : BasePool := (.node gPool3p29_pool29_part_0348
    gPool3p29_pool29_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0381 : BasePool := (.node gPool3p29_pool29_part_0317
    gPool3p29_pool29_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0382 : BasePool := (.leaf ⟨((-2975, -5858, -3394),
    (5950, -4031, 1742), (-3230, -2030, 6335)), 2, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0383 : BasePool := (.leaf ⟨((-3679, -4550, -4522),
    (-3878, -2575, 5746), (-5110, 5230, -1105)), 3, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0384 : BasePool := (.node gPool3p29_pool29_part_0382
    gPool3p29_pool29_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0385 : BasePool := (.leaf ⟨((1727, -7190, 86),
    (-4090, -1055, -6070), (5914, 1370, -4223)), 3, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0386 : BasePool := (.leaf ⟨((5263, 5066, 1150), (3866,
    -4913, 3950), (3470, -2210, -6145)), 3, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0387 : BasePool := (.node gPool3p29_pool29_part_0385
    gPool3p29_pool29_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0388 : BasePool := (.node gPool3p29_pool29_part_0384
    gPool3p29_pool29_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0389 : BasePool := (.leaf ⟨((-2975, -6154,
    -2822), (6230, -3695, 1490), (-2650, -1778, 6671)), 3, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0390 : BasePool := (.leaf ⟨((-5185, -5258,
    -394), (-170, 719, -7358), (5270, -5150, -625)), 3, 5, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0391 : BasePool := (.node gPool3p29_pool29_part_0389
    gPool3p29_pool29_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0392 : BasePool := (.leaf ⟨((-385, 6178,
    4046), (-3170, 3521, -5678), (-6670, -2030, 2465)), 3, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0393 : BasePool := (.leaf ⟨((3775, -6238,
    1234), (5150, 3841, 3662), (-3730, -1010, 6305)), 3, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0394 : BasePool := (.node gPool3p29_pool29_part_0392
    gPool3p29_pool29_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0395 : BasePool := (.node gPool3p29_pool29_part_0391
    gPool3p29_pool29_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0396 : BasePool := (.node gPool3p29_pool29_part_0388
    gPool3p29_pool29_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0397 : BasePool := (.leaf ⟨((-1073, -986, 7250), (-4814,
    -5423, -1450), (5510, -4930, 145)), 2, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0398 : BasePool := (.leaf ⟨((-145, 1450, 7250), (-4930,
    -5423, 986), (5510, -4814, 1073)), 3, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0399 : BasePool := (.node gPool3p29_pool29_part_0397
    gPool3p29_pool29_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0400 : BasePool := (.leaf ⟨((-2465, 6554, -2378), (-4930,
    145, 5510), (4930, 3422, 4321)), 3, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0401 : BasePool := (.leaf ⟨((-527,
    -6970, -2414), (-986, 2465, -6902), (7310, -170, -1105)), 3, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0402 : BasePool := (.node gPool3p29_pool29_part_0400
    gPool3p29_pool29_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0403 : BasePool := (.node gPool3p29_pool29_part_0399
    gPool3p29_pool29_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0404 : BasePool := (.leaf ⟨((765, 1104, -7272), (4080,
    -6147, -504), (-6120, -3960, -1245)), 0, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0405 : BasePool := (.leaf ⟨((4495, 1090, -5770), (-5510,
    3295, -3670), (2030, 6530, 2815)), 2, 0, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0406 : BasePool := (.node gPool3p29_pool29_part_0404
    gPool3p29_pool29_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0407 : BasePool := (.leaf ⟨((-145, -4250, 6050), (-7250,
    -1105, -950), (1450, -5950, -4145)), 3, 0, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0408 : BasePool := (.leaf ⟨((6305, 3730, 1010), (3670,
    -6385, 670), (1210, -70, -7295)), 3, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0409 : BasePool := (.node gPool3p29_pool29_part_0407
    gPool3p29_pool29_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0410 : BasePool := (.node gPool3p29_pool29_part_0406
    gPool3p29_pool29_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0411 : BasePool := (.node gPool3p29_pool29_part_0403
    gPool3p29_pool29_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0412 : BasePool := (.node gPool3p29_pool29_part_0396
    gPool3p29_pool29_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0413 : BasePool := (.leaf ⟨((6435, 3480, 1080), (3432,
    -6525, 576), (1224, 0, -7293)), 0, 2,
    15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0414 : BasePool := (.leaf ⟨((-693, 1224, 7260), (6840,
    2805,
    180), (-2724, 6732, -1395)), 0, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0415 : BasePool := (.node gPool3p29_pool29_part_0413
    gPool3p29_pool29_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0416 : BasePool := (.leaf ⟨((5619, 3708, -3060), (1692,
    -5931, -4080), (-4500, 2400, -5355)), 0, 4, 4,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0417 : BasePool := (.leaf ⟨((4851, 132, -5580), (4668,
    -4149, 3960), (-3060, -6120, -2805)), 0, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0418 : BasePool := (.node gPool3p29_pool29_part_0416
    gPool3p29_pool29_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0419 : BasePool := (.node gPool3p29_pool29_part_0415
    gPool3p29_pool29_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0420 : BasePool := (.leaf ⟨((-1995, -6660, 2520), (6660,
    -819, 3108), (-2520, 3108, 6219)), 0, 5,
    8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0421 : BasePool := (.leaf ⟨((5355, 0, -5100), (-2160,
    6699,
    -2268), (4620, 3132, 4851)), 0, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0422 : BasePool := (.node gPool3p29_pool29_part_0420
    gPool3p29_pool29_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0423 : BasePool := (.leaf ⟨((1245, -6120, 3960), (-2520,
    -4131, -5592), (6840, -408, -2781)), 0, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0424 : BasePool := (.leaf ⟨((-799, -5950, 4318), (6818,
    1025, 2674), (-2750, 4270, 5375)), 2, 2, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0425 : BasePool := (.node gPool3p29_pool29_part_0423
    gPool3p29_pool29_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0426 : BasePool := (.node gPool3p29_pool29_part_0422
    gPool3p29_pool29_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0427 : BasePool := (.node gPool3p29_pool29_part_0419
    gPool3p29_pool29_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0428 : BasePool := (.leaf ⟨((3313, -5630, -3466), (-6050,
    -4145, 950), (-2666, 2410,
    -6463)), 2, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0429 : BasePool := (.leaf ⟨((959, -6170, 3962), (4838,
    3535,
    4334), (-5510, 2030, 4495)),
    3, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0430 : BasePool := (.node gPool3p29_pool29_part_0428
    gPool3p29_pool29_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0431 : BasePool := (.leaf ⟨((-5423, -3190, 3886), (4250,
    145, 6050), (-2686, 6670, 1727)),
    3, 2, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0432 : BasePool := (.leaf ⟨((1615, -1870, 6970), (-7106,
    833, 1870), (-1258, -7106, -1615)), 3, 4,
    0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0433 : BasePool := (.node gPool3p29_pool29_part_0431
    gPool3p29_pool29_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0434 : BasePool := (.node gPool3p29_pool29_part_0430
    gPool3p29_pool29_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0435 : BasePool := (.leaf ⟨((-1055, -5410, 4930), (-4090,
    -3695, -4930), (6070, -3430,
    -2465)), 3, 0, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0436 : BasePool := (.leaf ⟨((5355, -780, -5040), (3060,
    -5355, 4080), (-4080, -5040,
    -3555)), 0, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0437 : BasePool := (.node gPool3p29_pool29_part_0435
    gPool3p29_pool29_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0438 : BasePool := (.leaf ⟨((-6239, -2210, -3298),
    (-1870,
    7055, -1190), (3502,
    -170, -6511)), 2, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0439 : BasePool := (.leaf ⟨((-4895, -2050, -5150),
    (-1450,
    7105, -1450), (5350, 50,
    -5105)), 3, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0440 : BasePool := (.node gPool3p29_pool29_part_0438
    gPool3p29_pool29_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0441 : BasePool := (.node gPool3p29_pool29_part_0437
    gPool3p29_pool29_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0442 : BasePool := (.node gPool3p29_pool29_part_0434
    gPool3p29_pool29_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0443 : BasePool := (.node gPool3p29_pool29_part_0427
    gPool3p29_pool29_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0444 : BasePool := (.node gPool3p29_pool29_part_0412
    gPool3p29_pool29_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0445 : BasePool := (.leaf ⟨((-2465, -3430, 6070),
    (-4930, -3695, -4090), (4930, -5410, -1055)), 3, 0, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0446 : BasePool := (.leaf ⟨((175, 6650, -3230),
    (-3230, 2975, 5950), (6650, 1270, 2975)), 3, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0447 : BasePool := (.node gPool3p29_pool29_part_0445
    gPool3p29_pool29_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0448 : BasePool := (.leaf ⟨((335, -2270, -7030),
    (-6230, 3695, -1490), (3970, 5990, -1745)), 3, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0449 : BasePool := (.leaf ⟨((-1135, -4730, 5570),
    (-4270, -4145, -4390), (5930, -3890, -2095)), 3, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0450 : BasePool := (.node gPool3p29_pool29_part_0448
    gPool3p29_pool29_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0451 : BasePool := (.node gPool3p29_pool29_part_0447
    gPool3p29_pool29_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0452 : BasePool := (.leaf ⟨((2095,
    170, -7090), (-6670, -2465, -2030), (-2410, 6970, -545)), 4, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0453 : BasePool := (.leaf ⟨((-6579, 180,
    -3372), (-3060, 2805, 6120), (1428, 6840, -2421)), 0, 2, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0454 : BasePool := (.node gPool3p29_pool29_part_0452
    gPool3p29_pool29_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0455 : BasePool := (.leaf ⟨((-1131, 0,
    7308), (-5040, 5355, -780), (-5292, -5100, -819)), 0, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0456 : BasePool := (.leaf ⟨((-2465, 3430, -6070),
    (4930, -3695, -4090), (-4930, -5410, -1055)), 2, 0, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0457 : BasePool := (.node gPool3p29_pool29_part_0455
    gPool3p29_pool29_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0458 : BasePool := (.node gPool3p29_pool29_part_0454
    gPool3p29_pool29_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0459 : BasePool := (.node gPool3p29_pool29_part_0451
    gPool3p29_pool29_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0460 : BasePool := (.leaf ⟨((5215, 3230, -4130), (1670,
    -6545, -3010), (-4970, 1190, -5345)), 3, 0, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0461 : BasePool := (.leaf ⟨((6335, 3430, -1670), (3230,
    -6545, -1190), (-2030, 290, -7105)), 4, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0462 : BasePool := (.node gPool3p29_pool29_part_0460
    gPool3p29_pool29_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0463 : BasePool := (.leaf ⟨((819, 5292, -5100), (7308,
    -1131, 0), (-780, -5040, -5355)), 0, 1, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0464 : BasePool := (.leaf ⟨((-3837, 1584, -6120), (5040,
    -3555, -4080), (-3816, -6288, 765)), 0, 1, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0465 : BasePool := (.node gPool3p29_pool29_part_0463
    gPool3p29_pool29_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0466 : BasePool := (.node gPool3p29_pool29_part_0462
    gPool3p29_pool29_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0467 : BasePool := (.leaf ⟨((4851, -132, 5580), (-4668,
    -4149, 3960), (3060, -6120, -2805)), 0, 1, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0468 : BasePool := (.leaf ⟨((-483, 7056, 2160), (2160,
    2205,
    -6720), (-7056, 192, -2205)), 0, 1, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0469 : BasePool := (.node gPool3p29_pool29_part_0467
    gPool3p29_pool29_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0470 : BasePool := (.leaf ⟨((1035, 4020, -6120), (5748,
    -4275, -1836), (-4536, -4500, -3723)), 0, 2, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0471 : BasePool := (.leaf ⟨((2763, -5700, -3816), (516,
    4275, -6012), (6840, 1980, 1995)), 0, 2, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0472 : BasePool := (.node gPool3p29_pool29_part_0470
    gPool3p29_pool29_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0473 : BasePool := (.node gPool3p29_pool29_part_0469
    gPool3p29_pool29_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0474 : BasePool := (.node gPool3p29_pool29_part_0466
    gPool3p29_pool29_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0475 : BasePool := (.node gPool3p29_pool29_part_0459
    gPool3p29_pool29_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0476 : BasePool := (.leaf ⟨((819, 5100, -5292), (780,
    -5355,
    -5040), (-7308, 0,
    -1131)), 0, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0477 : BasePool := (.leaf ⟨((405, -1836, -7152), (3060,
    -6477, 1836), (-6720, -3060,
    405)), 0, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0478 : BasePool := (.node gPool3p29_pool29_part_0476
    gPool3p29_pool29_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0479 : BasePool := (.leaf ⟨((-5355, 4992, 1044), (4080,
    3285, 5220), (3060, 4356,
    -5133)), 0, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0480 : BasePool := (.leaf ⟨((1025, -5950, 4270), (-658,
    -4369, -5930), (7294, 442,
    -1135)), 2, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0481 : BasePool := (.node gPool3p29_pool29_part_0479
    gPool3p29_pool29_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0482 : BasePool := (.node gPool3p29_pool29_part_0478
    gPool3p29_pool29_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0483 : BasePool := (.leaf ⟨((-2273, -2414, -6610), (6914,
    527, -2570),
    (1310, -6970, 2095)), 2, 1, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0484 : BasePool := (.leaf ⟨((-2431, 1142, -6890), (-6970,
    65, 2470), (442,
    7306, 1055)), 2, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0485 : BasePool := (.node gPool3p29_pool29_part_0483
    gPool3p29_pool29_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0486 : BasePool := (.leaf ⟨((1343, 1190, 7174), (-1450,
    -7105, 1450), (7126,
    -1670, -1057)), 2, 2, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0487 : BasePool := (.leaf ⟨((-1441, -2350, 6862), (-6862,
    -1825, -2066), (2350,
    -6770, -1825)), 2, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0488 : BasePool := (.node gPool3p29_pool29_part_0486
    gPool3p29_pool29_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0489 : BasePool := (.node gPool3p29_pool29_part_0485
    gPool3p29_pool29_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0490 : BasePool := (.node gPool3p29_pool29_part_0482
    gPool3p29_pool29_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0491 : BasePool := (.leaf ⟨((-5663, -3290, 3434), (-4250,
    1105, -5950), (2134, -6530, -2737)), 2, 3, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0492 : BasePool := (.leaf ⟨((-3263, 6550, -1066), (170,
    -1105,
    -7310), (-6634, -3250, 337)), 2, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0493 : BasePool := (.node gPool3p29_pool29_part_0491
    gPool3p29_pool29_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0494 : BasePool := (.leaf ⟨((-4223, -86, -6070), (-5914,
    1727,
    4090), (1370, 7190, -1055)), 2, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0495 : BasePool := (.leaf ⟨((-2815, -5542, 4006), (-3670,
    -2431,
    -5942), (5770, -4250, -1825)), 2, 6, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0496 : BasePool := (.node gPool3p29_pool29_part_0494
    gPool3p29_pool29_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0497 : BasePool := (.node gPool3p29_pool29_part_0493
    gPool3p29_pool29_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0498 : BasePool := (.leaf ⟨((5185, -4454, 2822),
    (2330, -1615, -6830), (4730, 5678, 271)), 2, 6, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0499 : BasePool := (.leaf ⟨((-799, 4318, -5950), (-4130,
    -5215, -3230), (-6082, 2974, 2975)), 3, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0500 : BasePool := (.node gPool3p29_pool29_part_0498
    gPool3p29_pool29_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0501 : BasePool := (.leaf ⟨((97, 7250, -1454), (-7390,
    145, 230), (254, 1450, 7247)), 3, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0502 : BasePool := (.leaf ⟨((6481, -3430, 958), (3542,
    6415,
    -994),
    (-370, 1330, 7265)), 3, 2, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0503 : BasePool := (.node gPool3p29_pool29_part_0501
    gPool3p29_pool29_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0504 : BasePool := (.node gPool3p29_pool29_part_0500
    gPool3p29_pool29_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0505 : BasePool := (.node gPool3p29_pool29_part_0497
    gPool3p29_pool29_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0506 : BasePool := (.node gPool3p29_pool29_part_0490
    gPool3p29_pool29_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0507 : BasePool := (.node gPool3p29_pool29_part_0475
    gPool3p29_pool29_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0508 : BasePool := (.node gPool3p29_pool29_part_0444
    gPool3p29_pool29_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0509 : BasePool := (.node gPool3p29_pool29_part_0381
    gPool3p29_pool29_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p29_pool29_part_0510 : BasePool := (.node gPool3p29_pool29_part_0254
    gPool3p29_pool29_part_0509)

/-- Generated certificate root. -/
noncomputable def pool29 : BasePool := gPool3p29_pool29_part_0510

theorem pool29_ok : poolValid 17 29 dirs17 dirs29 pool29 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
