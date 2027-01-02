/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p24 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool24` for the quad geo pool3p24 case. -/
noncomputable abbrev gPool3p24_pool24Part0000 : BasePool := (.leaf ⟨((4033, -4730, 4006), (-5990,
    -1745, 3970), (-1594, -5410, -4783)), 1, 3, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0001 : BasePool := (.leaf ⟨((-4193, 5974, -1190), (6026,
    3857, -1870), (-890, -2030, -7055)), 1, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0002 : BasePool := (.node gPool3p24_pool24Part0000
    gPool3p24_pool24Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0003 : BasePool := (.leaf ⟨((6511, 3502, -170), (-2350,
    4625, 5270), (2602, -4586, 5185)), 1, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0004 : BasePool := (.leaf ⟨((-2177, 6286, -3230), (6686,
    2927,
    1190), (2290, -2570, -6545)), 1, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0005 : BasePool := (.node gPool3p24_pool24Part0003
    gPool3p24_pool24Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0006 : BasePool := (.node gPool3p24_pool24Part0002
    gPool3p24_pool24Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0007 : BasePool := (.leaf ⟨((5665, -4370, 1870),
    (2462, 209, -6970), (4066, 5962, 1615)), 1, 4, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0008 : BasePool := (.leaf ⟨((-671, -3122, 6670), (-4690,
    5345, 2030), (-5678, -4046, -2465)), 1, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0009 : BasePool := (.node gPool3p24_pool24Part0007
    gPool3p24_pool24Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0010 : BasePool := (.leaf ⟨((-895, -6490, -3430),
    (7078, -1679, 1330), (-1946, -3122, 6415)), 1, 4, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0011 : BasePool := (.leaf ⟨((6511, 3502, -170), (-3470,
    6385, -1370), (-502, 1286, 7265)), 1, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0012 : BasePool := (.node gPool3p24_pool24Part0010
    gPool3p24_pool24Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0013 : BasePool := (.node gPool3p24_pool24Part0009
    gPool3p24_pool24Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0014 : BasePool := (.node gPool3p24_pool24Part0006
    gPool3p24_pool24Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0015 : BasePool := (.leaf ⟨((4577, 4814,
    -3250), (-2686, 5423, 4250), (5150, -1450, 5105)), 1, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0016 : BasePool := (.leaf ⟨((-4319, -5858,
    -1310), (5390, -4495, 2330), (-2642, 406, 6895)), 1, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0017 : BasePool := (.node gPool3p24_pool24Part0015
    gPool3p24_pool24Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0018 : BasePool := (.leaf ⟨((-6161, -2,
    4090), (-4030, 1265, -6070), (-698, -7286, -1055)), 1, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0019 : BasePool := (.leaf ⟨((-1121, -7022,
    -2030), (7090, -545, -2030), (1778, -2254, 6815)), 1, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0020 : BasePool := (.node gPool3p24_pool24Part0018
    gPool3p24_pool24Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0021 : BasePool := (.node gPool3p24_pool24Part0017
    gPool3p24_pool24Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0022 : BasePool := (.leaf ⟨((-2207, -2774, 6490), (-6326,
    3793, -530), (-3130, -5710, -3505)), 1, 4, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0023 : BasePool := (.leaf ⟨((3983, 1406, -6070), (94,
    -7217,
    -1610), (-6230, 790, -3905)), 1, 4, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0024 : BasePool := (.node gPool3p24_pool24Part0022
    gPool3p24_pool24Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0025 : BasePool := (.leaf ⟨((-2641, -6862, -790), (-4930,
    2465, -4930), (4838, -1234, -5455)), 1, 4, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0026 : BasePool := (.leaf ⟨((1777, 2014, -6890), (2014,
    6673, 2470), (6890, -2470, 1055)), 1, 4, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0027 : BasePool := (.node gPool3p24_pool24Part0025
    gPool3p24_pool24Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0028 : BasePool := (.node gPool3p24_pool24Part0024
    gPool3p24_pool24Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0029 : BasePool := (.node gPool3p24_pool24Part0021
    gPool3p24_pool24Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0030 : BasePool := (.node gPool3p24_pool24Part0014
    gPool3p24_pool24Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0031 : BasePool := (.leaf ⟨((-4495, 5510, 2030), (4522,
    4879, -3230), (-3746, -722, -6335)),
    1, 4, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0032 : BasePool := (.leaf ⟨((4033, 4006, -4730), (-1594,
    -4783, -5410), (-5990, 3970, -1745)), 1,
    4, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0033 : BasePool := (.node gPool3p24_pool24Part0031
    gPool3p24_pool24Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0034 : BasePool := (.leaf ⟨((-3247, 6446, 1610), (-4046,
    -497, -6170), (-5270, -3590, 3745)),
    1, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0035 : BasePool := (.leaf ⟨((7105, 1798, -986), (-1190,
    6511, 3298), (1670, -3010, 6545)), 1, 5, 4,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0036 : BasePool := (.node gPool3p24_pool24Part0034
    gPool3p24_pool24Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0037 : BasePool := (.node gPool3p24_pool24Part0033
    gPool3p24_pool24Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0038 : BasePool := (.leaf ⟨((1135, 7294, 442), (-4270,
    1025,
    -5950), (-5930, 658, 4369)), 1,
    5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0039 : BasePool := (.leaf ⟨((-2255, 982, -6974), (4310,
    -5599, -2182), (-5570, -4730, 1135)), 1, 5, 8,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0040 : BasePool := (.node gPool3p24_pool24Part0038
    gPool3p24_pool24Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0041 : BasePool := (.leaf ⟨((-5105, -50, 5350), (3250,
    -5903, 3046), (4250, 4454, 4097)), 1, 5, 9,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0042 : BasePool := (.leaf ⟨((4145, 4730, 3890), (-950,
    5137,
    -5234), (-6050, 2434, 3487)), 1, 5, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0043 : BasePool := (.node gPool3p24_pool24Part0041
    gPool3p24_pool24Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0044 : BasePool := (.node gPool3p24_pool24Part0040
    gPool3p24_pool24Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0045 : BasePool := (.node gPool3p24_pool24Part0037
    gPool3p24_pool24Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0046 : BasePool := (.leaf ⟨((-6305, -2378, 3046), (-1210,
    -4321, -5878), (3670, -5510,
    3295)), 1, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0047 : BasePool := (.leaf ⟨((3695, 5990, 2270), (-4090,
    4223, -4486), (-4930, 986, 5423)),
    1, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0048 : BasePool := (.node gPool3p24_pool24Part0046
    gPool3p24_pool24Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0049 : BasePool := (.leaf ⟨((625, 7306, 958), (-4730,
    1135,
    -5570), (-5650, -142, 4769)),
    1, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0050 : BasePool := (.leaf ⟨((3905, 1610, -6070), (-790,
    7217, 1406), (6230, -94, 3983)), 1, 5, 12,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0051 : BasePool := (.node gPool3p24_pool24Part0049
    gPool3p24_pool24Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0052 : BasePool := (.node gPool3p24_pool24Part0048
    gPool3p24_pool24Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0053 : BasePool := (.leaf ⟨((895, 5446, -4922), (-5270,
    -2975, -4250), (-5110, 4022, 3521)),
    1, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0054 : BasePool := (.leaf ⟨((145, -6554, -3422), (-230,
    -3425, 6550), (-7390, -22, -271)), 1, 5,
    14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0055 : BasePool := (.node gPool3p24_pool24Part0053
    gPool3p24_pool24Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0056 : BasePool := (.leaf ⟨((2975, 6758, -406), (-4250,
    1519, -5858), (-5270, 2590, 4495)), 1,
    5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0057 : BasePool := (.leaf ⟨((7055, 2198, -286), (1190,
    -4561, -5698), (-1870, 5390, -4705)), 1, 5, 18,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0058 : BasePool := (.node gPool3p24_pool24Part0056
    gPool3p24_pool24Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0059 : BasePool := (.node gPool3p24_pool24Part0055
    gPool3p24_pool24Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0060 : BasePool := (.node gPool3p24_pool24Part0052
    gPool3p24_pool24Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0061 : BasePool := (.node gPool3p24_pool24Part0045
    gPool3p24_pool24Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0062 : BasePool := (.node gPool3p24_pool24Part0030
    gPool3p24_pool24Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0063 : BasePool := (.leaf ⟨((-5615, -4454, 1822), (2630,
    -5185,
    -4570), (4030, -2822, 5521)), 1, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0064 : BasePool := (.leaf ⟨((5105, 4250, -3250), (5350,
    -4097, 3046),
    (-50, -4454, -5903)), 1, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0065 : BasePool := (.node gPool3p24_pool24Part0063
    gPool3p24_pool24Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0066 : BasePool := (.leaf ⟨((-145, 7250, -1450), (6910,
    -383, -2606),
    (-2630, -1406, -6767)), 1, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0067 : BasePool := (.leaf ⟨((6145, 3850, 1450), (-3850,
    4463, 4466),
    (1450, -4466, 5713)), 1, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0068 : BasePool := (.node gPool3p24_pool24Part0066
    gPool3p24_pool24Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0069 : BasePool := (.node gPool3p24_pool24Part0065
    gPool3p24_pool24Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0070 : BasePool := (.leaf ⟨((-4415, -3422, 4846), (5630,
    -4321, 2078), (1870, 4930, 5185)), 1, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0071 : BasePool := (.leaf ⟨((2465, 6554, 2378), (170,
    2465,
    -6970), (-6970, 2378, 671)), 1, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0072 : BasePool := (.node gPool3p24_pool24Part0070
    gPool3p24_pool24Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0073 : BasePool := (.leaf ⟨((-7055, -2210, -170), (2210,
    -7057, 26), (-170, -26, 7393)), 1, 6, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0074 : BasePool := (.leaf ⟨((-1055, 7310, -370), (-3218,
    -799,
    -6610), (-6574, -782, 3295)), 4, 1, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0075 : BasePool := (.node gPool3p24_pool24Part0073
    gPool3p24_pool24Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0076 : BasePool := (.node gPool3p24_pool24Part0072
    gPool3p24_pool24Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0077 : BasePool := (.node gPool3p24_pool24Part0069
    gPool3p24_pool24Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0078 : BasePool := (.leaf ⟨((-6145, -2210,
    -3470), (-2, 6239, -3970), (4114, -3298, -5185)), 4, 1, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0079 : BasePool := (.leaf ⟨((175, 6650, 3230),
    (-3382, -2801, 5950), (6574, -1618, 2975)), 4, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0080 : BasePool := (.node gPool3p24_pool24Part0078
    gPool3p24_pool24Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0081 : BasePool := (.leaf ⟨((-2465, -6970,
    170), (-2378, 671, -6970), (6554, -2378, -2465)), 4, 1, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0082 : BasePool := (.leaf ⟨((-6671, -3178, 290),
    (3130, -6385, 2030), (-622, 1954, 7105)), 4, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0083 : BasePool := (.node gPool3p24_pool24Part0081
    gPool3p24_pool24Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0084 : BasePool := (.node gPool3p24_pool24Part0080
    gPool3p24_pool24Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0085 : BasePool := (.leaf ⟨((-895, 6490,
    3430), (-7078, -1679, 1330), (1946, -3122, 6415)), 4, 1, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0086 : BasePool := (.leaf ⟨((-785, 6770, 2870),
    (7342, 881, -70), (-406, 2842, -6815)), 4, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0087 : BasePool := (.node gPool3p24_pool24Part0085
    gPool3p24_pool24Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0088 : BasePool := (.leaf ⟨((145, -7390, 230),
    (-3422, -271, -6550), (6554, 22, -3425)), 4, 1, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0089 : BasePool := (.leaf ⟨((-1745, 5990, -3970), (6518,
    -401, -3470), (-3026, -4318, -5185)), 4, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0090 : BasePool := (.node gPool3p24_pool24Part0088
    gPool3p24_pool24Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0091 : BasePool := (.node gPool3p24_pool24Part0087
    gPool3p24_pool24Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0092 : BasePool := (.node gPool3p24_pool24Part0084
    gPool3p24_pool24Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0093 : BasePool := (.node gPool3p24_pool24Part0077
    gPool3p24_pool24Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0094 : BasePool := (.leaf ⟨((-97, 6754, 3010), (-7154,
    -847,
    1670), (1870, -2890, 6545)), 4, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0095 : BasePool := (.leaf ⟨((1615,
    -4930, 5270), (-5522, -4321, -2350), (4646, -3422, -4625)), 4, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0096 : BasePool := (.node gPool3p24_pool24Part0094
    gPool3p24_pool24Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0097 : BasePool := (.leaf ⟨((3775, 5150, -3730), (6238,
    -3841, 1010), (-1234, -3662, -6305)), 4, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0098 : BasePool := (.leaf ⟨((-1247, 6554, -3190), (-5546,
    1247, 4730), (4730, 3190, 4705)), 4, 1, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0099 : BasePool := (.node gPool3p24_pool24Part0097
    gPool3p24_pool24Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0100 : BasePool := (.node gPool3p24_pool24Part0096
    gPool3p24_pool24Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0101 : BasePool := (.leaf ⟨((5215, 4970, 1670), (5062,
    -4159, -3430), (-1366, 3562, -6335)), 4, 1, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0102 : BasePool := (.leaf ⟨((-5455, -3590, -3470), (2858,
    1969, -6530), (4094, -6158, -65)), 4, 1, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0103 : BasePool := (.node gPool3p24_pool24Part0101
    gPool3p24_pool24Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0104 : BasePool := (.leaf ⟨((6239, 3502, 1870), (1870,
    -5665, 4370), (3502, -3214, -5665)), 4, 1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0105 : BasePool := (.leaf ⟨((1247, 5770, -4454), (-3190,
    4495, 4930), (6554, 1090, 3247)), 4, 2, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0106 : BasePool := (.node gPool3p24_pool24Part0104
    gPool3p24_pool24Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0107 : BasePool := (.node gPool3p24_pool24Part0103
    gPool3p24_pool24Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0108 : BasePool := (.node gPool3p24_pool24Part0100
    gPool3p24_pool24Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0109 : BasePool := (.leaf ⟨((-1745, 6770, -2410), (-7166,
    -1825, 62), (-538, 2350, 6991)),
    4, 2, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0110 : BasePool := (.leaf ⟨((-4223, -6070, 86), (1370,
    -1055, -7190), (5914, -4090, 1727)), 4, 2,
    7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0111 : BasePool := (.node gPool3p24_pool24Part0109
    gPool3p24_pool24Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0112 : BasePool := (.leaf ⟨((6433, 2330, -2806), (-2650,
    6895, -350), (2506, 1310, 6833)), 4, 2,
    7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0113 : BasePool := (.leaf ⟨((-5119, -1370, 5158), (842,
    -7265, -1094), (5270, -170, 5185)), 4, 2, 8,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0114 : BasePool := (.node gPool3p24_pool24Part0112
    gPool3p24_pool24Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0115 : BasePool := (.node gPool3p24_pool24Part0111
    gPool3p24_pool24Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0116 : BasePool := (.leaf ⟨((-5423, -4930, 986), (2270,
    -3695, -5990), (4486, -4090, 4223)),
    4, 2, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0117 : BasePool := (.leaf ⟨((833, 1870, -7106), (7150,
    -1855, 350), (-1694, -6910, -2017)), 4, 2,
    9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0118 : BasePool := (.node gPool3p24_pool24Part0116
    gPool3p24_pool24Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0119 : BasePool := (.leaf ⟨((6769, 2750, 1142), (1358,
    -5375, 4894), (2650, -4270, -5425)), 4, 2,
    9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0120 : BasePool := (.leaf ⟨((-6721, -1910, 2422), (1078,
    -6895, -2446), (2890, -1870, 6545)), 4, 2, 11,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0121 : BasePool := (.node gPool3p24_pool24Part0119
    gPool3p24_pool24Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0122 : BasePool := (.node gPool3p24_pool24Part0118
    gPool3p24_pool24Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0123 : BasePool := (.node gPool3p24_pool24Part0115
    gPool3p24_pool24Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0124 : BasePool := (.node gPool3p24_pool24Part0108
    gPool3p24_pool24Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0125 : BasePool := (.node gPool3p24_pool24Part0093
    gPool3p24_pool24Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0126 : BasePool := (.node gPool3p24_pool24Part0062
    gPool3p24_pool24Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0127 : BasePool := (.leaf ⟨((-6929, 1010, 2378), (-2578,
    -2255, -6554), (-170, -6970, 2465)), 4, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0128 : BasePool := (.leaf ⟨((2015, -3170, 6370), (6434,
    -2015,
    -3038), (3038, 6370, 2209)), 4, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0129 : BasePool := (.node gPool3p24_pool24Part0127
    gPool3p24_pool24Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0130 : BasePool := (.leaf ⟨((-3857, 5510, 3074), (-5590,
    -4655, 1330), (2926, -1630, 6593)), 4, 2, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0131 : BasePool := (.leaf ⟨((-1327, 5950, 4186), (-6370,
    1105,
    -3590), (-3514, -4250, 4927)), 4, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0132 : BasePool := (.node gPool3p24_pool24Part0130
    gPool3p24_pool24Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0133 : BasePool := (.node gPool3p24_pool24Part0129
    gPool3p24_pool24Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0134 : BasePool := (.leaf ⟨((-1601, -6970, -1882),
    (-4118, 2465, -5626), (5930, -170, -4415)), 4, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0135 : BasePool := (.leaf ⟨((-3679, -4550, 4522),
    (-3878, -2575, -5746), (5110, -5230, -1105)), 4, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0136 : BasePool := (.node gPool3p24_pool24Part0134
    gPool3p24_pool24Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0137 : BasePool := (.leaf ⟨((-4255, -5630,
    -2210), (-2606, 4145, -5542), (5458, -2410, -4369)), 4, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0138 : BasePool := (.leaf ⟨((3775, 4730,
    4250), (-6074, 4145, 782), (-1882, -3890, 6001)), 4, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0139 : BasePool := (.node gPool3p24_pool24Part0137
    gPool3p24_pool24Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0140 : BasePool := (.node gPool3p24_pool24Part0136
    gPool3p24_pool24Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0141 : BasePool := (.node gPool3p24_pool24Part0133
    gPool3p24_pool24Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0142 : BasePool := (.leaf ⟨((3247, -4930, 4454), (-1090,
    4495, 5770), (-6554, -3190, 1247)), 4, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0143 : BasePool := (.leaf ⟨((1265, 6070, 4030), (-7286,
    1055, 698), (-2, -4090, 6161)), 4, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0144 : BasePool := (.node gPool3p24_pool24Part0142
    gPool3p24_pool24Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0145 : BasePool := (.leaf ⟨((-3617, -6250, -1594),
    (-3190,
    145, 6670), (-5606, 3950, -2767)), 4, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0146 : BasePool := (.leaf ⟨((-6305, -3670, -1210), (3046,
    -3295, -5878), (2378, -5510, 4321)), 4, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0147 : BasePool := (.node gPool3p24_pool24Part0145
    gPool3p24_pool24Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0148 : BasePool := (.node gPool3p24_pool24Part0144
    gPool3p24_pool24Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0149 : BasePool := (.leaf ⟨((-6385, -2030, 3130), (1954,
    -7105, -622), (3178, 290, 6671)), 4, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0150 : BasePool := (.leaf ⟨((3311, 5410, 3802), (-6398,
    3695, 314), (-1670, -3430, 6335)), 4, 3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0151 : BasePool := (.node gPool3p24_pool24Part0149
    gPool3p24_pool24Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0152 : BasePool := (.leaf ⟨((-2815, -6530, -2030), (2414,
    1105, -6902), (6398, -3290, 1711)), 4, 3, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0153 : BasePool := (.leaf ⟨((1855, 5930, 4010), (-7126,
    1135, 1618), (682, -4270, 5999)), 4, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0154 : BasePool := (.node gPool3p24_pool24Part0152
    gPool3p24_pool24Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0155 : BasePool := (.node gPool3p24_pool24Part0151
    gPool3p24_pool24Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0156 : BasePool := (.node gPool3p24_pool24Part0148
    gPool3p24_pool24Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0157 : BasePool := (.node gPool3p24_pool24Part0141
    gPool3p24_pool24Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0158 : BasePool := (.leaf ⟨((-5185, -5270, -170), (-394,
    625, -7358), (5258, -5150,
    -719)), 4, 3, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0159 : BasePool := (.leaf ⟨((3487, 3890, 5234), (-6050,
    4145, 950), (-2434, -4730, 5137)),
    4, 3, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0160 : BasePool := (.node gPool3p24_pool24Part0158
    gPool3p24_pool24Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0161 : BasePool := (.leaf ⟨((-2207, 6326, -3130), (-2774,
    -3793, -5710), (-6490, -530,
    3505)), 4, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0162 : BasePool := (.leaf ⟨((3103, 3746, 5570), (-754,
    -5903, 4390), (6670, -2410, -2095)),
    4, 4, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0163 : BasePool := (.node gPool3p24_pool24Part0161
    gPool3p24_pool24Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0164 : BasePool := (.node gPool3p24_pool24Part0160
    gPool3p24_pool24Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0165 : BasePool := (.leaf ⟨((3137, -4466, 4990), (2066,
    5887, 3970), (-6370, -290,
    3745)), 4, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0166 : BasePool := (.leaf ⟨((3841, 3662, 5150), (1010,
    -6305, 3730), (6238, -1234, -3775)),
    4, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0167 : BasePool := (.node gPool3p24_pool24Part0165
    gPool3p24_pool24Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0168 : BasePool := (.leaf ⟨((6833, 2506, -1310), (-2806,
    6433, -2330), (350, 2650, 6895)),
    4, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0169 : BasePool := (.leaf ⟨((-7009, 562, 2290), (2270,
    -335,
    7030), (638, 7366, 145)), 4, 4, 9,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0170 : BasePool := (.node gPool3p24_pool24Part0168
    gPool3p24_pool24Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0171 : BasePool := (.node gPool3p24_pool24Part0167
    gPool3p24_pool24Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0172 : BasePool := (.node gPool3p24_pool24Part0164
    gPool3p24_pool24Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0173 : BasePool := (.leaf ⟨((-3199, -5018, 4390), (2650,
    -5425, -4270), (6118, -274,
    4145)), 4, 4, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0174 : BasePool := (.leaf ⟨((5423, 2686, -4250), (3886,
    1727, 6050), (3190, -6670, -145)),
    4, 4, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0175 : BasePool := (.node gPool3p24_pool24Part0173
    gPool3p24_pool24Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0176 : BasePool := (.leaf ⟨((1841, 7162, -50), (-2870,
    785,
    6770), (6562, -1666, 2975)),
    4, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0177 : BasePool := (.leaf ⟨((6145, 3290, -2470), (4102,
    -4561, 4130), (314, -4802, -5615)), 4, 4,
    13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0178 : BasePool := (.node gPool3p24_pool24Part0176
    gPool3p24_pool24Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0179 : BasePool := (.node gPool3p24_pool24Part0175
    gPool3p24_pool24Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0180 : BasePool := (.leaf ⟨((4223, 4486, 4090), (986,
    -5423,
    4930), (5990, -2270,
    -3695)), 4, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0181 : BasePool := (.leaf ⟨((-3247, 2746, -6050), (-4454,
    4097, 4250), (4930, 5510,
    -145)), 4, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0182 : BasePool := (.node gPool3p24_pool24Part0180
    gPool3p24_pool24Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0183 : BasePool := (.leaf ⟨((6785, 2686, 1198), (-1870,
    1615, 6970), (2270, -6698,
    2161)), 4, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0184 : BasePool := (.leaf ⟨((-2255, -982, 6974), (-4310,
    -5599, -2182), (5570, -4730,
    1135)), 4, 5, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0185 : BasePool := (.node gPool3p24_pool24Part0183
    gPool3p24_pool24Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0186 : BasePool := (.node gPool3p24_pool24Part0182
    gPool3p24_pool24Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0187 : BasePool := (.node gPool3p24_pool24Part0179
    gPool3p24_pool24Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0188 : BasePool := (.node gPool3p24_pool24Part0172
    gPool3p24_pool24Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0189 : BasePool := (.node gPool3p24_pool24Part0157
    gPool3p24_pool24Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0190 : BasePool := (.leaf ⟨((145, -6250, 3950),
    (-3190, -3617, -5606), (6670, -1594, -2767)), 4, 5, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0191 : BasePool := (.leaf ⟨((-4495, -4334, -3962),
    (-2030, -3535, 6170), (-5510, 4838, 959)), 4, 5, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0192 : BasePool := (.node gPool3p24_pool24Part0190
    gPool3p24_pool24Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0193 : BasePool := (.leaf ⟨((1135, -7126,
    -1618), (5930, 1855, -4010), (4270, -682, 5999)), 4, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0194 : BasePool := (.leaf ⟨((1615, 782, -7174),
    (1630, -7201, -418), (-7030, -1490, -1745)), 4, 5, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0195 : BasePool := (.node gPool3p24_pool24Part0193
    gPool3p24_pool24Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0196 : BasePool := (.node gPool3p24_pool24Part0192
    gPool3p24_pool24Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0197 : BasePool := (.leaf ⟨((-1855,
    2650, -6650), (5930, 4417, 106), (4010, -5306, -3233)), 4, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0198 : BasePool := (.leaf ⟨((1055, -7190,
    -1370), (4090, 1727, -5914), (6070, 86, 4223)), 4, 5, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0199 : BasePool := (.node gPool3p24_pool24Part0197
    gPool3p24_pool24Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0200 : BasePool := (.leaf ⟨((-4495, -5858,
    406), (5390, -4319, -2642), (2330, -1310, 6895)), 4, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0201 : BasePool := (.leaf ⟨((-5185, -1094, 5158),
    (-170, 7265, 1370), (-5270, 842, -5119)), 4, 5, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0202 : BasePool := (.node gPool3p24_pool24Part0200
    gPool3p24_pool24Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0203 : BasePool := (.node gPool3p24_pool24Part0199
    gPool3p24_pool24Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0204 : BasePool := (.node gPool3p24_pool24Part0196
    gPool3p24_pool24Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0205 : BasePool := (.leaf ⟨((4895, -4730, 2890), (5350,
    3023, -4114), (1450, 4814, 5423)), 4, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0206 : BasePool := (.leaf ⟨((145,
    5510, -4930), (-4250, 4097, 4454), (6050, 2746, 3247)), 4, 6, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0207 : BasePool := (.node gPool3p24_pool24Part0205
    gPool3p24_pool24Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0208 : BasePool := (.leaf ⟨((-2095,
    7090, -170), (3890, 1297, 6154), (5930, 1654, -4097)), 4, 6, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0209 : BasePool := (.leaf ⟨((2015, -6998,
    -1286), (-1430, 911, -7198), (6970, 2210, -1105)), 4, 6, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0210 : BasePool := (.node gPool3p24_pool24Part0208
    gPool3p24_pool24Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0211 : BasePool := (.node gPool3p24_pool24Part0207
    gPool3p24_pool24Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0212 : BasePool := (.leaf ⟨((4895, 5350, 1450), (1450,
    -3103, 6554), (5350, -4054, -3103)), 4, 6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0213 : BasePool := (.leaf ⟨((5455,
    -622, -4954), (4990, 929, 5378), (170, -7310, 1105)), 4, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0214 : BasePool := (.node gPool3p24_pool24Part0212
    gPool3p24_pool24Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0215 : BasePool := (.leaf ⟨((-6545,
    -238, 3434), (-3410, -559, -6538), (470, -7370, 385)), 4, 6, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0216 : BasePool := (.leaf ⟨((-2975, 6698,
    986), (-6650, -2689, -1798), (-1270, -1610, 7105)), 4, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0217 : BasePool := (.node gPool3p24_pool24Part0215
    gPool3p24_pool24Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0218 : BasePool := (.node gPool3p24_pool24Part0214
    gPool3p24_pool24Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0219 : BasePool := (.node gPool3p24_pool24Part0211
    gPool3p24_pool24Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0220 : BasePool := (.node gPool3p24_pool24Part0204
    gPool3p24_pool24Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0221 : BasePool := (.leaf ⟨((4655, 5386, 2002), (5270,
    -2975, -4250), (-2290, 4102, -5711)), 4, 6, 12,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0222 : BasePool := (.leaf ⟨((335, -6914, 2602), (2270,
    2575,
    6550), (-7030, 502, 2239)), 4, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0223 : BasePool := (.node gPool3p24_pool24Part0221
    gPool3p24_pool24Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0224 : BasePool := (.leaf ⟨((4145, 4270, 4390), (-5950,
    4063, 1666), (-1450, -4466, 5713)), 4, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0225 : BasePool := (.leaf ⟨((2465, -6554, -2378), (-170,
    2465, -6970), (6970, 2378, 671)), 4, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0226 : BasePool := (.node gPool3p24_pool24Part0224
    gPool3p24_pool24Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0227 : BasePool := (.node gPool3p24_pool24Part0223
    gPool3p24_pool24Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0228 : BasePool := (.leaf ⟨((1105, -6694, 2942), (6970,
    65,
    -2470), (2210, 3142, 6319)), 4, 6, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0229 : BasePool := (.leaf ⟨((-7055, -2074, 782), (170,
    2095,
    7090), (-2210, 6782, -1951)), 4, 6, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0230 : BasePool := (.node gPool3p24_pool24Part0228
    gPool3p24_pool24Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0231 : BasePool := (.leaf ⟨((-2975, 5858, -3394), (-5950,
    -4031, -1742), (-3230, 2030, 6335)), 4, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0232 : BasePool := (.leaf ⟨((1105, 7310, 170), (6970,
    -1105,
    2210), (2210, -170, -7055)), 4, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0233 : BasePool := (.node gPool3p24_pool24Part0231
    gPool3p24_pool24Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0234 : BasePool := (.node gPool3p24_pool24Part0230
    gPool3p24_pool24Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0235 : BasePool := (.node gPool3p24_pool24Part0227
    gPool3p24_pool24Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0236 : BasePool := (.leaf ⟨((-2465, -6670, 2030), (-986,
    2465, 6902), (-6902, 2030, -1711)), 4, 2,
    17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0237 : BasePool := (.leaf ⟨((5423, -986, 4930), (3886,
    5423,
    -3190), (-3190, 4930, 4495)), 4, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0238 : BasePool := (.node gPool3p24_pool24Part0236
    gPool3p24_pool24Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0239 : BasePool := (.leaf ⟨((4321, -4930, 3422), (2378,
    -2465, -6554), (5510, 4930, 145)), 4, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0240 : BasePool := (.leaf ⟨((1711, 6902, 2030), (-2030,
    2465, -6670), (-6902, 986, 2465)), 4, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0241 : BasePool := (.node gPool3p24_pool24Part0239
    gPool3p24_pool24Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0242 : BasePool := (.node gPool3p24_pool24Part0238
    gPool3p24_pool24Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0243 : BasePool := (.leaf ⟨((2975, -3230, 5950), (238,
    6545,
    3434), (-6766, -1190, 2737)), 4, 2, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0244 : BasePool := (.leaf ⟨((5423, -986, 4930), (2890,
    6545,
    -1870), (-4114, 3298, 5185)), 4, 1, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0245 : BasePool := (.node gPool3p24_pool24Part0243
    gPool3p24_pool24Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0246 : BasePool := (.leaf ⟨((-2785, -5930, 3430), (530,
    3505, 6490), (-6830, 2690, -895)), 4, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0247 : BasePool := (.leaf ⟨((1995, -2520, 6660), (6840,
    -1245, -2520), (1980, 6840, 1995)), 0, 0, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0248 : BasePool := (.node gPool3p24_pool24Part0246
    gPool3p24_pool24Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0249 : BasePool := (.node gPool3p24_pool24Part0245
    gPool3p24_pool24Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0250 : BasePool := (.node gPool3p24_pool24Part0242
    gPool3p24_pool24Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0251 : BasePool := (.node gPool3p24_pool24Part0235
    gPool3p24_pool24Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0252 : BasePool := (.node gPool3p24_pool24Part0220
    gPool3p24_pool24Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0253 : BasePool := (.node gPool3p24_pool24Part0189
    gPool3p24_pool24Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0254 : BasePool := (.node gPool3p24_pool24Part0126
    gPool3p24_pool24Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0255 : BasePool := (.leaf ⟨((-1615, -4930, 5270), (5678,
    2465, 4046),
    (-4454, 4930, 3247)), 1, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0256 : BasePool := (.leaf ⟨((-6545, -986, 3298), (2890,
    -5423, 4114), (1870,
    4930, 5185)), 1, 6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0257 : BasePool := (.node gPool3p24_pool24Part0255
    gPool3p24_pool24Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0258 : BasePool := (.leaf ⟨((4655, -4610, 3430), (5590,
    4655, -1330), (-1330,
    3430, 6415)), 4, 0, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0259 : BasePool := (.leaf ⟨((-1245, -6120, 3960), (3960,
    2805, 5580), (-6120, 3060,
    2805)), 0, 0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0260 : BasePool := (.node gPool3p24_pool24Part0258
    gPool3p24_pool24Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0261 : BasePool := (.node gPool3p24_pool24Part0257
    gPool3p24_pool24Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0262 : BasePool := (.leaf ⟨((-5235, 5220, -180), (180,
    435,
    7380), (5220,
    5220, -435)), 0, 0, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0263 : BasePool := (.leaf ⟨((2975, 3230, -5950), (-238,
    6545, 3434), (6766, -1190,
    2737)), 1, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0264 : BasePool := (.node gPool3p24_pool24Part0262
    gPool3p24_pool24Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0265 : BasePool := (.leaf ⟨((3905, 6230, -790), (4930,
    -2465, 4930), (3890, -3130,
    -5455)), 1, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0266 : BasePool := (.leaf ⟨((335, -7030, 2270), (3970,
    -1745, -5990), (6230, 1490, 3695)),
    1, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0267 : BasePool := (.node gPool3p24_pool24Part0265
    gPool3p24_pool24Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0268 : BasePool := (.node gPool3p24_pool24Part0264
    gPool3p24_pool24Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0269 : BasePool := (.node gPool3p24_pool24Part0261
    gPool3p24_pool24Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0270 : BasePool := (.leaf ⟨((4655, -5590, -1330), (4610,
    4655, -3430),
    (3430, 1330, 6415)), 1, 0, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0271 : BasePool := (.leaf ⟨((-2465, -2030, 6670), (-170,
    -7055, -2210), (6970,
    -890, 2305)), 1, 0, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0272 : BasePool := (.node gPool3p24_pool24Part0270
    gPool3p24_pool24Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0273 : BasePool := (.leaf ⟨((-6815, 2030, 2030), (2870,
    4945, 4690), (-70,
    5110, -5345)), 4, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0274 : BasePool := (.leaf ⟨((-3425, 3950, -5230), (230,
    -5825, -4550), (-6550, -2270,
    2575)), 4, 0, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0275 : BasePool := (.node gPool3p24_pool24Part0273
    gPool3p24_pool24Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0276 : BasePool := (.node gPool3p24_pool24Part0272
    gPool3p24_pool24Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0277 : BasePool := (.leaf ⟨((3905, -6230, 790), (-4930,
    -2465, 4930),
    (-3890, -3130, -5455)), 4, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0278 : BasePool := (.leaf ⟨((-2465, 2030, -6670), (170,
    -7055, -2210),
    (-6970, -890, 2305)), 4, 0, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0279 : BasePool := (.node gPool3p24_pool24Part0277
    gPool3p24_pool24Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0280 : BasePool := (.leaf ⟨((2975, 2650, -6230), (3230,
    5425, 3850),
    (5950, -4270, 1025)), 4, 0, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0281 : BasePool := (.leaf ⟨((2805, -180, 6840), (-3060,
    -6645, 1080), (6120,
    -3240, -2595)), 0, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0282 : BasePool := (.node gPool3p24_pool24Part0280
    gPool3p24_pool24Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0283 : BasePool := (.node gPool3p24_pool24Part0279
    gPool3p24_pool24Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0284 : BasePool := (.node gPool3p24_pool24Part0276
    gPool3p24_pool24Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0285 : BasePool := (.node gPool3p24_pool24Part0269
    gPool3p24_pool24Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0286 : BasePool := (.leaf ⟨((2805, 180, -6840),
    (3060, -6645, 1080), (-6120, -3240, -2595)), 0, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0287 : BasePool := (.leaf ⟨((2975, 6230, -2650),
    (-5950, 1025, -4270), (-3230, 3850, 5425)), 1, 0, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0288 : BasePool := (.node gPool3p24_pool24Part0286
    gPool3p24_pool24Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0289 : BasePool := (.leaf ⟨((2975, -2650,
    6230), (-3230, 5425, 3850), (-5950, -4270, 1025)), 1, 0, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0290 : BasePool := (.leaf ⟨((-2763, 516, 6840),
    (5700, 4275, 1980), (-3816, 6012, -1995)), 0, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0291 : BasePool := (.node gPool3p24_pool24Part0289
    gPool3p24_pool24Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0292 : BasePool := (.node gPool3p24_pool24Part0288
    gPool3p24_pool24Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0293 : BasePool := (.leaf ⟨((1995, 6660,
    -2520), (4284, -3213, -5100), (-5688, -84, -4725)), 0, 1, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0294 : BasePool := (.leaf ⟨((5355, -2160,
    4620), (0, -6699, -3132), (5100, 2268, -4851)), 0, 5, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0295 : BasePool := (.node gPool3p24_pool24Part0293
    gPool3p24_pool24Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0296 : BasePool := (.leaf ⟨((-7395, 0, 0),
    (0, 2691, 6888), (0, 6888, -2691)), 0, 5, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0297 : BasePool := (.leaf ⟨((-1035, -6120, 4020), (7320,
    -765,
    720), (-180, 4080, 6165)), 0, 0, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0298 : BasePool := (.node gPool3p24_pool24Part0296
    gPool3p24_pool24Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0299 : BasePool := (.node gPool3p24_pool24Part0295
    gPool3p24_pool24Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0300 : BasePool := (.node gPool3p24_pool24Part0292
    gPool3p24_pool24Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0301 : BasePool := (.leaf ⟨((-6145, 3950,
    -1150), (-1450, -145, 7250), (3850, 6250, 895)), 1, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0302 : BasePool := (.leaf ⟨((5105, -4250, 3250),
    (3250, -1105, -6550), (4250, 5950, 1105)), 4, 0, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0303 : BasePool := (.node gPool3p24_pool24Part0301
    gPool3p24_pool24Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0304 : BasePool := (.leaf ⟨((4437, 5916, 0),
    (5700, -4275, 1980), (1584, -1188, -7125)), 0, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0305 : BasePool := (.leaf ⟨((4437, 5916, 0), (1860,
    -1395, -7020), (-5616, 4212, -2325)), 0, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0306 : BasePool := (.node gPool3p24_pool24Part0304
    gPool3p24_pool24Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0307 : BasePool := (.node gPool3p24_pool24Part0303
    gPool3p24_pool24Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0308 : BasePool := (.leaf ⟨((3285, 6480,
    -1380), (6624, -3243, 540), (-132, -1476, -7245)), 0, 1, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0309 : BasePool := (.leaf ⟨((3915, -3480, 5220),
    (-4296, 2997, 5220), (-4572, -5796, -435)), 0, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0310 : BasePool := (.node gPool3p24_pool24Part0308
    gPool3p24_pool24Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0311 : BasePool := (.leaf ⟨((-387, 2784,
    -6840), (-2400, -6525, -2520), (-6984, 2088, 1245)), 0, 1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0312 : BasePool := (.leaf ⟨((4851, 5100,
    2268), (4620, -5355, 2160), (3132, 0, -6699)), 0, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0313 : BasePool := (.node gPool3p24_pool24Part0311
    gPool3p24_pool24Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0314 : BasePool := (.node gPool3p24_pool24Part0310
    gPool3p24_pool24Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0315 : BasePool := (.node gPool3p24_pool24Part0307
    gPool3p24_pool24Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0316 : BasePool := (.node gPool3p24_pool24Part0300
    gPool3p24_pool24Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0317 : BasePool := (.node gPool3p24_pool24Part0285
    gPool3p24_pool24Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0318 : BasePool := (.leaf ⟨((4851, 5580, -132), (-3060,
    2805, 6120), (4668, -3960, 4149)), 0, 2, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0319 : BasePool := (.leaf ⟨((-4851, -4620, 3132), (-5100,
    5355, 0), (-2268, -2160, -6699)), 0, 2, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0320 : BasePool := (.node gPool3p24_pool24Part0318
    gPool3p24_pool24Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0321 : BasePool := (.leaf ⟨((51, -3060, -6732), (-7380,
    405,
    -240), (468, 6720, -3051)), 0, 2, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0322 : BasePool := (.leaf ⟨((-5235, -5220, -180), (4068,
    -3915, -4776), (3276, -3480, 5643)), 0, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0323 : BasePool := (.node gPool3p24_pool24Part0321
    gPool3p24_pool24Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0324 : BasePool := (.node gPool3p24_pool24Part0320
    gPool3p24_pool24Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0325 : BasePool := (.leaf ⟨((-2205, -6720, 2160), (-192,
    -2205, -7056), (7056, -2160, 483)), 0, 2, 14,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0326 : BasePool := (.leaf ⟨((-5661, 2448, -4080), (-4752,
    -2589, 5040), (240, 6480, 3555)), 0, 4, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0327 : BasePool := (.node gPool3p24_pool24Part0325
    gPool3p24_pool24Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0328 : BasePool := (.leaf ⟨((51, 6732, 3060), (-468,
    -3051,
    6720), (7380, -240, 405)), 0, 4, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0329 : BasePool := (.leaf ⟨((2133, 3456, 6180), (-720,
    -6315, 3780), (7044, -1692, -1485)), 0, 4, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0330 : BasePool := (.node gPool3p24_pool24Part0328
    gPool3p24_pool24Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0331 : BasePool := (.node gPool3p24_pool24Part0327
    gPool3p24_pool24Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0332 : BasePool := (.node gPool3p24_pool24Part0324
    gPool3p24_pool24Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0333 : BasePool := (.leaf ⟨((-5355, 4500, -2400), (3060,
    51,
    -6732), (-4080, -5868, -1899)),
    0, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0334 : BasePool := (.leaf ⟨((-2205, -6672, -2304),
    (-4080,
    -765, 6120), (-5760, 3096, -3453)), 0,
    6, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0335 : BasePool := (.node gPool3p24_pool24Part0333
    gPool3p24_pool24Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0336 : BasePool := (.leaf ⟨((2805, 6732, 1224), (180,
    -1395,
    7260), (6840, -2724, -693)), 0,
    6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0337 : BasePool := (.leaf ⟨((-5355, 4080, 3060), (2400,
    5931, -3708), (-4500, -1692, -5619)), 0, 6, 8,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0338 : BasePool := (.node gPool3p24_pool24Part0336
    gPool3p24_pool24Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0339 : BasePool := (.node gPool3p24_pool24Part0335
    gPool3p24_pool24Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0340 : BasePool := (.leaf ⟨((-673, 6986, 2330), (-4886,
    1327, -5390), (-5510, -2030, 4495)),
    1, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0341 : BasePool := (.leaf ⟨((6769, -1358, 2650), (2750,
    5375, -4270), (-1142, 4894, 5425)), 1, 1, 6,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0342 : BasePool := (.node gPool3p24_pool24Part0340
    gPool3p24_pool24Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0343 : BasePool := (.leaf ⟨((-1247, -2546, -6830), (-754,
    -6847, 2690), (-7250, 1150, 895)), 1, 1,
    8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0344 : BasePool := (.leaf ⟨((-545, 7090, -2030), (-7022,
    -1121, -2030), (-2254, 1778, 6815)), 1, 1, 14,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0345 : BasePool := (.node gPool3p24_pool24Part0343
    gPool3p24_pool24Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0346 : BasePool := (.node gPool3p24_pool24Part0342
    gPool3p24_pool24Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0347 : BasePool := (.node gPool3p24_pool24Part0339
    gPool3p24_pool24Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0348 : BasePool := (.node gPool3p24_pool24Part0332
    gPool3p24_pool24Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0349 : BasePool := (.leaf ⟨((4097, -754, 6110), (-5746,
    -3103, 3470), (2210,
    -6670, -2305)), 1, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0350 : BasePool := (.leaf ⟨((-799, -6610, 3218), (782,
    -3295, -6574), (7310, -370,
    1055)), 1, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0351 : BasePool := (.node gPool3p24_pool24Part0349
    gPool3p24_pool24Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0352 : BasePool := (.leaf ⟨((4607, -5710, 926), (4930,
    4495,
    3190), (-3026, -1370,
    6607)), 1, 2, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0353 : BasePool := (.leaf ⟨((-4895, -4370, -3410), (5150,
    -1903, -4954), (2050, -5654,
    4303)), 1, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0354 : BasePool := (.node gPool3p24_pool24Part0352
    gPool3p24_pool24Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0355 : BasePool := (.node gPool3p24_pool24Part0351
    gPool3p24_pool24Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0356 : BasePool := (.leaf ⟨((-2975, -5858, 3394), (5950,
    -4031, -1742),
    (3230, 2030, 6335)), 1, 6, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0357 : BasePool := (.leaf ⟨((1793, 7174, 70), (-5174,
    1343,
    -5110), (-4970,
    1190, 5345)), 4, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0358 : BasePool := (.node gPool3p24_pool24Part0356
    gPool3p24_pool24Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0359 : BasePool := (.leaf ⟨((1825, 4250, -5770), (-5942,
    -2431, -3670),
    (-4006, 5542, 2815)), 4, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0360 : BasePool := (.leaf ⟨((1073, -986, -7250), (-314,
    -7327, 950), (-7310,
    170, -1105)), 4, 1, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0361 : BasePool := (.node gPool3p24_pool24Part0359
    gPool3p24_pool24Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0362 : BasePool := (.node gPool3p24_pool24Part0358
    gPool3p24_pool24Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0363 : BasePool := (.node gPool3p24_pool24Part0355
    gPool3p24_pool24Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0364 : BasePool := (.leaf ⟨((4303, 5654, -2050), (4954,
    -1903, 5150), (3410, -4370, -4895)), 4, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0365 : BasePool := (.leaf ⟨((5537, -4334, 2290), (-1666,
    -4913, -5270), (4610, 3430, -4655)), 4, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0366 : BasePool := (.node gPool3p24_pool24Part0364
    gPool3p24_pool24Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0367 : BasePool := (.leaf ⟨((4033, -4006, 4730),
    (1594, -4783, -5410), (5990, 3970, -1745)), 4, 1, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0368 : BasePool := (.leaf ⟨((7055, -170, -2210), (-506,
    7055, -2158), (2158, 2210, 6719)), 4, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0369 : BasePool := (.node gPool3p24_pool24Part0367
    gPool3p24_pool24Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0370 : BasePool := (.node gPool3p24_pool24Part0366
    gPool3p24_pool24Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0371 : BasePool := (.leaf ⟨((4655, 1630, -5510),
    (-4994, 4655, -2842), (2842, 5510, 4031)), 4, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0372 : BasePool := (.leaf ⟨((-5887, -3290, 3034), (1450,
    -6145, -3850), (4234, -2470, 5537)), 4, 2, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0373 : BasePool := (.node gPool3p24_pool24Part0371
    gPool3p24_pool24Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0374 : BasePool := (.leaf ⟨((-3695, 6230, 1490),
    (-6154, -2975, -2822), (-1778, -2650, 6671)), 4, 2, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0375 : BasePool := (.leaf ⟨((-2737, 5950, -3434),
    (6530, 1105, -3290), (-2134, -4250, -5663)), 4, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0376 : BasePool := (.node gPool3p24_pool24Part0374
    gPool3p24_pool24Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0377 : BasePool := (.node gPool3p24_pool24Part0373
    gPool3p24_pool24Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0378 : BasePool := (.node gPool3p24_pool24Part0370
    gPool3p24_pool24Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0379 : BasePool := (.node gPool3p24_pool24Part0363
    gPool3p24_pool24Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0380 : BasePool := (.node gPool3p24_pool24Part0348
    gPool3p24_pool24Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0381 : BasePool := (.node gPool3p24_pool24Part0317
    gPool3p24_pool24Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0382 : BasePool := (.leaf ⟨((-2975, 3230, -5950), (6574,
    -175, -3382), (-1618, -6650, -2801)), 4,
    3, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0383 : BasePool := (.leaf ⟨((2735, -3470, -5930), (6446,
    3505, 922), (2378, -5510, 4321)), 4, 3, 12,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0384 : BasePool := (.node gPool3p24_pool24Part0382
    gPool3p24_pool24Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0385 : BasePool := (.leaf ⟨((-6991, 2410, -62), (-538,
    -1745, -7166), (-2350, -6770, 1825)), 4, 3,
    12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0386 : BasePool := (.leaf ⟨((-1247, 2546, 6830), (754,
    -6847, 2690), (7250, 1150, 895)), 4, 4, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0387 : BasePool := (.node gPool3p24_pool24Part0385
    gPool3p24_pool24Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0388 : BasePool := (.node gPool3p24_pool24Part0384
    gPool3p24_pool24Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0389 : BasePool := (.leaf ⟨((-271, -3422, 6550), (-7390,
    145, -230), (-22, -6554, -3425)), 4, 4, 6,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0390 : BasePool := (.leaf ⟨((-2575, -4550, 5230), (-6602,
    3311, -370), (-2114, -4798, -5215)), 4, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0391 : BasePool := (.node gPool3p24_pool24Part0389
    gPool3p24_pool24Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0392 : BasePool := (.leaf ⟨((-673, -6986, -2330), (4886,
    1327, -5390), (5510, -2030, 4495)), 4, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0393 : BasePool := (.leaf ⟨((6769, 1358, -2650), (-2750,
    5375, -4270), (1142, 4894, 5425)), 4, 4, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0394 : BasePool := (.node gPool3p24_pool24Part0392
    gPool3p24_pool24Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0395 : BasePool := (.node gPool3p24_pool24Part0391
    gPool3p24_pool24Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0396 : BasePool := (.node gPool3p24_pool24Part0388
    gPool3p24_pool24Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0397 : BasePool := (.leaf ⟨((545, -6110, -4130), (-6238,
    -2591, 3010), (-3934, 3262,
    -5345)), 4, 4, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0398 : BasePool := (.leaf ⟨((-1297, 5146, -5150), (6554,
    3103, 1450), (3170, -4310,
    -5105)), 4, 4, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0399 : BasePool := (.node gPool3p24_pool24Part0397
    gPool3p24_pool24Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0400 : BasePool := (.leaf ⟨((145, 6554, 3422), (230,
    -3425,
    6550), (7390, -22,
    -271)), 4, 5, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0401 : BasePool := (.leaf ⟨((-4895, 4370, 3410), (-5150,
    -1903, -4954), (-2050, -5654,
    4303)), 4, 5, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0402 : BasePool := (.node gPool3p24_pool24Part0400
    gPool3p24_pool24Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0403 : BasePool := (.node gPool3p24_pool24Part0399
    gPool3p24_pool24Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0404 : BasePool := (.leaf ⟨((-3745, 6370, -290), (4990,
    3137, 4466),
    (3970, 2066, -5887)), 4, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0405 : BasePool := (.leaf ⟨((895, -5446, 4922), (5270,
    -2975, -4250), (5110,
    4022, 3521)), 4, 5, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0406 : BasePool := (.node gPool3p24_pool24Part0404
    gPool3p24_pool24Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0407 : BasePool := (.leaf ⟨((-4255, 5146, 3178), (5930,
    2785, 3430), (1190,
    4522, -5729)), 4, 5, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0408 : BasePool := (.leaf ⟨((1615, 6602, -2914), (5270,
    961,
    5098), (4930, -3190,
    -4495)), 4, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0409 : BasePool := (.node gPool3p24_pool24Part0407
    gPool3p24_pool24Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0410 : BasePool := (.node gPool3p24_pool24Part0406
    gPool3p24_pool24Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0411 : BasePool := (.node gPool3p24_pool24Part0403
    gPool3p24_pool24Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0412 : BasePool := (.node gPool3p24_pool24Part0396
    gPool3p24_pool24Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0413 : BasePool := (.leaf ⟨((1105, -6370, 3590), (5950,
    -1327, -4186), (4250, 3514, 4927)), 4, 5, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0414 : BasePool := (.leaf ⟨((2095, 2570, -6610), (6970,
    527,
    2414), (1310, -6914, -2273)), 4, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0415 : BasePool := (.node gPool3p24_pool24Part0413
    gPool3p24_pool24Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0416 : BasePool := (.leaf ⟨((-5185, 4846, -2078), (1870,
    4415,
    5630), (4930, 3422, -4321)), 4, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0417 : BasePool := (.leaf ⟨((1995, 2520, -6660), (-6840,
    -1245,
    -2520), (-1980, 6840, 1995)), 0, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0418 : BasePool := (.node gPool3p24_pool24Part0416
    gPool3p24_pool24Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0419 : BasePool := (.node gPool3p24_pool24Part0415
    gPool3p24_pool24Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0420 : BasePool := (.leaf ⟨((1265, 4370, -5830),
    (6070, -3905, -1610), (-4030, -4510, -4255)), 1, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0421 : BasePool := (.leaf ⟨((2975, -3230, 5950),
    (-2650, 5425, 4270), (-6230, -3850, 1025)), 4, 0, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0422 : BasePool := (.node gPool3p24_pool24Part0420
    gPool3p24_pool24Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0423 : BasePool := (.leaf ⟨((-5133, 4500,
    2844), (1044, 4725, -5592), (-5220, -3480, -3915)), 0, 3, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0424 : BasePool := (.leaf ⟨((3295, 3670,
    -5510), (-6530, 2815, -2030), (1090, 5770, 4495)), 1, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0425 : BasePool := (.node gPool3p24_pool24Part0423
    gPool3p24_pool24Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0426 : BasePool := (.node gPool3p24_pool24Part0422
    gPool3p24_pool24Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0427 : BasePool := (.node gPool3p24_pool24Part0419
    gPool3p24_pool24Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0428 : BasePool := (.leaf ⟨((895, 5270, -5110), (-670,
    5185,
    5230), (7310, -170, 1105)), 4, 0, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0429 : BasePool := (.leaf ⟨((1485,
    3780, 6180), (1692, -6315, 3456), (7044, 720, -2133)), 0, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0430 : BasePool := (.node gPool3p24_pool24Part0428
    gPool3p24_pool24Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0431 : BasePool := (.leaf ⟨((1293,
    -5220, -5076), (-5724, -3915, 2568), (-4500, 3480, -4725)), 0, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0432 : BasePool := (.leaf ⟨((5859, 0,
    -4512), (0, -7395, 0), (-4512, 0, -5859)), 0, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0433 : BasePool := (.node gPool3p24_pool24Part0431
    gPool3p24_pool24Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0434 : BasePool := (.node gPool3p24_pool24Part0430
    gPool3p24_pool24Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0435 : BasePool := (.leaf ⟨((-7265, 370,
    1330), (-686, 5215, -5198), (-1198, -5230, -5089)), 1, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0436 : BasePool := (.leaf ⟨((-7009, -2290,
    -562), (638, -145, -7366), (2270, -7030, 335)), 1, 2, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0437 : BasePool := (.node gPool3p24_pool24Part0435
    gPool3p24_pool24Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0438 : BasePool := (.leaf ⟨((-5215, -106,
    -5242), (4970, 2255, -4990), (1670, -7042, -1519)), 1, 6, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0439 : BasePool := (.leaf ⟨((1745, 5410,
    -4730), (6862, 191, 2750), (2134, -5038, -4975)), 4, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0440 : BasePool := (.node gPool3p24_pool24Part0438
    gPool3p24_pool24Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0441 : BasePool := (.node gPool3p24_pool24Part0437
    gPool3p24_pool24Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0442 : BasePool := (.node gPool3p24_pool24Part0434
    gPool3p24_pool24Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0443 : BasePool := (.node gPool3p24_pool24Part0427
    gPool3p24_pool24Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0444 : BasePool := (.node gPool3p24_pool24Part0412
    gPool3p24_pool24Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0445 : BasePool := (.leaf ⟨((-799, 4318, 5950), (-2750,
    5375, -4270), (-6818, -2674, 1025)), 4, 1,
    7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0446 : BasePool := (.leaf ⟨((-3377, 2114, 6230), (-5614,
    -4577, -1490), (3430, -5410, 3695)), 4, 1, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0447 : BasePool := (.node gPool3p24_pool24Part0445
    gPool3p24_pool24Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0448 : BasePool := (.leaf ⟨((847, -2890, -6754), (1670,
    -6545, 3010), (-7154, -1870, -97)), 4, 2, 2,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0449 : BasePool := (.leaf ⟨((2927, 3670, -5714), (4790,
    3295, 4570), (4814, -5510, -1073)), 4, 2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0450 : BasePool := (.node gPool3p24_pool24Part0448
    gPool3p24_pool24Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0451 : BasePool := (.node gPool3p24_pool24Part0447
    gPool3p24_pool24Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0452 : BasePool := (.leaf ⟨((4223, -1370, 5914), (6070,
    1055, -4090), (-86, 7190, 1727)), 4, 2, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0453 : BasePool := (.leaf ⟨((6511, -1798, -3010), (1190,
    7105, -1670), (3298, 986, 6545)), 4, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0454 : BasePool := (.node gPool3p24_pool24Part0452
    gPool3p24_pool24Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0455 : BasePool := (.leaf ⟨((-2431, -5942, 3670), (4250,
    1825, 5770), (-5542, 4006, 2815)), 4, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0456 : BasePool := (.leaf ⟨((145, 6998, -2386), (-5510,
    -1489, -4702), (-4930, 1870, 5185)), 4, 5, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0457 : BasePool := (.node gPool3p24_pool24Part0455
    gPool3p24_pool24Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0458 : BasePool := (.node gPool3p24_pool24Part0454
    gPool3p24_pool24Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0459 : BasePool := (.node gPool3p24_pool24Part0451
    gPool3p24_pool24Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0460 : BasePool := (.leaf ⟨((-3535, 3718, 5326), (1270,
    -5551, 4718), (6370, 3170, 2015)),
    4, 6, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0461 : BasePool := (.leaf ⟨((-1105, -6970, 2210), (6370,
    -2015, -3170), (3590, 1430, 6305)), 1, 0,
    6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0462 : BasePool := (.node gPool3p24_pool24Part0460
    gPool3p24_pool24Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0463 : BasePool := (.leaf ⟨((1105, 5110, 5230), (7310,
    -895,
    -670), (170, 5270, -5185)), 1, 0,
    17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0464 : BasePool := (.leaf ⟨((-4625, 50, -5770), (5270,
    -2975, -4250), (-2350, -6770, 1825)), 4, 0, 12,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0465 : BasePool := (.node gPool3p24_pool24Part0463
    gPool3p24_pool24Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0466 : BasePool := (.node gPool3p24_pool24Part0462
    gPool3p24_pool24Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0467 : BasePool := (.leaf ⟨((-1395, -7260, 180), (2724,
    -693, -6840), (6732, -1224, 2805)),
    0, 1, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0468 : BasePool := (.leaf ⟨((-6165, 4020, -720), (-3372,
    -4275, 5004), (2304, 4500, 5397)), 0, 2,
    16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0469 : BasePool := (.node gPool3p24_pool24Part0467
    gPool3p24_pool24Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0470 : BasePool := (.leaf ⟨((7293, -1224, 0), (-1080,
    -6435,
    -3480), (576, 3432, -6525)), 0, 4,
    12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0471 : BasePool := (.leaf ⟨((6435, -1080, 3480), (-1224,
    -7293, 0), (3432, -576, -6525)), 0, 4, 14,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0472 : BasePool := (.node gPool3p24_pool24Part0470
    gPool3p24_pool24Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0473 : BasePool := (.node gPool3p24_pool24Part0469
    gPool3p24_pool24Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0474 : BasePool := (.node gPool3p24_pool24Part0466
    gPool3p24_pool24Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0475 : BasePool := (.node gPool3p24_pool24Part0459
    gPool3p24_pool24Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0476 : BasePool := (.leaf ⟨((-765, 6120, 4080), (3096,
    -3453, 5760), (6672,
    2304, -2205)), 0, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0477 : BasePool := (.leaf ⟨((7155, -1260, -1380), (-180,
    4971, -5472), (1860, 5328,
    4779)), 0, 5, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0478 : BasePool := (.node gPool3p24_pool24Part0476
    gPool3p24_pool24Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0479 : BasePool := (.leaf ⟨((-2205, 6672, 2304), (4080,
    -765, 6120), (5760, 3096,
    -3453)), 0, 6, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0480 : BasePool := (.leaf ⟨((-2805, -6840, -180), (-6120,
    2421, 3372), (-3060, 1428,
    -6579)), 0, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0481 : BasePool := (.node gPool3p24_pool24Part0479
    gPool3p24_pool24Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0482 : BasePool := (.node gPool3p24_pool24Part0478
    gPool3p24_pool24Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0483 : BasePool := (.leaf ⟨((-5119, 1370, -5158), (-842,
    -7265, -1094),
    (-5270, -170, 5185)), 1, 3, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0484 : BasePool := (.leaf ⟨((-4961, 898, 5410), (-4930,
    2465, -4930), (-2402,
    -6914, -1055)), 1, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0485 : BasePool := (.node gPool3p24_pool24Part0483
    gPool3p24_pool24Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0486 : BasePool := (.leaf ⟨((5455, 622, 4954), (-4990,
    929,
    5378), (-170,
    -7310, 1105)), 1, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0487 : BasePool := (.leaf ⟨((-5777, -1090, -4486), (530,
    -7295, 1090), (-4586, 530,
    5777)), 4, 2, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0488 : BasePool := (.node gPool3p24_pool24Part0486
    gPool3p24_pool24Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0489 : BasePool := (.node gPool3p24_pool24Part0485
    gPool3p24_pool24Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0490 : BasePool := (.node gPool3p24_pool24Part0482
    gPool3p24_pool24Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0491 : BasePool := (.leaf ⟨((7313, -1034, 370), (134,
    3313,
    6610),
    (-1090, -6530, 3295)), 4, 4, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0492 : BasePool := (.leaf ⟨((1105, -7198, 1286), (2210,
    -911, -6998),
    (6970, 1430, 2015)), 4, 5, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0493 : BasePool := (.node gPool3p24_pool24Part0491
    gPool3p24_pool24Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0494 : BasePool := (.leaf ⟨((-5215, 106, 5242), (-4970,
    2255, -4990),
    (-1670, -7042, -1519)), 4, 6, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0495 : BasePool := (.leaf ⟨((4031, -5858, -2030), (5510,
    4495, -2030),
    (2842, -406, 6815)), 4, 4, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0496 : BasePool := (.node gPool3p24_pool24Part0494
    gPool3p24_pool24Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0497 : BasePool := (.node gPool3p24_pool24Part0493
    gPool3p24_pool24Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0498 : BasePool := (.leaf ⟨((-765, 7344, 408), (-4080,
    -765,
    6120), (6120, 408, 4131)), 0, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0499 : BasePool := (.leaf ⟨((1485, -4620, -5580), (-3780,
    4365, -4620),
    (6180, 3780, -1485)), 0, 0, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0500 : BasePool := (.node gPool3p24_pool24Part0498
    gPool3p24_pool24Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0501 : BasePool := (.leaf ⟨((2805, 6120, 3060), (-6120,
    3723, -1836),
    (-3060, -1836, 6477)), 0, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0502 : BasePool := (.leaf ⟨((5185, 3298, 4114), (1870,
    -6545, 2890), (4930,
    -986, -5423)), 1, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0503 : BasePool := (.node gPool3p24_pool24Part0501
    gPool3p24_pool24Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0504 : BasePool := (.node gPool3p24_pool24Part0500
    gPool3p24_pool24Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0505 : BasePool := (.node gPool3p24_pool24Part0497
    gPool3p24_pool24Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0506 : BasePool := (.node gPool3p24_pool24Part0490
    gPool3p24_pool24Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0507 : BasePool := (.node gPool3p24_pool24Part0475
    gPool3p24_pool24Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0508 : BasePool := (.node gPool3p24_pool24Part0444
    gPool3p24_pool24Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0509 : BasePool := (.node gPool3p24_pool24Part0381
    gPool3p24_pool24Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p24_pool24Part0510 : BasePool := (.node gPool3p24_pool24Part0254
    gPool3p24_pool24Part0509)

/-- Generated certificate root. -/
noncomputable def pool24 : BasePool := gPool3p24_pool24Part0510

theorem pool24_ok : poolValid 17 29 dirs17 dirs29 pool24 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
