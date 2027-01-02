/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p54 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool54` for the quad geo pool3p54 case. -/
noncomputable abbrev gPool3p54_pool54Part0000 : BasePool := (.leaf ⟨((-3953, -1090, -6154),
    (-2210,
    7055, 170), (5846, 1930, -4097)), 4, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0001 : BasePool := (.leaf ⟨((3281, 1870, 6358), (4642,
    4415,
    -3694), (-4730, 5630, 785)), 4, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0002 : BasePool := (.node gPool3p54_pool54Part0000
    gPool3p54_pool54Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0003 : BasePool := (.leaf ⟨((-4223, 5150, -3214), (2050,
    4895,
    5150), (5714, 2050, -4223)), 4, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0004 : BasePool := (.leaf ⟨((-2737, 5950, -3434), (-5410,
    -4145,
    -2870), (-4234, 1450, 5887)), 4, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0005 : BasePool := (.node gPool3p54_pool54Part0003
    gPool3p54_pool54Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0006 : BasePool := (.node gPool3p54_pool54Part0002
    gPool3p54_pool54Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0007 : BasePool := (.leaf ⟨((4561, 3290, 4802),
    (-4102, 6145, -314), (-4130, -2470, 5615)), 4, 3, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0008 : BasePool := (.leaf ⟨((-3631, 6070, 2158), (2042,
    -1265, 6994), (6110, 4030, -1055)), 4, 3, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0009 : BasePool := (.node gPool3p54_pool54Part0007
    gPool3p54_pool54Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0010 : BasePool := (.leaf ⟨((6271, 3890, -478), (1822,
    -2095, 6854), (3470, -5930, -2735)), 4, 3, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0011 : BasePool := (.leaf ⟨((3073, -3430, 5786), (-6250,
    895,
    3850), (-2486, -6490, -2527)), 4, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0012 : BasePool := (.node gPool3p54_pool54Part0010
    gPool3p54_pool54Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0013 : BasePool := (.node gPool3p54_pool54Part0009
    gPool3p54_pool54Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0014 : BasePool := (.node gPool3p54_pool54Part0006
    gPool3p54_pool54Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0015 : BasePool := (.leaf ⟨((4369, -5950,
    -442), (-658, -1025, 7294), (-5930, -4270, -1135)), 4, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0016 : BasePool := (.leaf ⟨((2129, -3950,
    5878), (3778, 5825, 2546), (-5990, 2270, 3695)), 4, 3, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0017 : BasePool := (.node gPool3p54_pool54Part0015
    gPool3p54_pool54Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0018 : BasePool := (.leaf ⟨((-5185, 3970,
    -3470), (3026, -1745, -6518), (-4318, -5990, -401)), 4, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0019 : BasePool := (.leaf ⟨((-1825, 2350,
    -6770), (6862, -1441, -2350), (-2066, -6862, -1825)), 4, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0020 : BasePool := (.node gPool3p54_pool54Part0018
    gPool3p54_pool54Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0021 : BasePool := (.node gPool3p54_pool54Part0017
    gPool3p54_pool54Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0022 : BasePool := (.leaf ⟨((6287, -1766, -3470), (-166,
    6463, -3590), (3890, 3130, 5455)), 4, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0023 : BasePool := (.leaf ⟨((-5983, 3694, 2290), (-4306,
    -5567, -2270), (590, -3170, 6655)), 4, 4, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0024 : BasePool := (.node gPool3p54_pool54Part0022
    gPool3p54_pool54Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0025 : BasePool := (.leaf ⟨((4847, 2254, 5110), (-4046,
    -3247, 5270), (3850, -6250, -895)), 4, 4, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0026 : BasePool := (.leaf ⟨((5423, 2686, -4250), (-4814,
    4577, -3250), (1450, 5150, 5105)), 4, 4, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0027 : BasePool := (.node gPool3p54_pool54Part0025
    gPool3p54_pool54Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0028 : BasePool := (.node gPool3p54_pool54Part0024
    gPool3p54_pool54Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0029 : BasePool := (.node gPool3p54_pool54Part0021
    gPool3p54_pool54Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0030 : BasePool := (.node gPool3p54_pool54Part0014
    gPool3p54_pool54Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0031 : BasePool := (.leaf ⟨((5633, -4394, -1910), (-106,
    2833, -6830), (4790, 5230, 2095)),
    4, 4, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0032 : BasePool := (.leaf ⟨((4625, -4586, 3502), (-5270,
    -5185, 170), (2350, -2602, -6511)), 4, 5,
    4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0033 : BasePool := (.node gPool3p54_pool54Part0031
    gPool3p54_pool54Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0034 : BasePool := (.leaf ⟨((-1025, 7322, -154), (3850,
    671,
    6278), (6230, 790, -3905)), 4, 5, 12,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0035 : BasePool := (.leaf ⟨((-3745, 6034, 2062), (3970,
    335,
    6230), (4990, 4262, -3409)), 4, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0036 : BasePool := (.node gPool3p54_pool54Part0034
    gPool3p54_pool54Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0037 : BasePool := (.node gPool3p54_pool54Part0033
    gPool3p54_pool54Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0038 : BasePool := (.leaf ⟨((1055, -7286, -698), (6070,
    1265, -4030), (4090, 2, 6161)), 4, 5, 16,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0039 : BasePool := (.leaf ⟨((2737, -6766, -1190), (5950,
    2975, -3230), (3434, 238, 6545)), 3, 4, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0040 : BasePool := (.node gPool3p54_pool54Part0038
    gPool3p54_pool54Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0041 : BasePool := (.leaf ⟨((2975, 5270, -4250), (2822,
    -5185, -4454), (-6154, 170, -4097)), 2, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0042 : BasePool := (.leaf ⟨((-799, -5950, 4318), (-7310,
    1105, 170), (-782, -4250, -6001)), 2, 2, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0043 : BasePool := (.node gPool3p54_pool54Part0041
    gPool3p54_pool54Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0044 : BasePool := (.node gPool3p54_pool54Part0040
    gPool3p54_pool54Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0045 : BasePool := (.node gPool3p54_pool54Part0037
    gPool3p54_pool54Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0046 : BasePool := (.leaf ⟨((-6239, 3298, -2210), (3502,
    6511, -170), (1870, -1190, -7055)),
    1, 1, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0047 : BasePool := (.leaf ⟨((799, 782, 7310), (4318,
    -6001,
    170), (5950, 4250, -1105)), 4, 1, 0,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0048 : BasePool := (.node gPool3p54_pool54Part0046
    gPool3p54_pool54Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0049 : BasePool := (.leaf ⟨((1105, -4250, 5950), (7250,
    -145, -1450), (950, 6050, 4145)), 1, 0, 11,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0050 : BasePool := (.leaf ⟨((981, -5700, 4608), (7260,
    1395,
    180), (-1008, 4500, 5781)), 0, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0051 : BasePool := (.node gPool3p54_pool54Part0049
    gPool3p54_pool54Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0052 : BasePool := (.node gPool3p54_pool54Part0048
    gPool3p54_pool54Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0053 : BasePool := (.leaf ⟨((-6579, -180, -3372), (3060,
    2805, -6120), (1428, -6840, -2421)), 0, 2,
    18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0054 : BasePool := (.leaf ⟨((-625, -5650, 4730), (-5270,
    -2975, -4250), (5150, -3730, -3775)), 1, 0, 15,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0055 : BasePool := (.node gPool3p54_pool54Part0053
    gPool3p54_pool54Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0056 : BasePool := (.leaf ⟨((1105, -7310, 170), (7190,
    1055,
    -1370), (1330, 370, 7265)), 2, 0, 13,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0057 : BasePool := (.leaf ⟨((1855, 3730, 6110), (5930,
    2735,
    -3470), (-4010, 5770, -2305)), 2, 0, 5,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0058 : BasePool := (.node gPool3p54_pool54Part0056
    gPool3p54_pool54Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0059 : BasePool := (.node gPool3p54_pool54Part0055
    gPool3p54_pool54Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0060 : BasePool := (.node gPool3p54_pool54Part0052
    gPool3p54_pool54Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0061 : BasePool := (.node gPool3p54_pool54Part0045
    gPool3p54_pool54Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0062 : BasePool := (.node gPool3p54_pool54Part0030
    gPool3p54_pool54Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0063 : BasePool := (.leaf ⟨((-545, -2630, 6890), (4130,
    5615, 2470),
    (-6110, 4030, 1055)), 2, 0, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0064 : BasePool := (.leaf ⟨((1265, -6070, 4030), (-4370,
    -3905, -4510),
    (5830, -1610, -4255)), 2, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0065 : BasePool := (.node gPool3p54_pool54Part0063
    gPool3p54_pool54Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0066 : BasePool := (.leaf ⟨((-2465, -4930, -4930), (3130,
    -5455,
    3890), (-6230, -790, 3905)), 4, 0, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0067 : BasePool := (.leaf ⟨((477, 2520, 6936), (936,
    -6915,
    2448),
    (7320, 720, -765)), 0, 2, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0068 : BasePool := (.node gPool3p54_pool54Part0066
    gPool3p54_pool54Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0069 : BasePool := (.node gPool3p54_pool54Part0065
    gPool3p54_pool54Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0070 : BasePool := (.leaf ⟨((-6645, 180, -3240), (972,
    7155,
    -1596), (3096, -1860, -6453)), 0, 3, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0071 : BasePool := (.leaf ⟨((405, 3060, -6720), (7380,
    51,
    468),
    (240, -6732, -3051)), 0, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0072 : BasePool := (.node gPool3p54_pool54Part0070
    gPool3p54_pool54Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0073 : BasePool := (.leaf ⟨((271, -2822, -6830), (4730,
    -5185, 2330),
    (-5678, -4454, 1615)), 1, 1, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0074 : BasePool := (.leaf ⟨((1105, -2210, 6970), (-7198,
    911, 1430), (-1286,
    -6998, -2015)), 1, 1, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0075 : BasePool := (.node gPool3p54_pool54Part0073
    gPool3p54_pool54Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0076 : BasePool := (.node gPool3p54_pool54Part0072
    gPool3p54_pool54Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0077 : BasePool := (.node gPool3p54_pool54Part0069
    gPool3p54_pool54Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0078 : BasePool := (.leaf ⟨((7217, 1406, -790), (94,
    -3983, -6230), (-1610, 6070, -3905)), 1, 1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0079 : BasePool := (.leaf ⟨((6545, -2290, 2570), (238,
    5809,
    4570), (-3434, -3962, 5215)), 1, 1, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0080 : BasePool := (.node gPool3p54_pool54Part0078
    gPool3p54_pool54Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0081 : BasePool := (.leaf ⟨((5809, -4310, -1538), (4538,
    5105, 2834), (-590, -3170, 6655)), 1, 2, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0082 : BasePool := (.leaf ⟨((1007, -4570, 5726), (6650,
    -1855,
    -2650), (3074, 5510, 3857)), 1, 2, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0083 : BasePool := (.node gPool3p54_pool54Part0081
    gPool3p54_pool54Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0084 : BasePool := (.node gPool3p54_pool54Part0080
    gPool3p54_pool54Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0085 : BasePool := (.leaf ⟨((-337, -3250, -6634),
    (-7310, 1105, -170), (1066, 6550, -3263)), 1, 3, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0086 : BasePool := (.leaf ⟨((4705, 286, 5698), (1870,
    -7055, -1190), (5390, 2198, -4561)), 1, 5, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0087 : BasePool := (.node gPool3p54_pool54Part0085
    gPool3p54_pool54Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0088 : BasePool := (.leaf ⟨((3377, -5614, 3430),
    (-2114, -4577, -5410), (6230, 1490, -3695)), 2, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0089 : BasePool := (.leaf ⟨((-4625, -5270, -2350),
    (-4646, 1615, 5522), (-3422, 4930, -4321)), 2, 2, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0090 : BasePool := (.node gPool3p54_pool54Part0088
    gPool3p54_pool54Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0091 : BasePool := (.node gPool3p54_pool54Part0087
    gPool3p54_pool54Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0092 : BasePool := (.node gPool3p54_pool54Part0084
    gPool3p54_pool54Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0093 : BasePool := (.node gPool3p54_pool54Part0077
    gPool3p54_pool54Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0094 : BasePool := (.leaf ⟨((-2591, 3010, -6238), (3262,
    -5345, -3934), (-6110, -4130, 545)), 2, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0095 : BasePool := (.leaf ⟨((-6815, -2030, 2030), (-2254,
    545, -7022), (1778, -7090, -1121)), 2, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0096 : BasePool := (.node gPool3p54_pool54Part0094
    gPool3p54_pool54Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0097 : BasePool := (.leaf ⟨((5375, 4730, -1850), (1766,
    785,
    7138), (4762, -5630, -559)), 2, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0098 : BasePool := (.leaf ⟨((-5887, 4466, -290), (4066,
    5137, -3430), (-1870, -2890, -6545)), 2, 4, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0099 : BasePool := (.node gPool3p54_pool54Part0097
    gPool3p54_pool54Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0100 : BasePool := (.node gPool3p54_pool54Part0096
    gPool3p54_pool54Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0101 : BasePool := (.leaf ⟨((3695, -4090, 4930), (5990,
    4223, -986), (-2270, 4486, 5423)), 2, 5, 4,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0102 : BasePool := (.leaf ⟨((-5825, 2270, -3950), (2914,
    6785, -398), (3502, -1870, -6239)), 3, 2, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0103 : BasePool := (.node gPool3p54_pool54Part0101
    gPool3p54_pool54Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0104 : BasePool := (.leaf ⟨((-1951, -782, -7090), (2210,
    -7055, 170), (-6782, -2074, 2095)), 3, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0105 : BasePool := (.leaf ⟨((7217, 994, -1270), (706,
    -7183,
    -1610), (-1450, 1450, -7105)), 3, 4, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0106 : BasePool := (.node gPool3p54_pool54Part0104
    gPool3p54_pool54Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0107 : BasePool := (.node gPool3p54_pool54Part0103
    gPool3p54_pool54Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0108 : BasePool := (.node gPool3p54_pool54Part0100
    gPool3p54_pool54Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0109 : BasePool := (.leaf ⟨((-5345, 4046, -3122), (-2030,
    2465, 6670), (4690, 5678, -671)),
    3, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0110 : BasePool := (.leaf ⟨((-3247, -5270, -4046), (6250,
    -895, -3850), (2254, -5110, 4847)), 4, 2,
    14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0111 : BasePool := (.node gPool3p54_pool54Part0109
    gPool3p54_pool54Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0112 : BasePool := (.leaf ⟨((385, 470, 7370), (3434,
    -6545,
    238), (6538, 3410, -559)), 4, 3, 12,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0113 : BasePool := (.leaf ⟨((-2017, -1694, 6910), (-7106,
    833, -1870), (-350, -7150, -1855)), 4, 4, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0114 : BasePool := (.node gPool3p54_pool54Part0112
    gPool3p54_pool54Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0115 : BasePool := (.node gPool3p54_pool54Part0111
    gPool3p54_pool54Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0116 : BasePool := (.leaf ⟨((2465, 4930, 4930), (-898,
    -4961, 5410), (6914, -2402, -1055)), 4, 4,
    12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0117 : BasePool := (.leaf ⟨((-2465, 4930, 4930), (-4118,
    -5249, 3190), (5626, -1682, 4495)), 1, 1, 13,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0118 : BasePool := (.node gPool3p54_pool54Part0116
    gPool3p54_pool54Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0119 : BasePool := (.leaf ⟨((1105, -5950, -4250), (-7310,
    -799, -782), (170, 4318, -6001)), 3, 5, 0,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0120 : BasePool := (.leaf ⟨((895, -5270, -5110), (670,
    5185,
    -5230), (7310, 170, 1105)), 2, 0, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0121 : BasePool := (.node gPool3p54_pool54Part0119
    gPool3p54_pool54Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0122 : BasePool := (.node gPool3p54_pool54Part0118
    gPool3p54_pool54Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0123 : BasePool := (.node gPool3p54_pool54Part0115
    gPool3p54_pool54Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0124 : BasePool := (.node gPool3p54_pool54Part0108
    gPool3p54_pool54Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0125 : BasePool := (.node gPool3p54_pool54Part0093
    gPool3p54_pool54Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0126 : BasePool := (.node gPool3p54_pool54Part0062
    gPool3p54_pool54Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0127 : BasePool := (.leaf ⟨((-6785, -1430, 2570), (2270,
    -6655, 2290),
    (1870, 2890, 6545)), 2, 0, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0128 : BasePool := (.leaf ⟨((3281, -1342, -6490), (-1870,
    -7135, 530),
    (-6358, 1406, -3505)), 1, 1, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0129 : BasePool := (.node gPool3p54_pool54Part0127
    gPool3p54_pool54Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0130 : BasePool := (.leaf ⟨((191, -6862, -2750), (-5410,
    1745,
    -4730), (5038, 2134, -4975)), 2, 1, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0131 : BasePool := (.leaf ⟨((5825, 4550, -230), (4522,
    -5729, 1190),
    (554, -1078, -7295)), 2, 1, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0132 : BasePool := (.node gPool3p54_pool54Part0130
    gPool3p54_pool54Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0133 : BasePool := (.node gPool3p54_pool54Part0129
    gPool3p54_pool54Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0134 : BasePool := (.leaf ⟨((3295, 5878, -3046), (-5510,
    4321, 2378), (3670, 1210, 6305)), 2, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0135 : BasePool := (.leaf ⟨((-6335, -3394, -1742),
    (-3230,
    2975,
    5950), (-2030, 5858, -4031)), 3, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0136 : BasePool := (.node gPool3p54_pool54Part0134
    gPool3p54_pool54Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0137 : BasePool := (.leaf ⟨((6545, -2918, 1826), (-1190,
    -5599, -4682), (3230, 3850, -5425)), 3, 5, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0138 : BasePool := (.leaf ⟨((5423, 4930, -986), (3190,
    -4495,
    -4930), (-3886, 3190, -5423)), 4, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0139 : BasePool := (.node gPool3p54_pool54Part0137
    gPool3p54_pool54Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0140 : BasePool := (.node gPool3p54_pool54Part0136
    gPool3p54_pool54Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0141 : BasePool := (.node gPool3p54_pool54Part0133
    gPool3p54_pool54Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0142 : BasePool := (.leaf ⟨((-6641, 3190,
    -638), (-638, 145, 7366), (3190, 6670, 145)), 1, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0143 : BasePool := (.leaf ⟨((4031, -5858, 2030),
    (5510, 4495, 2030), (-2842, 406, 6815)), 3, 4, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0144 : BasePool := (.node gPool3p54_pool54Part0142
    gPool3p54_pool54Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0145 : BasePool := (.leaf ⟨((-3573, -4536, 4620),
    (-2520, 5835, 3780), (-5964, 252, -4365)), 0, 4, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0146 : BasePool := (.leaf ⟨((4625, -5270, -2350), (50,
    -2975, 6770), (-5770, -4250, -1825)), 3, 0, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0147 : BasePool := (.node gPool3p54_pool54Part0145
    gPool3p54_pool54Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0148 : BasePool := (.node gPool3p54_pool54Part0144
    gPool3p54_pool54Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0149 : BasePool := (.leaf ⟨((1105, 4250,
    -5950), (-7250, -145, -1450), (-950, 6050, 4145)), 4, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0150 : BasePool := (.leaf ⟨((-3555, -5040,
    4080), (-1584, -3837, -6120), (6288, -3816, 765)), 0, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0151 : BasePool := (.node gPool3p54_pool54Part0149
    gPool3p54_pool54Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0152 : BasePool := (.leaf ⟨((7125, 1980,
    0), (-1188, 4275, 5916), (1584, -5700, 4437)), 0, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0153 : BasePool := (.leaf ⟨((-2805, 6840, -180),
    (1224, 693, 7260), (6732, 2724, -1395)), 0, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0154 : BasePool := (.node gPool3p54_pool54Part0152
    gPool3p54_pool54Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0155 : BasePool := (.node gPool3p54_pool54Part0151
    gPool3p54_pool54Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0156 : BasePool := (.node gPool3p54_pool54Part0148
    gPool3p54_pool54Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0157 : BasePool := (.node gPool3p54_pool54Part0141
    gPool3p54_pool54Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0158 : BasePool := (.leaf ⟨((-2431, 6890, 1142), (442,
    -1055, 7306), (6970, 2470, -65)), 1, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0159 : BasePool := (.leaf ⟨((-6385,
    2030, -3130), (3598, 1711, -6230), (-986, -6902, -2465)), 1, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0160 : BasePool := (.node gPool3p54_pool54Part0158
    gPool3p54_pool54Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0161 : BasePool := (.leaf ⟨((335,
    -7030, -2270), (7366, 145, 638), (-562, -2290, 7009)), 2, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0162 : BasePool := (.leaf ⟨((-671, -7322,
    -790), (-3850, 1025, -6230), (6278, -154, -3905)), 2, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0163 : BasePool := (.node gPool3p54_pool54Part0161
    gPool3p54_pool54Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0164 : BasePool := (.node gPool3p54_pool54Part0160
    gPool3p54_pool54Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0165 : BasePool := (.leaf ⟨((-4607, -5474, -1870),
    (-5774,
    4207, 1910), (-350, 2650, -6895)), 2, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0166 : BasePool := (.leaf ⟨((-1969, -3590, 6158), (-2858,
    -5455, -4094), (6530, -3470, 65)), 3, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0167 : BasePool := (.node gPool3p54_pool54Part0165
    gPool3p54_pool54Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0168 : BasePool := (.leaf ⟨((6433, 3410, -1294), (-3230,
    6545, 1190), (1694, -470, 7183)), 4, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0169 : BasePool := (.leaf ⟨((-4625, -2806, 5042), (-5770,
    2305, -4010), (-50, -6442, -3631)), 4, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0170 : BasePool := (.node gPool3p54_pool54Part0168
    gPool3p54_pool54Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0171 : BasePool := (.node gPool3p54_pool54Part0167
    gPool3p54_pool54Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0172 : BasePool := (.node gPool3p54_pool54Part0164
    gPool3p54_pool54Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0173 : BasePool := (.leaf ⟨((-4945, 1442, 5306), (4690,
    4831, 3058), (-2870, 5410, -4145)), 1, 5,
    15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0174 : BasePool := (.leaf ⟨((-2801, 3382, -5950), (-6650,
    175, 3230), (1618, 6574, 2975)), 2, 1, 4,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0175 : BasePool := (.node gPool3p54_pool54Part0173
    gPool3p54_pool54Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0176 : BasePool := (.leaf ⟨((1343, -6970, 2074), (-7174,
    -1615, -782), (1190, -1870, -7055)), 2, 2,
    0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0177 : BasePool := (.leaf ⟨((765, 7320, 720), (6936,
    -477,
    -2520), (-2448, 936, -6915)), 0, 1, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0178 : BasePool := (.node gPool3p54_pool54Part0176
    gPool3p54_pool54Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0179 : BasePool := (.node gPool3p54_pool54Part0175
    gPool3p54_pool54Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0180 : BasePool := (.leaf ⟨((2133, 6180, -3456), (7044,
    -1485, 1692), (720, -3780, -6315)), 0, 2,
    13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0181 : BasePool := (.leaf ⟨((3915, -6180, 1080), (5220,
    3915, 3480), (-3480, -1080, 6435)), 0, 0, 7,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0182 : BasePool := (.node gPool3p54_pool54Part0180
    gPool3p54_pool54Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0183 : BasePool := (.leaf ⟨((1343, 6970, -2074), (7174,
    -1615, -782), (-1190, -1870, -7055)), 3, 3,
    0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0184 : BasePool := (.leaf ⟨((1265, 6070, -4030), (4370,
    -3905, -4510), (-5830, -1610, -4255)), 3, 0, 7,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0185 : BasePool := (.node gPool3p54_pool54Part0183
    gPool3p54_pool54Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0186 : BasePool := (.node gPool3p54_pool54Part0182
    gPool3p54_pool54Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0187 : BasePool := (.node gPool3p54_pool54Part0179
    gPool3p54_pool54Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0188 : BasePool := (.node gPool3p54_pool54Part0172
    gPool3p54_pool54Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0189 : BasePool := (.node gPool3p54_pool54Part0157
    gPool3p54_pool54Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0190 : BasePool := (.leaf ⟨((-6145, 3470, -2210), (2470,
    -65, -6970),
    (-3290, -6530, -1105)), 2, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0191 : BasePool := (.leaf ⟨((-4149, -5832, 1860), (2232,
    651, 7020),
    (-5700, 4500, 1395)), 0, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0192 : BasePool := (.node gPool3p54_pool54Part0190
    gPool3p54_pool54Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0193 : BasePool := (.leaf ⟨((-673, 6986, -2330), (-4886,
    1327,
    5390), (5510, 2030, 4495)), 2, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0194 : BasePool := (.leaf ⟨((-3857, -6110, 1574), (2030,
    545, 7090),
    (-5974, 4130, 1393)), 2, 2, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0195 : BasePool := (.node gPool3p54_pool54Part0193
    gPool3p54_pool54Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0196 : BasePool := (.node gPool3p54_pool54Part0192
    gPool3p54_pool54Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0197 : BasePool := (.leaf ⟨((7297, 154, 1190), (-154,
    -7153,
    1870), (1190, -1870, -7055)), 2, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0198 : BasePool := (.leaf ⟨((2513, -5930, -3634), (1610,
    4255, -5830),
    (6766, 1190, 2737)), 3, 3, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0199 : BasePool := (.node gPool3p54_pool54Part0197
    gPool3p54_pool54Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0200 : BasePool := (.leaf ⟨((-5425, 3850, 3230), (4682,
    5599, 1190),
    (-1826, 2918, -6545)), 3, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0201 : BasePool := (.leaf ⟨((4145, -2870, -5410), (-1450,
    5887, -4234),
    (5950, 3434, 2737)), 3, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0202 : BasePool := (.node gPool3p54_pool54Part0200
    gPool3p54_pool54Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0203 : BasePool := (.node gPool3p54_pool54Part0199
    gPool3p54_pool54Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0204 : BasePool := (.node gPool3p54_pool54Part0196
    gPool3p54_pool54Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0205 : BasePool := (.leaf ⟨((-3857, 3074, 5510),
    (-5726, 1007, -4570), (-2650, -6650, 1855)), 4, 1, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0206 : BasePool := (.leaf ⟨((7247, -230, -1454),
    (1450, -145, 7250), (-254, -7390, -97)), 4, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0207 : BasePool := (.node gPool3p54_pool54Part0205
    gPool3p54_pool54Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0208 : BasePool := (.leaf ⟨((-625, -4730, 5650),
    (7306, -1135, -142), (958, 5570, 4769)), 4, 2, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0209 : BasePool := (.leaf ⟨((1073, -5510, -4814), (5930,
    3505, -2690), (4286, -3470, 4927)), 4, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0210 : BasePool := (.node gPool3p54_pool54Part0208
    gPool3p54_pool54Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0211 : BasePool := (.node gPool3p54_pool54Part0207
    gPool3p54_pool54Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0212 : BasePool := (.leaf ⟨((-1615, -6698,
    2686), (2330, -3089, -6302), (6830, -530, 2785)), 4, 5, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0213 : BasePool := (.leaf ⟨((6415, 3122, 1946),
    (1330, 1679, -7078), (-3430, 6490, 895)), 4, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0214 : BasePool := (.node gPool3p54_pool54Part0212
    gPool3p54_pool54Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0215 : BasePool := (.leaf ⟨((-4415, -5930, 170),
    (-1882, 1601, 6970), (-5626, 4118, -2465)), 2, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0216 : BasePool := (.leaf ⟨((-895, 670, 7310), (-926,
    7295, -782), (-7282, -1010, -799)), 3, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0217 : BasePool := (.node gPool3p54_pool54Part0215
    gPool3p54_pool54Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0218 : BasePool := (.node gPool3p54_pool54Part0214
    gPool3p54_pool54Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0219 : BasePool := (.node gPool3p54_pool54Part0211
    gPool3p54_pool54Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0220 : BasePool := (.node gPool3p54_pool54Part0204
    gPool3p54_pool54Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0221 : BasePool := (.leaf ⟨((3915, 4068, -4776), (-5220,
    5235, 180), (3480, 3276, 5643)), 0, 5, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0222 : BasePool := (.leaf ⟨((1519,
    -5858, 4250), (-2590, -4495, -5270), (6758, -406, -2975)), 2, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0223 : BasePool := (.node gPool3p54_pool54Part0221
    gPool3p54_pool54Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0224 : BasePool := (.leaf ⟨((-145, 5510, 4930), (-3422,
    4321, -4930), (-6554, -2378, 2465)), 2, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0225 : BasePool := (.leaf ⟨((2975, -238, 6766), (50,
    7391,
    238), (-6770, -50, 2975)), 2, 5, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0226 : BasePool := (.node gPool3p54_pool54Part0224
    gPool3p54_pool54Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0227 : BasePool := (.node gPool3p54_pool54Part0223
    gPool3p54_pool54Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0228 : BasePool := (.leaf ⟨((-895, -3850, 6250), (-6490,
    -2527, -2486), (3430, -5786, -3073)), 2, 5, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0229 : BasePool := (.leaf ⟨((5615, 2470, 4130), (-4030,
    -1055, 6110), (2630, -6890, 545)), 3, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0230 : BasePool := (.node gPool3p54_pool54Part0228
    gPool3p54_pool54Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0231 : BasePool := (.leaf ⟨((6915, -2520, -720), (-2088,
    -6525, 2784), (-1584, -2400, -6813)), 0, 3, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0232 : BasePool := (.leaf ⟨((3213, -84, 6660), (5100,
    -4725,
    -2520), (4284, 5688, -1995)), 0, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0233 : BasePool := (.node gPool3p54_pool54Part0231
    gPool3p54_pool54Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0234 : BasePool := (.node gPool3p54_pool54Part0230
    gPool3p54_pool54Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0235 : BasePool := (.node gPool3p54_pool54Part0227
    gPool3p54_pool54Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0236 : BasePool := (.leaf ⟨((-881, 7342, 70), (6770, 785,
    2870), (2842, 406, -6815)), 1, 1,
    7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0237 : BasePool := (.leaf ⟨((-7183, -994, -1450), (-706,
    7217, -1450), (1610, -1270, -7105)), 1, 1, 13,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0238 : BasePool := (.node gPool3p54_pool54Part0236
    gPool3p54_pool54Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0239 : BasePool := (.leaf ⟨((2689, -6650, 1798), (6698,
    2975, 986), (-1610, 1270, 7105)), 1, 3, 13,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0240 : BasePool := (.leaf ⟨((-4097, 5746, -2210), (-4654,
    -1153, 5630), (4030, 4510, 4255)), 1, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0241 : BasePool := (.node gPool3p54_pool54Part0239
    gPool3p54_pool54Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0242 : BasePool := (.node gPool3p54_pool54Part0238
    gPool3p54_pool54Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0243 : BasePool := (.leaf ⟨((2975, -6766, -238), (6770,
    2975, 50), (50, -238, 7391)), 1, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0244 : BasePool := (.leaf ⟨((-1855, -1870, -6910),
    (-7150,
    833, 1694), (350, 7106, -2017)), 1, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0245 : BasePool := (.node gPool3p54_pool54Part0243
    gPool3p54_pool54Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0246 : BasePool := (.leaf ⟨((-1105, -5950, 4250), (1330,
    4063, 6034), (-7190, 1666, 463)), 1, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0247 : BasePool := (.leaf ⟨((-3745, 6374, 182), (-5270,
    -2975, -4250), (-3590, -2282, 6049)), 1, 5, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0248 : BasePool := (.node gPool3p54_pool54Part0246
    gPool3p54_pool54Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0249 : BasePool := (.node gPool3p54_pool54Part0245
    gPool3p54_pool54Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0250 : BasePool := (.node gPool3p54_pool54Part0242
    gPool3p54_pool54Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0251 : BasePool := (.node gPool3p54_pool54Part0235
    gPool3p54_pool54Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0252 : BasePool := (.node gPool3p54_pool54Part0220
    gPool3p54_pool54Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0253 : BasePool := (.node gPool3p54_pool54Part0189
    gPool3p54_pool54Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0254 : BasePool := (.node gPool3p54_pool54Part0126
    gPool3p54_pool54Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0255 : BasePool := (.leaf ⟨((6545, -2890, 1870), (682,
    -2849,
    -6790), (3374, 6182, -2255)), 2, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0256 : BasePool := (.leaf ⟨((5537, -4610, -1666), (2290,
    4655, -5270),
    (4334, 3430, 4913)), 3, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0257 : BasePool := (.node gPool3p54_pool54Part0255
    gPool3p54_pool54Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0258 : BasePool := (.leaf ⟨((1727, -86, 7190), (5914,
    4223,
    -1370),
    (-4090, 6070, 1055)), 3, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0259 : BasePool := (.leaf ⟨((5423, 2686, 4250), (3886,
    1727,
    -6050), (-3190,
    6670, -145)), 3, 4, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0260 : BasePool := (.node gPool3p54_pool54Part0258
    gPool3p54_pool54Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0261 : BasePool := (.node gPool3p54_pool54Part0257
    gPool3p54_pool54Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0262 : BasePool := (.leaf ⟨((1777, -4786, 5350), (-6914,
    -2623,
    -50), (1930, -4990, -5105)), 3, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0263 : BasePool := (.leaf ⟨((5345, 3262, -3934), (3010,
    2591, 6238),
    (4130, -6110, 545)), 3, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0264 : BasePool := (.node gPool3p54_pool54Part0262
    gPool3p54_pool54Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0265 : BasePool := (.leaf ⟨((-5999, 3818, 2030), (-230,
    3185, -6670),
    (-4318, -5474, -2465)), 4, 1, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0266 : BasePool := (.leaf ⟨((5263, -4690, 2234), (-3010,
    -5345, -4130),
    (4234, 2030, -5713)), 4, 2, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0267 : BasePool := (.node gPool3p54_pool54Part0265
    gPool3p54_pool54Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0268 : BasePool := (.node gPool3p54_pool54Part0264
    gPool3p54_pool54Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0269 : BasePool := (.node gPool3p54_pool54Part0261
    gPool3p54_pool54Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0270 : BasePool := (.leaf ⟨((-6239, -3298, 2210),
    (2210, -6305, -3170), (3298, -2014, 6305)), 4, 4, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0271 : BasePool := (.leaf ⟨((2575, 2270, 6550), (4550,
    -5825, 230), (5230, 3950, -3425)), 3, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0272 : BasePool := (.node gPool3p54_pool54Part0270
    gPool3p54_pool54Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0273 : BasePool := (.leaf ⟨((-5185, 170, 5270), (3470,
    -5455, 3590), (3970, 4990, 3745)), 1, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0274 : BasePool := (.leaf ⟨((-6579, -2028, -2700), (1428,
    -7029, 1800), (-3060, 1080, 6645)), 0, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0275 : BasePool := (.node gPool3p54_pool54Part0273
    gPool3p54_pool54Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0276 : BasePool := (.node gPool3p54_pool54Part0272
    gPool3p54_pool54Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0277 : BasePool := (.leaf ⟨((1035, 5748,
    -4536), (4020, -4275, -4500), (-6120, -1836, -3723)), 0, 5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0278 : BasePool := (.leaf ⟨((3051, 6720,
    468), (240, 405, -7380), (-6732, 3060, -51)), 0, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0279 : BasePool := (.node gPool3p54_pool54Part0277
    gPool3p54_pool54Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0280 : BasePool := (.leaf ⟨((6645, -972,
    -3096), (180, 7155, -1860), (3240, 1596, 6453)), 0, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0281 : BasePool := (.leaf ⟨((6895, 350, 2650),
    (1870, 4607, -5474), (-1910, 5774, 4207)), 3, 5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0282 : BasePool := (.node gPool3p54_pool54Part0280
    gPool3p54_pool54Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0283 : BasePool := (.node gPool3p54_pool54Part0279
    gPool3p54_pool54Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0284 : BasePool := (.node gPool3p54_pool54Part0276
    gPool3p54_pool54Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0285 : BasePool := (.node gPool3p54_pool54Part0269
    gPool3p54_pool54Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0286 : BasePool := (.leaf ⟨((-145, 1450, -7250), (-2630,
    6767, 1406), (6910, 2606, 383)), 4, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0287 : BasePool := (.leaf ⟨((7105, 2050, 50), (1450,
    -4895,
    -5350), (-1450, 5150, -5105)), 2, 0, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0288 : BasePool := (.node gPool3p54_pool54Part0286
    gPool3p54_pool54Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0289 : BasePool := (.leaf ⟨((-6463, 2666, -2410), (3466,
    3313, -5630), (-950, -6050, -4145)), 1, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0290 : BasePool := (.leaf ⟨((-3185, 4186, 5198), (-230,
    -5825, 4550), (6670, 1798, 2639)), 2, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0291 : BasePool := (.node gPool3p54_pool54Part0289
    gPool3p54_pool54Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0292 : BasePool := (.node gPool3p54_pool54Part0288
    gPool3p54_pool54Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0293 : BasePool := (.leaf ⟨((-7265, 994, -958), (-1330,
    -6415, 3430), (-370, 3542, 6481)), 2, 5, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0294 : BasePool := (.leaf ⟨((1135, 5570, -4730), (-142,
    -4769, -5650), (-7306, 958, -625)), 3, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0295 : BasePool := (.node gPool3p54_pool54Part0293
    gPool3p54_pool54Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0296 : BasePool := (.leaf ⟨((-145, -3190, 6670), (-638,
    -6641, -3190), (7366, -638, -145)), 2, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0297 : BasePool := (.leaf ⟨((-4705, 4730, -3190), (-1870,
    -5185, -4930), (-5390, -2330, 4495)), 1, 0, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0298 : BasePool := (.node gPool3p54_pool54Part0296
    gPool3p54_pool54Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0299 : BasePool := (.node gPool3p54_pool54Part0295
    gPool3p54_pool54Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0300 : BasePool := (.node gPool3p54_pool54Part0292
    gPool3p54_pool54Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0301 : BasePool := (.leaf ⟨((1395, -7260, -180), (5700,
    981,
    4608), (-4500, -1008, 5781)), 0, 5,
    14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0302 : BasePool := (.leaf ⟨((4223, -4090, -4486), (5990,
    3695, 2270), (986, -4930, 5423)), 1, 2, 11,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0303 : BasePool := (.node gPool3p54_pool54Part0301
    gPool3p54_pool54Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0304 : BasePool := (.leaf ⟨((-2273, -7030, 314), (1450,
    -145, 7250), (-6886, 2290, 1423)), 4, 3, 8,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0305 : BasePool := (.leaf ⟨((-2095, -6830, 1910), (-6970,
    1615, -1870), (1310, -2330, -6895)), 3, 0, 14,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0306 : BasePool := (.node gPool3p54_pool54Part0304
    gPool3p54_pool54Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0307 : BasePool := (.node gPool3p54_pool54Part0303
    gPool3p54_pool54Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0308 : BasePool := (.leaf ⟨((-2805, -6840, 180), (-1224,
    693, 7260), (-6732, 2724, -1395)),
    0, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0309 : BasePool := (.leaf ⟨((-799, 3218, -6610), (-7310,
    -1055, 370), (-782, 6574, 3295)), 1, 1,
    18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0310 : BasePool := (.node gPool3p54_pool54Part0308
    gPool3p54_pool54Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0311 : BasePool := (.leaf ⟨((-1825, -5770, 4250), (6826,
    -2735, -782), (2182, 3730, 6001)), 1,
    2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0312 : BasePool := (.leaf ⟨((6385, -3470, -1370), (254,
    -2305, 7022), (-3722, -6110, -1871)), 1, 2, 10,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0313 : BasePool := (.node gPool3p54_pool54Part0311
    gPool3p54_pool54Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0314 : BasePool := (.node gPool3p54_pool54Part0310
    gPool3p54_pool54Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0315 : BasePool := (.node gPool3p54_pool54Part0307
    gPool3p54_pool54Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0316 : BasePool := (.node gPool3p54_pool54Part0300
    gPool3p54_pool54Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0317 : BasePool := (.node gPool3p54_pool54Part0285
    gPool3p54_pool54Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0318 : BasePool := (.leaf ⟨((-2639, 1798, -6670), (-4970,
    4465,
    3170), (4798, 5614, -385)), 2, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0319 : BasePool := (.leaf ⟨((145, 1450, 7250), (-230,
    -7247,
    1454),
    (7390, -254, -97)), 2, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0320 : BasePool := (.node gPool3p54_pool54Part0318
    gPool3p54_pool54Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0321 : BasePool := (.leaf ⟨((1903, 4370, -5654), (5150,
    -4895, -2050),
    (-4954, -3410, -4303)), 3, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0322 : BasePool := (.leaf ⟨((-463, -7190, 1666), (4250,
    1105, 5950),
    (-6034, 1330, 4063)), 4, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0323 : BasePool := (.node gPool3p54_pool54Part0321
    gPool3p54_pool54Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0324 : BasePool := (.node gPool3p54_pool54Part0320
    gPool3p54_pool54Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0325 : BasePool := (.leaf ⟨((-2465, -986, 6902), (-2030,
    7105, 290), (-6670, -1798, -2639)), 2, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0326 : BasePool := (.leaf ⟨((765, 4080, 6120), (720,
    -6165,
    4020), (7320, 180, -1035)), 0, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0327 : BasePool := (.node gPool3p54_pool54Part0325
    gPool3p54_pool54Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0328 : BasePool := (.leaf ⟨((-4369, -5542, 2210), (3190,
    145,
    6670), (-5042, 4894, 2305)), 1, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0329 : BasePool := (.leaf ⟨((2735, 3730, -5770), (-6334,
    3775, -562),
    (2662, 5150, 4591)), 3, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0330 : BasePool := (.node gPool3p54_pool54Part0328
    gPool3p54_pool54Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0331 : BasePool := (.node gPool3p54_pool54Part0327
    gPool3p54_pool54Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0332 : BasePool := (.node gPool3p54_pool54Part0324
    gPool3p54_pool54Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0333 : BasePool := (.leaf ⟨((2465, -986, 6902), (6230,
    -2975, -2650), (3130, 6698, -161)), 3, 5, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0334 : BasePool := (.leaf ⟨((3247, -4930, 4454), (6050,
    145,
    -4250), (2746, 5510, 4097)), 4, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0335 : BasePool := (.node gPool3p54_pool54Part0333
    gPool3p54_pool54Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0336 : BasePool := (.leaf ⟨((2575, -2270, -6550), (-4550,
    -5825, 230), (-5230, 3950, -3425)), 2, 0, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0337 : BasePool := (.leaf ⟨((5999, 230, -4318), (3818,
    3185,
    5474), (2030, -6670, 2465)), 1, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0338 : BasePool := (.node gPool3p54_pool54Part0336
    gPool3p54_pool54Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0339 : BasePool := (.node gPool3p54_pool54Part0335
    gPool3p54_pool54Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0340 : BasePool := (.leaf ⟨((2465, -4930, -4930),
    (1234, 5455, -4838), (6862, 790, 2641)), 1, 2, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0341 : BasePool := (.leaf ⟨((7395, 0, 0), (0, -867,
    7344), (0, -7344, -867)), 0, 5, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0342 : BasePool := (.node gPool3p54_pool54Part0340
    gPool3p54_pool54Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0343 : BasePool := (.leaf ⟨((4895, 3410, -4370), (2890,
    -6545,
    -1870), (-4730, -470, -5665)), 2, 0, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0344 : BasePool := (.leaf ⟨((-3775, 4730, -4250), (-106,
    4895,
    5542), (6358, 2890, -2431)), 2, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0345 : BasePool := (.node gPool3p54_pool54Part0343
    gPool3p54_pool54Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0346 : BasePool := (.node gPool3p54_pool54Part0342
    gPool3p54_pool54Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0347 : BasePool := (.node gPool3p54_pool54Part0339
    gPool3p54_pool54Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0348 : BasePool := (.node gPool3p54_pool54Part0332
    gPool3p54_pool54Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0349 : BasePool := (.leaf ⟨((-1711,
    -2030, 6902), (6398, 2815, 2414), (-3290, 6530, 1105)), 3, 2, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0350 : BasePool := (.leaf ⟨((2465, -4930,
    -4930), (6670, 145, 3190), (-2030, -5510, 4495)), 1, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0351 : BasePool := (.node gPool3p54_pool54Part0349
    gPool3p54_pool54Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0352 : BasePool := (.leaf ⟨((6545, -1190,
    3230), (1870, 7055, -1190), (-2890, 1870, 6545)), 3, 0, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0353 : BasePool := (.leaf ⟨((-7055, -2210, -170),
    (-170, 1105, -7310), (2210, -6970, -1105)), 1, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0354 : BasePool := (.node gPool3p54_pool54Part0352
    gPool3p54_pool54Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0355 : BasePool := (.node gPool3p54_pool54Part0351
    gPool3p54_pool54Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0356 : BasePool := (.leaf ⟨((-5661,
    -4080, 2448), (-2448, -765, -6936), (4080, -6120, -765)), 0, 3, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0357 : BasePool := (.leaf ⟨((3103, -6670,
    -754), (-1450, 145, -7250), (6554, 3190, -1247)), 4, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0358 : BasePool := (.node gPool3p54_pool54Part0356
    gPool3p54_pool54Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0359 : BasePool := (.leaf ⟨((2639, -6670,
    -1798), (-6902, -2465, -986), (290, 2030, -7105)), 1, 2, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0360 : BasePool := (.leaf ⟨((7245, 780, -1260),
    (-540, 7245, 1380), (1380, -1260, 7155)), 0, 0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0361 : BasePool := (.node gPool3p54_pool54Part0359
    gPool3p54_pool54Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0362 : BasePool := (.node gPool3p54_pool54Part0358
    gPool3p54_pool54Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0363 : BasePool := (.node gPool3p54_pool54Part0355
    gPool3p54_pool54Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0364 : BasePool := (.leaf ⟨((-6645, 1080, 3060), (-3240,
    -2595, -6120), (180, -6840, 2805)), 0, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0365 : BasePool := (.leaf ⟨((-6165, 4080, 180), (-720,
    -765,
    -7320), (-4020, -6120, 1035)), 0, 0, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0366 : BasePool := (.node gPool3p54_pool54Part0364
    gPool3p54_pool54Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0367 : BasePool := (.leaf ⟨((5423, -4930, 986), (-4114,
    -5185, -3298), (2890, 1870, -6545)), 1, 3, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0368 : BasePool := (.leaf ⟨((-5185, 5270, -170), (-2822,
    -2975, -6154), (-4454, -4250, 4097)), 2, 3, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0369 : BasePool := (.node gPool3p54_pool54Part0367
    gPool3p54_pool54Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0370 : BasePool := (.node gPool3p54_pool54Part0366
    gPool3p54_pool54Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0371 : BasePool := (.leaf ⟨((-5185, -170, 5270), (4454,
    -4097, 4250), (2822, 6154, 2975)), 3, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0372 : BasePool := (.leaf ⟨((-1615, 6698, -2686), (5270,
    2975, 4250), (4930, -986, -5423)), 1, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0373 : BasePool := (.node gPool3p54_pool54Part0371
    gPool3p54_pool54Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0374 : BasePool := (.leaf ⟨((-4655, 1630, -5510), (5270,
    -1615, -4930), (-2290, -7030, -145)), 1, 0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0375 : BasePool := (.leaf ⟨((-785, 6770, 2870), (4730,
    -1745, 5410), (5630, 2410, -4145)), 4, 0, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0376 : BasePool := (.node gPool3p54_pool54Part0374
    gPool3p54_pool54Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0377 : BasePool := (.node gPool3p54_pool54Part0373
    gPool3p54_pool54Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0378 : BasePool := (.node gPool3p54_pool54Part0370
    gPool3p54_pool54Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0379 : BasePool := (.node gPool3p54_pool54Part0363
    gPool3p54_pool54Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0380 : BasePool := (.node gPool3p54_pool54Part0348
    gPool3p54_pool54Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0381 : BasePool := (.node gPool3p54_pool54Part0317
    gPool3p54_pool54Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0382 : BasePool := (.leaf ⟨((-895, -670, 7310), (5270,
    -5185, 170),
    (5110, 5230, 1105)), 1, 0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0383 : BasePool := (.leaf ⟨((-6545, -470, -3410), (1870,
    5665, -4370), (2890,
    -4730, -4895)), 1, 0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0384 : BasePool := (.node gPool3p54_pool54Part0382
    gPool3p54_pool54Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0385 : BasePool := (.leaf ⟨((1105, -5950, -4250), (6550,
    -1105, 3250),
    (-3250, -4250, 5105)), 3, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0386 : BasePool := (.leaf ⟨((2815, 2030, -6530), (-5770,
    4495, -1090), (3670,
    5510, 3295)), 3, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0387 : BasePool := (.node gPool3p54_pool54Part0385
    gPool3p54_pool54Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0388 : BasePool := (.node gPool3p54_pool54Part0384
    gPool3p54_pool54Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0389 : BasePool := (.leaf ⟨((-4895, -2890, 4730), (3410,
    -6545,
    -470), (4370, 1870, 5665)), 4, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0390 : BasePool := (.leaf ⟨((-5455, -3890, 3130), (790,
    3905, 6230),
    (-4930, 4930, -2465)), 4, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0391 : BasePool := (.node gPool3p54_pool54Part0389
    gPool3p54_pool54Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0392 : BasePool := (.leaf ⟨((4895, -4370, -3410), (-4730,
    -5665,
    470), (-2890, 1870, -6545)), 4, 0, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0393 : BasePool := (.leaf ⟨((-5105, -1450, 5150), (50,
    7105,
    2050),
    (-5350, 1450, -4895)), 4, 0, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0394 : BasePool := (.node gPool3p54_pool54Part0392
    gPool3p54_pool54Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0395 : BasePool := (.node gPool3p54_pool54Part0391
    gPool3p54_pool54Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0396 : BasePool := (.node gPool3p54_pool54Part0388
    gPool3p54_pool54Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0397 : BasePool := (.leaf ⟨((5425, -2650, -4270),
    (-3230, 2975, -5950), (3850, 6230, 1025)), 4, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0398 : BasePool := (.leaf ⟨((4145, -4730, -3890),
    (4270, -1135, 5930), (-4390, -5570, 2095)), 4, 0, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0399 : BasePool := (.node gPool3p54_pool54Part0397
    gPool3p54_pool54Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0400 : BasePool := (.leaf ⟨((-5345, -4970,
    1190), (-4130, 5215, 3230), (-3010, 1670, -6545)), 2, 0, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0401 : BasePool := (.leaf ⟨((4945, -2870,
    -4690), (-2030, -6815, 2030), (-5110, -70, -5345)), 2, 0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0402 : BasePool := (.node gPool3p54_pool54Part0400
    gPool3p54_pool54Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0403 : BasePool := (.node gPool3p54_pool54Part0399
    gPool3p54_pool54Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0404 : BasePool := (.leaf ⟨((-3285, -4080, 5220), (2784,
    4437, 5220), (-6012, 4284, -435)), 0, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0405 : BasePool := (.leaf ⟨((7245,
    1260, -780), (396, -5397, -5040), (-1428, 4896, -5355)), 0, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0406 : BasePool := (.node gPool3p54_pool54Part0404
    gPool3p54_pool54Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0407 : BasePool := (.leaf ⟨((-2805, 5580, 3960), (6732,
    1485, 2676), (1224, 4620, -5643)), 0, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0408 : BasePool := (.leaf ⟨((-2735, 5770, 3730), (3470,
    -2305, 6110), (5930, 4010, -1855)), 1, 0, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0409 : BasePool := (.node gPool3p54_pool54Part0407
    gPool3p54_pool54Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0410 : BasePool := (.node gPool3p54_pool54Part0406
    gPool3p54_pool54Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0411 : BasePool := (.node gPool3p54_pool54Part0403
    gPool3p54_pool54Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0412 : BasePool := (.node gPool3p54_pool54Part0396
    gPool3p54_pool54Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0413 : BasePool := (.leaf ⟨((-2735, 3730, 5770), (5930,
    -1855, 4010), (3470, 6110, -2305)),
    1, 0, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0414 : BasePool := (.leaf ⟨((-4145, 4270, -4390), (4730,
    -1135, -5570), (-3890, -5930, -2095)), 2,
    0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0415 : BasePool := (.node gPool3p54_pool54Part0413
    gPool3p54_pool54Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0416 : BasePool := (.leaf ⟨((2735, -5930, -3470), (-3730,
    1855, -6110), (5770, 4010, -2305)),
    4, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0417 : BasePool := (.leaf ⟨((3915, -3480, -5220), (-4776,
    -5643, 180), (-4068, 3276, -5235)), 0,
    1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0418 : BasePool := (.node gPool3p54_pool54Part0416
    gPool3p54_pool54Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0419 : BasePool := (.node gPool3p54_pool54Part0415
    gPool3p54_pool54Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0420 : BasePool := (.leaf ⟨((3723, -1836, -6120), (-1260,
    -7155, 1380), (-6264, 348,
    -3915)), 0, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0421 : BasePool := (.leaf ⟨((3213, -6516, 1380), (-3060,
    -2805, -6120), (5916, 2088,
    -3915)), 0, 1, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0422 : BasePool := (.node gPool3p54_pool54Part0420
    gPool3p54_pool54Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0423 : BasePool := (.leaf ⟨((2421, -6120, -3372), (-6840,
    -2805, 180), (-1428,
    3060, -6579)), 0, 2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0424 : BasePool := (.leaf ⟨((3285, -6480, 1380), (1728,
    2325, 6804), (-6396, -2700,
    2547)), 0, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0425 : BasePool := (.node gPool3p54_pool54Part0423
    gPool3p54_pool54Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0426 : BasePool := (.node gPool3p54_pool54Part0422
    gPool3p54_pool54Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0427 : BasePool := (.node gPool3p54_pool54Part0419
    gPool3p54_pool54Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0428 : BasePool := (.leaf ⟨((7293, -1080, -576), (-1224,
    -6435,
    -3432), (0, 3480, -6525)), 0, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0429 : BasePool := (.leaf ⟨((-4851, 3060, 4668), (-5580,
    -2805, -3960),
    (132, -6120, 4149)), 0, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0430 : BasePool := (.node gPool3p54_pool54Part0428
    gPool3p54_pool54Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0431 : BasePool := (.leaf ⟨((2805, -3060, -6120), (5580,
    4851, 132),
    (3960, -4668, 4149)), 0, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0432 : BasePool := (.leaf ⟨((-7125, -1584, -1188), (0,
    4437,
    -5916), (1980,
    -5700, -4275)), 0, 6, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0433 : BasePool := (.node gPool3p54_pool54Part0431
    gPool3p54_pool54Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0434 : BasePool := (.node gPool3p54_pool54Part0430
    gPool3p54_pool54Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0435 : BasePool := (.leaf ⟨((-6315, -3456, -1692), (720,
    2133,
    -7044), (3780, -6180, -1485)), 0, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0436 : BasePool := (.leaf ⟨((6545, 2890, -1870), (3410,
    -4895,
    4370), (470, -4730, -5665)), 3, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0437 : BasePool := (.node gPool3p54_pool54Part0435
    gPool3p54_pool54Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0438 : BasePool := (.leaf ⟨((-3555, 4080, 5040), (6288,
    765,
    3816), (1584, 6120, -3837)), 0, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0439 : BasePool := (.leaf ⟨((3723, -6120, 1836), (4536,
    1035, -5748),
    (4500, 4020, 4275)), 0, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0440 : BasePool := (.node gPool3p54_pool54Part0438
    gPool3p54_pool54Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0441 : BasePool := (.node gPool3p54_pool54Part0437
    gPool3p54_pool54Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0442 : BasePool := (.node gPool3p54_pool54Part0434
    gPool3p54_pool54Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0443 : BasePool := (.node gPool3p54_pool54Part0427
    gPool3p54_pool54Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0444 : BasePool := (.node gPool3p54_pool54Part0412
    gPool3p54_pool54Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0445 : BasePool := (.leaf ⟨((2589,
    -5040, -4752), (-6480, -3555, 240), (-2448, 4080, -5661)), 0, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0446 : BasePool := (.leaf ⟨((5643, 180,
    4776), (-3276, -5235, 4068), (3480, -5220, -3915)), 0, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0447 : BasePool := (.node gPool3p54_pool54Part0445
    gPool3p54_pool54Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0448 : BasePool := (.leaf ⟨((6147, 240,
    4104), (-3696, 3555, 5328), (-1800, -6480, 3075)), 0, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0449 : BasePool := (.leaf ⟨((-3555, 5040,
    4080), (1584, -3837, 6120), (6288, 3816, 765)), 0, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0450 : BasePool := (.node gPool3p54_pool54Part0448
    gPool3p54_pool54Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0451 : BasePool := (.node gPool3p54_pool54Part0447
    gPool3p54_pool54Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0452 : BasePool := (.leaf ⟨((4851,
    -2268, 5100), (-3132, -6699, 0), (4620, -2160, -5355)), 0, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0453 : BasePool := (.leaf ⟨((3339, -6552,
    780), (-6552, -3189, 1260), (-780, -1260, -7245)), 0, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0454 : BasePool := (.node gPool3p54_pool54Part0452
    gPool3p54_pool54Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0455 : BasePool := (.leaf ⟨((6147, 4104,
    240), (-1800, 3075, -6480), (-3696, 5328, 3555)), 0, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0456 : BasePool := (.leaf ⟨((-1395, 7260, 180),
    (-2724, -693, 6840), (6732, 1224, 2805)), 0, 4, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0457 : BasePool := (.node gPool3p54_pool54Part0455
    gPool3p54_pool54Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0458 : BasePool := (.node gPool3p54_pool54Part0454
    gPool3p54_pool54Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0459 : BasePool := (.node gPool3p54_pool54Part0451
    gPool3p54_pool54Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0460 : BasePool := (.leaf ⟨((981, -4608, -5700), (1008,
    5781, -4500), (7260, -180, 1395)), 0, 4, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0461 : BasePool := (.leaf ⟨((-765, 7344, -408), (6480,
    867,
    3456), (3480, 0, -6525)), 0, 5, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0462 : BasePool := (.node gPool3p54_pool54Part0460
    gPool3p54_pool54Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0463 : BasePool := (.leaf ⟨((-2595, 4968, 4824), (-6120,
    765, -4080), (-3240, -5424, 3843)), 0, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0464 : BasePool := (.leaf ⟨((3555, -3696, -5328), (240,
    6147, -4104), (6480, 1800, 3075)), 0, 5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0465 : BasePool := (.node gPool3p54_pool54Part0463
    gPool3p54_pool54Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0466 : BasePool := (.node gPool3p54_pool54Part0462
    gPool3p54_pool54Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0467 : BasePool := (.leaf ⟨((5235, -4284, -2988), (-5220,
    -4437, -2784), (-180, 4080, -6165)), 0, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0468 : BasePool := (.leaf ⟨((-2595, 4824, 4968), (3240,
    -3843, 5424), (6120, 4080, -765)), 0, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0469 : BasePool := (.node gPool3p54_pool54Part0467
    gPool3p54_pool54Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0470 : BasePool := (.leaf ⟨((-6579, 3060, -1428), (2700,
    6645, 1800), (2028, 1080, -7029)), 0, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0471 : BasePool := (.leaf ⟨((3837, -5040, -3816), (1584,
    -3555, 6288), (-6120, -4080, -765)), 0, 3, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0472 : BasePool := (.node gPool3p54_pool54Part0470
    gPool3p54_pool54Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0473 : BasePool := (.node gPool3p54_pool54Part0469
    gPool3p54_pool54Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0474 : BasePool := (.node gPool3p54_pool54Part0466
    gPool3p54_pool54Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0475 : BasePool := (.node gPool3p54_pool54Part0459
    gPool3p54_pool54Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0476 : BasePool := (.leaf ⟨((-3843, 4824, 4080), (-3240,
    2595, -6120), (-5424, -4968, 765)),
    0, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0477 : BasePool := (.leaf ⟨((5517, -3156, 3780), (-4020,
    -6165, 720), (2844, -2592, -6315)), 0, 4,
    5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0478 : BasePool := (.node gPool3p54_pool54Part0476
    gPool3p54_pool54Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0479 : BasePool := (.leaf ⟨((7029, 2028, -1080), (-1428,
    6579, 3060), (1800, -2700, 6645)), 0, 4,
    15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0480 : BasePool := (.leaf ⟨((3213, -4284, -5100), (-6660,
    -1995, -2520), (84, 5688, -4725)), 0, 4, 16,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0481 : BasePool := (.node gPool3p54_pool54Part0479
    gPool3p54_pool54Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0482 : BasePool := (.node gPool3p54_pool54Part0478
    gPool3p54_pool54Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0483 : BasePool := (.leaf ⟨((2513, -6766, 1610), (-3634,
    -2737, -5830), (5930, 1190,
    -4255)), 1, 1, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0484 : BasePool := (.leaf ⟨((-1711, 6902, 2030), (-3290,
    1105, -6530), (-6398, -2414,
    2815)), 1, 1, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0485 : BasePool := (.node gPool3p54_pool54Part0483
    gPool3p54_pool54Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0486 : BasePool := (.leaf ⟨((1969, -2858, -6530), (3590,
    -5455, 3470), (-6158,
    -4094, -65)), 1, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0487 : BasePool := (.leaf ⟨((3857, -5974, 2030), (-1574,
    1393, 7090), (-6110, -4130,
    -545)), 1, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0488 : BasePool := (.node gPool3p54_pool54Part0486
    gPool3p54_pool54Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0489 : BasePool := (.node gPool3p54_pool54Part0485
    gPool3p54_pool54Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0490 : BasePool := (.node gPool3p54_pool54Part0482
    gPool3p54_pool54Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0491 : BasePool := (.leaf ⟨((-2815, 6530, 2030), (-6818,
    -2849,
    -290), (526, -1982, 7105)), 1, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0492 : BasePool := (.leaf ⟨((-2305, 6110, 3470), (7022,
    1871, 1370),
    (254, 3722, -6385)), 1, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0493 : BasePool := (.node gPool3p54_pool54Part0491
    gPool3p54_pool54Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0494 : BasePool := (.leaf ⟨((4255, -1610, 5830), (-518,
    -7199,
    -1610), (6026, 518, -4255)), 1, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0495 : BasePool := (.leaf ⟨((6239, 2, -3970), (2210,
    -6145,
    3470),
    (-3298, -4114, -5185)), 1, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0496 : BasePool := (.node gPool3p54_pool54Part0494
    gPool3p54_pool54Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0497 : BasePool := (.node gPool3p54_pool54Part0493
    gPool3p54_pool54Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0498 : BasePool := (.leaf ⟨((2513, 1610, -6766), (-5930,
    4255, -1190), (3634, 5830, 2737)), 1, 2, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0499 : BasePool := (.leaf ⟨((6511, -1190, 3298), (1798,
    7105,
    -986), (-3010, 1670, 6545)), 1, 2, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0500 : BasePool := (.node gPool3p54_pool54Part0498
    gPool3p54_pool54Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0501 : BasePool := (.leaf ⟨((-1711, 2030, 6902), (-6398,
    2815,
    -2414), (-3290, -6530, 1105)), 1, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0502 : BasePool := (.leaf ⟨((1969, -6530, -2858), (6158,
    65,
    4094),
    (-3590, -3470, 5455)), 1, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0503 : BasePool := (.node gPool3p54_pool54Part0501
    gPool3p54_pool54Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0504 : BasePool := (.node gPool3p54_pool54Part0500
    gPool3p54_pool54Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0505 : BasePool := (.node gPool3p54_pool54Part0497
    gPool3p54_pool54Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0506 : BasePool := (.node gPool3p54_pool54Part0490
    gPool3p54_pool54Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0507 : BasePool := (.node gPool3p54_pool54Part0475
    gPool3p54_pool54Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0508 : BasePool := (.node gPool3p54_pool54Part0444
    gPool3p54_pool54Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0509 : BasePool := (.node gPool3p54_pool54Part0381
    gPool3p54_pool54Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p54_pool54Part0510 : BasePool := (.node gPool3p54_pool54Part0254
    gPool3p54_pool54Part0509)

/-- Generated certificate root. -/
noncomputable def pool54 : BasePool := gPool3p54_pool54Part0510

theorem pool54_ok : poolValid 17 29 dirs17 dirs29 pool54 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
