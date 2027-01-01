/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p75 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool75` for the quad geo pool3p75 case. -/
noncomputable abbrev gPool3p75_pool75_part_0000 : BasePool := (.leaf ⟨((-5423, -3190, 3886), (2890,
    -6655, -1430), (4114, 470, 6127)), 3, 2, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0001 : BasePool := (.leaf ⟨((-2735, -5770, 3730), (6826,
    -1825,
    2182), (-782, 4250, 6001)), 3, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0002 : BasePool := (.node gPool3p75_pool75_part_0000
    gPool3p75_pool75_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0003 : BasePool := (.leaf ⟨((-6385, 3130, 2030), (986,
    -2465,
    6902), (3598, 6230, 1711)), 3, 3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0004 : BasePool := (.leaf ⟨((4097, 5350, -3046), (4250,
    -5105, -3250),
    (-4454, 50, -5903)), 3, 3, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0005 : BasePool := (.node gPool3p75_pool75_part_0003
    gPool3p75_pool75_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0006 : BasePool := (.node gPool3p75_pool75_part_0002
    gPool3p75_pool75_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0007 : BasePool := (.leaf ⟨((6001, 2690, 3382), (-4318,
    3505,
    4874), (170, -5930, 4415)), 3, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0008 : BasePool := (.leaf ⟨((785, -1766, -7138), (-4730,
    5375, -1850),
    (5630, 4762, -559)), 3, 5, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0009 : BasePool := (.node gPool3p75_pool75_part_0007
    gPool3p75_pool75_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0010 : BasePool := (.leaf ⟨((2575, 6914, 502), (2270,
    -335,
    -7030),
    (-6550, 2602, -2239)), 3, 5, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0011 : BasePool := (.leaf ⟨((-5423, 986, -4930), (614,
    7327,
    790), (4990,
    170, -5455)), 4, 1, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0012 : BasePool := (.node gPool3p75_pool75_part_0010
    gPool3p75_pool75_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0013 : BasePool := (.node gPool3p75_pool75_part_0009
    gPool3p75_pool75_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0014 : BasePool := (.node gPool3p75_pool75_part_0006
    gPool3p75_pool75_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0015 : BasePool := (.leaf ⟨((-1745, -2410, 6770), (-538,
    6991, 2350), (-7166, 62, -1825)), 4, 1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0016 : BasePool := (.leaf ⟨((4591, 2738, -5110), (-3730,
    6385,
    70), (4438, 2534, 5345)), 4, 1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0017 : BasePool := (.node gPool3p75_pool75_part_0015
    gPool3p75_pool75_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0018 : BasePool := (.leaf ⟨((-5521, 4030, -2822), (-1822,
    -5615,
    -4454), (-4570, -2630, 5185)), 4, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0019 : BasePool := (.leaf ⟨((-5887, -3434, -2870),
    (-4234,
    2737,
    5410), (-1450, 5950, -4145)), 4, 4, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0020 : BasePool := (.node gPool3p75_pool75_part_0018
    gPool3p75_pool75_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0021 : BasePool := (.node gPool3p75_pool75_part_0017
    gPool3p75_pool75_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0022 : BasePool := (.leaf ⟨((671, -6278, 3850), (790,
    3905, 6230), (-7322, -154, 1025)), 4, 4, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0023 : BasePool := (.leaf ⟨((5329, 1178, -4990), (230,
    7135,
    1930), (5122, -1546, 5105)), 4, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0024 : BasePool := (.node gPool3p75_pool75_part_0022
    gPool3p75_pool75_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0025 : BasePool := (.leaf ⟨((-2095, -4790, 5230), (-1910,
    5633, 4394), (-6830, -106, -2833)), 4, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0026 : BasePool := (.leaf ⟨((-6305, -3862, 134), (3590,
    -5759,
    2938), (-1430, 2570, 6785)), 4, 5, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0027 : BasePool := (.node gPool3p75_pool75_part_0025
    gPool3p75_pool75_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0028 : BasePool := (.node gPool3p75_pool75_part_0024
    gPool3p75_pool75_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0029 : BasePool := (.node gPool3p75_pool75_part_0021
    gPool3p75_pool75_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0030 : BasePool := (.node gPool3p75_pool75_part_0014
    gPool3p75_pool75_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0031 : BasePool := (.leaf ⟨((-1827,
    6264, 3480), (-1800, 3075, -6480), (-6936, -2448, 765)), 0, 1, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0032 : BasePool := (.leaf ⟨((4975, -4730,
    2750), (5434, 4705, -1738), (-638, 3190, 6641)), 2, 2, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0033 : BasePool := (.node gPool3p75_pool75_part_0031
    gPool3p75_pool75_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0034 : BasePool := (.leaf ⟨((-1615, -4930,
    -5270), (2914, 4495, -5098), (6602, -3190, 961)), 2, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0035 : BasePool := (.leaf ⟨((-6815, -2030, 2030),
    (2338, -6959, 890), (1666, 1462, 7055)), 2, 4, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0036 : BasePool := (.node gPool3p75_pool75_part_0034
    gPool3p75_pool75_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0037 : BasePool := (.node gPool3p75_pool75_part_0033
    gPool3p75_pool75_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0038 : BasePool := (.leaf ⟨((4831, -3058,
    -4690), (5410, 4145, 2870), (1442, -5306, 4945)), 4, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0039 : BasePool := (.leaf ⟨((383, -6910, -2606),
    (-7250, 145, -1450), (1406, 2630, -6767)), 2, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0040 : BasePool := (.node gPool3p75_pool75_part_0038
    gPool3p75_pool75_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0041 : BasePool := (.leaf ⟨((1073, -986,
    -7250), (7286, -527, 1150), (-670, -7310, 895)), 4, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0042 : BasePool := (.leaf ⟨((-2805, 3960, 5580),
    (6120, 4149, 132), (-3060, 4668, -4851)), 0, 5, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0043 : BasePool := (.node gPool3p75_pool75_part_0041
    gPool3p75_pool75_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0044 : BasePool := (.node gPool3p75_pool75_part_0040
    gPool3p75_pool75_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0045 : BasePool := (.node gPool3p75_pool75_part_0037
    gPool3p75_pool75_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0046 : BasePool := (.leaf ⟨((-5521, -4030, 2822), (1822,
    -5615, -4454), (4570, -2630, 5185)), 1, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0047 : BasePool := (.leaf ⟨((-1615, -6830, 2330), (2686,
    -2785, -6302), (6698, -530, 3089)), 3, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0048 : BasePool := (.node gPool3p75_pool75_part_0046
    gPool3p75_pool75_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0049 : BasePool := (.leaf ⟨((-7327, -950, 314), (170,
    1105,
    7310), (-986, 7250, -1073)), 3, 2, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0050 : BasePool := (.leaf ⟨((3409, -6562, -70), (-5650,
    -2975, 3730), (-3338, -1666, -6385)), 4, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0051 : BasePool := (.node gPool3p75_pool75_part_0049
    gPool3p75_pool75_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0052 : BasePool := (.node gPool3p75_pool75_part_0048
    gPool3p75_pool75_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0053 : BasePool := (.leaf ⟨((6545, 2890, 1870), (-682,
    -2849, 6790), (3374, -6182, -2255)), 4, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0054 : BasePool := (.leaf ⟨((4321, 5522, -2350), (4930,
    -1615, 5270), (3422, -4646, -4625)), 4, 4, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0055 : BasePool := (.node gPool3p75_pool75_part_0053
    gPool3p75_pool75_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0056 : BasePool := (.leaf ⟨((-559, 6538, 3410), (7370,
    385,
    470), (238, 3434, -6545)), 3, 1, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0057 : BasePool := (.leaf ⟨((-625, -4730, -5650), (1126,
    -5665, 4618), (-7282, -470, 1199)), 3, 2, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0058 : BasePool := (.node gPool3p75_pool75_part_0056
    gPool3p75_pool75_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0059 : BasePool := (.node gPool3p75_pool75_part_0055
    gPool3p75_pool75_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0060 : BasePool := (.node gPool3p75_pool75_part_0052
    gPool3p75_pool75_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0061 : BasePool := (.node gPool3p75_pool75_part_0045
    gPool3p75_pool75_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0062 : BasePool := (.node gPool3p75_pool75_part_0030
    gPool3p75_pool75_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0063 : BasePool := (.leaf ⟨((-1903, 5150, -4954), (-4370,
    -4895, -3410),
    (-5654, 2050, 4303)), 1, 2, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0064 : BasePool := (.leaf ⟨((4591, 5110, -2738), (-4438,
    5345, 2534), (3730,
    70, 6385)), 1, 3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0065 : BasePool := (.node gPool3p75_pool75_part_0063
    gPool3p75_pool75_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0066 : BasePool := (.leaf ⟨((3631, 4010, -5042), (-6442,
    2305, -2806), (50,
    5770, 4625)), 3, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0067 : BasePool := (.leaf ⟨((-1025, -154, -7322), (6230,
    -3905, -790), (-3850,
    -6278, 671)), 3, 5, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0068 : BasePool := (.node gPool3p75_pool75_part_0066
    gPool3p75_pool75_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0069 : BasePool := (.node gPool3p75_pool75_part_0065
    gPool3p75_pool75_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0070 : BasePool := (.leaf ⟨((-5567, -3694, 3170), (4306,
    -5983,
    590), (2270, 2290, 6655)), 4, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0071 : BasePool := (.leaf ⟨((-6721, -1078, 2890), (-1910,
    6895, -1870),
    (-2422, -2446, -6545)), 2, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0072 : BasePool := (.node gPool3p75_pool75_part_0070
    gPool3p75_pool75_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0073 : BasePool := (.leaf ⟨((1105, -4250, 5950), (-3290,
    -5663,
    -3434), (6530, -2134, -2737)), 1, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0074 : BasePool := (.leaf ⟨((4255, 6026, 518), (-5830,
    4255,
    -1610),
    (-1610, 518, 7199)), 4, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0075 : BasePool := (.node gPool3p75_pool75_part_0073
    gPool3p75_pool75_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0076 : BasePool := (.node gPool3p75_pool75_part_0072
    gPool3p75_pool75_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0077 : BasePool := (.node gPool3p75_pool75_part_0069
    gPool3p75_pool75_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0078 : BasePool := (.leaf ⟨((-5473, -2914, -4030),
    (2914, 2977, -6110), (4030, -6110, -1055)), 1, 1, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0079 : BasePool := (.leaf ⟨((4879, -3230, 4522), (722,
    6335, 3746), (-5510, -2030, 4495)), 1, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0080 : BasePool := (.node gPool3p75_pool75_part_0078
    gPool3p75_pool75_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0081 : BasePool := (.leaf ⟨((-5249, 2410, 4618), (-4118,
    2095, -5774), (-3190, -6670, -145)), 1, 2, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0082 : BasePool := (.leaf ⟨((6511, 3010, 1798), (3298,
    -6545,
    -986), (1190, 1670, -7105)), 1, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0083 : BasePool := (.node gPool3p75_pool75_part_0081
    gPool3p75_pool75_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0084 : BasePool := (.node gPool3p75_pool75_part_0080
    gPool3p75_pool75_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0085 : BasePool := (.leaf ⟨((5423, -1450, 4814),
    (-2890, 4895, 4730), (-4114, -5350, 3023)), 1, 2, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0086 : BasePool := (.leaf ⟨((-559, 3410, -6538), (238,
    -6545, -3434), (-7370, -470, 385)), 1, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0087 : BasePool := (.node gPool3p75_pool75_part_0085
    gPool3p75_pool75_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0088 : BasePool := (.leaf ⟨((4415, -5626, -1882), (170,
    2465, -6970), (5930, 4118, 1601)), 1, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0089 : BasePool := (.leaf ⟨((-4159, 2338, -5650), (6110,
    1855,
    -3730), (238, -6766, -2975)), 3, 1, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0090 : BasePool := (.node gPool3p75_pool75_part_0088
    gPool3p75_pool75_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0091 : BasePool := (.node gPool3p75_pool75_part_0087
    gPool3p75_pool75_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0092 : BasePool := (.node gPool3p75_pool75_part_0084
    gPool3p75_pool75_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0093 : BasePool := (.node gPool3p75_pool75_part_0077
    gPool3p75_pool75_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0094 : BasePool := (.leaf ⟨((-3089,
    2330, -6302), (-6698, -1615, 2686), (-530, 6830, 2785)), 3, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0095 : BasePool := (.leaf ⟨((5423, 2890,
    -4114), (-1450, -4895, -5350), (-4814, 4730, -3023)), 3, 3, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0096 : BasePool := (.node gPool3p75_pool75_part_0094
    gPool3p75_pool75_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0097 : BasePool := (.leaf ⟨((-3295,
    6574, 782), (370, 1055, -7310), (-6610, -3218, -799)), 3, 5, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0098 : BasePool := (.leaf ⟨((6385, 2534,
    -2738), (-70, -5345, -5110), (-3730, 4438, -4591)), 3, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0099 : BasePool := (.node gPool3p75_pool75_part_0097
    gPool3p75_pool75_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0100 : BasePool := (.node gPool3p75_pool75_part_0096
    gPool3p75_pool75_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0101 : BasePool := (.leaf ⟨((6895, -1078, 2446), (1910,
    6721, -2422), (-1870, 2890, 6545)), 3, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0102 : BasePool := (.leaf ⟨((-6145, -3470, -2210), (4114,
    -5185, -3298), (-2, -3970, 6239)), 4, 2, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0103 : BasePool := (.node gPool3p75_pool75_part_0101
    gPool3p75_pool75_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0104 : BasePool := (.leaf ⟨((1297, -7090, -1654), (3890,
    2095, -5930), (6154, 170, 4097)), 4, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0105 : BasePool := (.leaf ⟨((7105, -1270, 1610), (986,
    -2975, -6698), (1798, 6650, -2689)), 4, 3, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0106 : BasePool := (.node gPool3p75_pool75_part_0104
    gPool3p75_pool75_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0107 : BasePool := (.node gPool3p75_pool75_part_0103
    gPool3p75_pool75_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0108 : BasePool := (.node gPool3p75_pool75_part_0100
    gPool3p75_pool75_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0109 : BasePool := (.leaf ⟨((5551, 3170, -3718), (-4718,
    2015, -5326), (-1270, 6370, 3535)), 4, 3,
    13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0110 : BasePool := (.leaf ⟨((3425, -6554, 22), (-230,
    -145,
    -7390), (6550, 3422, -271)), 4, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0111 : BasePool := (.node gPool3p75_pool75_part_0109
    gPool3p75_pool75_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0112 : BasePool := (.leaf ⟨((-2975, 5950, 3230), (1666,
    4063, -5950), (-6562, -1666, -2975)), 2, 1, 0,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0113 : BasePool := (.leaf ⟨((-3843, 5424, 3240), (4080,
    -765, 6120), (4824, 4968, -2595)), 0, 4, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0114 : BasePool := (.node gPool3p75_pool75_part_0112
    gPool3p75_pool75_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0115 : BasePool := (.node gPool3p75_pool75_part_0111
    gPool3p75_pool75_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0116 : BasePool := (.leaf ⟨((6001, 3382, 2690), (170,
    4415,
    -5930), (-4318, 4874, 3505)), 2, 4, 17,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0117 : BasePool := (.leaf ⟨((5105, 4250, 3250), (5350,
    -4097, -3046), (50, 4454, -5903)), 2, 5, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0118 : BasePool := (.node gPool3p75_pool75_part_0116
    gPool3p75_pool75_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0119 : BasePool := (.leaf ⟨((2575, -6914, -502), (-2270,
    -335, -7030), (6550, 2602, -2239)), 2, 5, 15,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0120 : BasePool := (.leaf ⟨((4145, -3058, -5306), (5410,
    4831, 1442), (2870, -4690, 4945)), 2, 6, 7,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0121 : BasePool := (.node gPool3p75_pool75_part_0119
    gPool3p75_pool75_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0122 : BasePool := (.node gPool3p75_pool75_part_0118
    gPool3p75_pool75_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0123 : BasePool := (.node gPool3p75_pool75_part_0115
    gPool3p75_pool75_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0124 : BasePool := (.node gPool3p75_pool75_part_0108
    gPool3p75_pool75_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0125 : BasePool := (.node gPool3p75_pool75_part_0093
    gPool3p75_pool75_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0126 : BasePool := (.node gPool3p75_pool75_part_0062
    gPool3p75_pool75_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0127 : BasePool := (.leaf ⟨((7055, 2030, -890), (-1870,
    3857, -6026), (-1190, 5974, 4193)), 2, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0128 : BasePool := (.leaf ⟨((-6145, -2210, 3470), (-2,
    6239,
    3970), (-4114, 3298, -5185)), 3, 1, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0129 : BasePool := (.node gPool3p75_pool75_part_0127
    gPool3p75_pool75_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0130 : BasePool := (.leaf ⟨((-4607, -2926, 4990), (5474,
    -143, 4970), (-1870, 6790, 2255)), 3, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0131 : BasePool := (.leaf ⟨((-2737, 5950, 3434), (6530,
    1105,
    3290), (2134, 4250, -5663)), 3, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0132 : BasePool := (.node gPool3p75_pool75_part_0130
    gPool3p75_pool75_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0133 : BasePool := (.node gPool3p75_pool75_part_0129
    gPool3p75_pool75_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0134 : BasePool := (.leaf ⟨((-6655, -2270, -2290),
    (-1454, -2575, 6778), (-2878, 6550, 1871)), 3, 2, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0135 : BasePool := (.leaf ⟨((3247, -1090, -6554),
    (-4930, 4495, -3190), (4454, 5770, 1247)), 3, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0136 : BasePool := (.node gPool3p75_pool75_part_0134
    gPool3p75_pool75_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0137 : BasePool := (.leaf ⟨((-559, 4762, 5630),
    (-1850, 5375, -4730), (-7138, -1766, 785)), 3, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0138 : BasePool := (.leaf ⟨((-5713, 4234, 2030),
    (2234, 5263, -4690), (-4130, -3010, -5345)), 3, 4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0139 : BasePool := (.node gPool3p75_pool75_part_0137
    gPool3p75_pool75_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0140 : BasePool := (.node gPool3p75_pool75_part_0136
    gPool3p75_pool75_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0141 : BasePool := (.node gPool3p75_pool75_part_0133
    gPool3p75_pool75_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0142 : BasePool := (.leaf ⟨((1615, -1258, -7106), (-7030,
    -1919, -1258), (-1630, 7030, -1615)), 3, 6, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0143 : BasePool := (.leaf ⟨((6305, -3170, 2210), (3730,
    3887, -5066), (1010, 5434, 4913)), 3, 6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0144 : BasePool := (.node gPool3p75_pool75_part_0142
    gPool3p75_pool75_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0145 : BasePool := (.leaf ⟨((-7055, -2158, -506), (-2210,
    6719, 2158), (-170, 2210, -7055)), 3, 6, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0146 : BasePool := (.leaf ⟨((-7295, 1190, 230), (-1078,
    -5729, -4550), (-554, -4522, 5825)), 4, 1, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0147 : BasePool := (.node gPool3p75_pool75_part_0145
    gPool3p75_pool75_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0148 : BasePool := (.node gPool3p75_pool75_part_0144
    gPool3p75_pool75_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0149 : BasePool := (.leaf ⟨((4415, -5630, 1870), (-3422,
    -4321, -4930), (4846, 2078, -5185)), 4, 1, 4,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0150 : BasePool := (.leaf ⟨((-6335, -3430, 1670), (3562,
    -4159, 4970), (-1366, 5062, 5215)), 4, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0151 : BasePool := (.node gPool3p75_pool75_part_0149
    gPool3p75_pool75_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0152 : BasePool := (.leaf ⟨((5615, 4030, -2630), (-1822,
    5521, 4570), (4454, -2822, 5185)), 4, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0153 : BasePool := (.leaf ⟨((-4063, 6034, 1330), (1666,
    -463, 7190), (5950, 4250, -1105)), 4, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0154 : BasePool := (.node gPool3p75_pool75_part_0152
    gPool3p75_pool75_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0155 : BasePool := (.node gPool3p75_pool75_part_0151
    gPool3p75_pool75_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0156 : BasePool := (.node gPool3p75_pool75_part_0148
    gPool3p75_pool75_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0157 : BasePool := (.node gPool3p75_pool75_part_0141
    gPool3p75_pool75_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0158 : BasePool := (.leaf ⟨((-4655, 5270, -2290), (3430,
    4913, 4334), (4610, 1666,
    -5537)), 4, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0159 : BasePool := (.leaf ⟨((6335, 3562, 1366), (3430,
    -4159, -5062), (-1670, 4970,
    -5215)), 4, 5, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0160 : BasePool := (.node gPool3p75_pool75_part_0158
    gPool3p75_pool75_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0161 : BasePool := (.leaf ⟨((-4255, -5830, 1610), (-4030,
    1265, -6070), (4510,
    -4370, -3905)), 1, 0, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0162 : BasePool := (.leaf ⟨((4223, -2050, 5714), (5150,
    4895, -2050), (-3214, 5150,
    4223)), 1, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0163 : BasePool := (.node gPool3p75_pool75_part_0161
    gPool3p75_pool75_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0164 : BasePool := (.node gPool3p75_pool75_part_0160
    gPool3p75_pool75_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0165 : BasePool := (.leaf ⟨((5375, 4730, 1850), (1766,
    785,
    -7138), (-4762,
    5630, -559)), 1, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0166 : BasePool := (.leaf ⟨((4369, 3850, 4558), (442,
    5425,
    -5006), (-5950, 3230,
    2975)), 1, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0167 : BasePool := (.node gPool3p75_pool75_part_0165
    gPool3p75_pool75_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0168 : BasePool := (.leaf ⟨((-7247, -254, 1450), (-1454,
    97,
    -7250), (230, -7390,
    -145)), 1, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0169 : BasePool := (.leaf ⟨((-7055, -782, 2074), (-1090,
    -4801, -5518), (1930, -5570,
    4465)), 1, 5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0170 : BasePool := (.node gPool3p75_pool75_part_0168
    gPool3p75_pool75_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0171 : BasePool := (.node gPool3p75_pool75_part_0167
    gPool3p75_pool75_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0172 : BasePool := (.node gPool3p75_pool75_part_0164
    gPool3p75_pool75_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0173 : BasePool := (.leaf ⟨((3295, 3046, 5878), (-3670,
    6305,
    -1210), (-5510, -2378, 4321)), 1, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0174 : BasePool := (.leaf ⟨((-7105, 1670, 1190), (-1450,
    -1057,
    -7174), (-1450, -7126, 1343)), 1, 6, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0175 : BasePool := (.node gPool3p75_pool75_part_0173
    gPool3p75_pool75_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0176 : BasePool := (.leaf ⟨((4625, 4646, 3422), (5270,
    -1615, -4930), (-2350, 5522, -4321)), 1, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0177 : BasePool := (.leaf ⟨((-2255, -6974, 982), (5570,
    -1135,
    4730), (-4310, 2182, 5599)), 1, 6, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0178 : BasePool := (.node gPool3p75_pool75_part_0176
    gPool3p75_pool75_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0179 : BasePool := (.node gPool3p75_pool75_part_0175
    gPool3p75_pool75_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0180 : BasePool := (.leaf ⟨((3295, -4790, 4570),
    (-3670, 2927, 5714), (-5510, -4814, -1073)), 1, 6, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0181 : BasePool := (.leaf ⟨((4879, 4522, 3230), (5510,
    -4495, -2030), (722, 3746, -6335)), 2, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0182 : BasePool := (.node gPool3p75_pool75_part_0180
    gPool3p75_pool75_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0183 : BasePool := (.leaf ⟨((-145, -6910, -2630), (638,
    2609, -6890), (7366, -362, 545)), 2, 1, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0184 : BasePool := (.leaf ⟨((5423, 4814, 1450), (-4114,
    3023,
    5350), (2890, -4730, 4895)), 2, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0185 : BasePool := (.node gPool3p75_pool75_part_0183
    gPool3p75_pool75_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0186 : BasePool := (.node gPool3p75_pool75_part_0182
    gPool3p75_pool75_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0187 : BasePool := (.node gPool3p75_pool75_part_0179
    gPool3p75_pool75_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0188 : BasePool := (.node gPool3p75_pool75_part_0172
    gPool3p75_pool75_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0189 : BasePool := (.node gPool3p75_pool75_part_0157
    gPool3p75_pool75_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0190 : BasePool := (.leaf ⟨((-7327, 170, -986), (-950,
    1105,
    7250), (314, 7310, -1073)), 2, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0191 : BasePool := (.leaf ⟨((-1745,
    -6770, -2410), (7166, -1825, -62), (-538, -2350, 6991)), 2, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0192 : BasePool := (.node gPool3p75_pool75_part_0190
    gPool3p75_pool75_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0193 : BasePool := (.leaf ⟨((-6001, 170, 4318), (4118,
    2465,
    5626), (-1310, 6970, -2095)), 2, 3, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0194 : BasePool := (.leaf ⟨((-559,
    5630, 4762), (-7138, 785, -1766), (-1850, -4730, 5375)), 2, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0195 : BasePool := (.node gPool3p75_pool75_part_0193
    gPool3p75_pool75_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0196 : BasePool := (.node gPool3p75_pool75_part_0192
    gPool3p75_pool75_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0197 : BasePool := (.leaf ⟨((5329, 4990, 1178), (-5122,
    5105, 1546), (230, -1930, 7135)), 2, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0198 : BasePool := (.leaf ⟨((-4145,
    274, -6118), (4270, 5425, -2650), (4390, -5018, -3199)), 2, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0199 : BasePool := (.node gPool3p75_pool75_part_0197
    gPool3p75_pool75_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0200 : BasePool := (.leaf ⟨((6607,
    3026, -1370), (926, -4607, -5710), (-3190, 4930, -4495)), 3, 1, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0201 : BasePool := (.leaf ⟨((5713, -1666,
    4390), (4466, 4063, -4270), (-1450, 5950, 4145)), 3, 1, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0202 : BasePool := (.node gPool3p75_pool75_part_0200
    gPool3p75_pool75_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0203 : BasePool := (.node gPool3p75_pool75_part_0199
    gPool3p75_pool75_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0204 : BasePool := (.node gPool3p75_pool75_part_0196
    gPool3p75_pool75_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0205 : BasePool := (.leaf ⟨((6913, 434, 2590), (1666,
    4913,
    -5270), (-2030, 5510, 4495)), 3, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0206 : BasePool := (.leaf ⟨((4801,
    5570, -782), (-5518, 4465, -2074), (-1090, 1930, 7055)), 3, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0207 : BasePool := (.node gPool3p75_pool75_part_0205
    gPool3p75_pool75_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0208 : BasePool := (.leaf ⟨((2465,
    6970, 170), (-6554, 2255, 2578), (2378, -1010, 6929)), 3, 2, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0209 : BasePool := (.leaf ⟨((2015, 6370,
    3170), (5326, -3535, 3718), (4718, 1270, -5551)), 3, 2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0210 : BasePool := (.node gPool3p75_pool75_part_0208
    gPool3p75_pool75_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0211 : BasePool := (.node gPool3p75_pool75_part_0207
    gPool3p75_pool75_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0212 : BasePool := (.leaf ⟨((-3103, -3470, -5746),
    (-6670,
    2305, 2210), (754, 6110, -4097)), 3, 3, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0213 : BasePool := (.leaf ⟨((-271, -3422, -6550), (-7390,
    145, 230), (22, 6554, -3425)), 3, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0214 : BasePool := (.node gPool3p75_pool75_part_0212
    gPool3p75_pool75_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0215 : BasePool := (.leaf ⟨((7105, 1610, 1270), (-1798,
    2689, 6650), (986, -6698, 2975)), 3, 4, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0216 : BasePool := (.leaf ⟨((3505,
    1406, 6358), (530, 7135, -1870), (-6490, 1342, 3281)), 3, 5, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0217 : BasePool := (.node gPool3p75_pool75_part_0215
    gPool3p75_pool75_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0218 : BasePool := (.node gPool3p75_pool75_part_0214
    gPool3p75_pool75_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0219 : BasePool := (.node gPool3p75_pool75_part_0211
    gPool3p75_pool75_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0220 : BasePool := (.node gPool3p75_pool75_part_0204
    gPool3p75_pool75_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0221 : BasePool := (.leaf ⟨((-7135, 1546, 1178), (1930,
    5105, 4990), (230, 5122, -5329)), 3, 5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0222 : BasePool := (.leaf ⟨((4255, 3698, 4786), (4510,
    -5839, 502), (4030, 2630, -5615)), 3, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0223 : BasePool := (.node gPool3p75_pool75_part_0221
    gPool3p75_pool75_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0224 : BasePool := (.leaf ⟨((-6545, -3430, 290), (986,
    -2465, -6902), (3298, -6070, 2639)), 4, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0225 : BasePool := (.leaf ⟨((-7055, 782, -2074), (1090,
    -4801, -5518), (-1930, -5570, 4465)), 4, 5, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0226 : BasePool := (.node gPool3p75_pool75_part_0224
    gPool3p75_pool75_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0227 : BasePool := (.node gPool3p75_pool75_part_0223
    gPool3p75_pool75_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0228 : BasePool := (.leaf ⟨((7105, -1450, -1450), (1270,
    7217, -994), (1610, 706, 7183)), 4, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0229 : BasePool := (.leaf ⟨((-1105, -170, -7310), (-6550,
    -3263, 1066), (-3250, 6634, 337)), 4, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0230 : BasePool := (.node gPool3p75_pool75_part_0228
    gPool3p75_pool75_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0231 : BasePool := (.leaf ⟨((-6895, -350, 2650), (-1310,
    6833, -2506), (-2330, -2806, -6433)), 4, 5, 12,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0232 : BasePool := (.leaf ⟨((-2255, -106, -7042), (4970,
    5215, -1670), (4990, -5242, -1519)), 4, 6, 8,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0233 : BasePool := (.node gPool3p75_pool75_part_0231
    gPool3p75_pool75_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0234 : BasePool := (.node gPool3p75_pool75_part_0230
    gPool3p75_pool75_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0235 : BasePool := (.node gPool3p75_pool75_part_0227
    gPool3p75_pool75_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0236 : BasePool := (.leaf ⟨((1105, -2210, 6970), (2942,
    -6319, -2470), (6694, 3142,
    -65)), 1, 1, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0237 : BasePool := (.leaf ⟨((-6785, 2270, 1870), (1198,
    -2161, 6970), (2686, 6698, 1615)),
    3, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0238 : BasePool := (.node gPool3p75_pool75_part_0236
    gPool3p75_pool75_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0239 : BasePool := (.leaf ⟨((5599, 1190, -4682), (2918,
    -6545, 1826), (-3850, -3230,
    -5425)), 3, 3, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0240 : BasePool := (.leaf ⟨((-6001, -1310, 4118), (4318,
    -2095, 5626), (170, 6970, 2465)),
    3, 3, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0241 : BasePool := (.node gPool3p75_pool75_part_0239
    gPool3p75_pool75_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0242 : BasePool := (.node gPool3p75_pool75_part_0238
    gPool3p75_pool75_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0243 : BasePool := (.leaf ⟨((-6815, 1778, 2254), (-2030,
    1121, -7022), (-2030,
    -7090, -545)), 3, 5, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0244 : BasePool := (.leaf ⟨((-4975, 2134, -5038), (-4730,
    1745, 5410), (2750, 6862,
    191)), 3, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0245 : BasePool := (.node gPool3p75_pool75_part_0243
    gPool3p75_pool75_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0246 : BasePool := (.leaf ⟨((6671, 2650, -1778), (2822,
    -2975, 6154), (1490, -6230,
    -3695)), 4, 3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0247 : BasePool := (.leaf ⟨((5185, 5066, -1462), (4730,
    -5375, -1850), (-2330, 362,
    -7009)), 4, 5, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0248 : BasePool := (.node gPool3p75_pool75_part_0246
    gPool3p75_pool75_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0249 : BasePool := (.node gPool3p75_pool75_part_0245
    gPool3p75_pool75_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0250 : BasePool := (.node gPool3p75_pool75_part_0242
    gPool3p75_pool75_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0251 : BasePool := (.node gPool3p75_pool75_part_0235
    gPool3p75_pool75_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0252 : BasePool := (.node gPool3p75_pool75_part_0220
    gPool3p75_pool75_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0253 : BasePool := (.node gPool3p75_pool75_part_0189
    gPool3p75_pool75_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0254 : BasePool := (.node gPool3p75_pool75_part_0126
    gPool3p75_pool75_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0255 : BasePool := (.leaf ⟨((-6335, 1742, -3394), (2030,
    -4031, -5858), (-3230, -5950, 2975)), 4, 5, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0256 : BasePool := (.leaf ⟨((-7327, 314, -950), (986,
    1073,
    -7250), (-170, -7310, -1105)), 2, 1, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0257 : BasePool := (.node gPool3p75_pool75_part_0255
    gPool3p75_pool75_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0258 : BasePool := (.leaf ⟨((-1615, 7030, 1630), (-7174,
    -1745, 418), (782, -1490, 7201)), 4, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0259 : BasePool := (.leaf ⟨((-2639, -4970, 4798), (-1798,
    -4465, -5614), (6670, -3170, 385)), 1, 2, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0260 : BasePool := (.node gPool3p75_pool75_part_0258
    gPool3p75_pool75_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0261 : BasePool := (.node gPool3p75_pool75_part_0257
    gPool3p75_pool75_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0262 : BasePool := (.leaf ⟨((145, 2386, 6998), (4930,
    5185,
    -1870), (-5510, 4702, -1489)), 2, 5, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0263 : BasePool := (.leaf ⟨((6815, 406, -2842), (-2870,
    785,
    -6770), (-70, 7342, 881)), 3, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0264 : BasePool := (.node gPool3p75_pool75_part_0262
    gPool3p75_pool75_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0265 : BasePool := (.leaf ⟨((-785, 6770, -2870), (7342,
    881,
    70), (406, -2842, -6815)), 3, 1, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0266 : BasePool := (.leaf ⟨((847, -70, 7346), (-1210,
    -7295,
    70), (7246, -1210, -847)), 4, 2, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0267 : BasePool := (.node gPool3p75_pool75_part_0265
    gPool3p75_pool75_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0268 : BasePool := (.node gPool3p75_pool75_part_0264
    gPool3p75_pool75_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0269 : BasePool := (.node gPool3p75_pool75_part_0261
    gPool3p75_pool75_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0270 : BasePool := (.leaf ⟨((-3793, -5710, -2774), (-530,
    3505, -6490), (6326, -3130, -2207)), 2, 2, 13,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0271 : BasePool := (.leaf ⟨((5089, 5230, -1198), (5198,
    -5215, -686), (-1330, -370, -7265)), 2, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0272 : BasePool := (.node gPool3p75_pool75_part_0270
    gPool3p75_pool75_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0273 : BasePool := (.leaf ⟨((-65, -6530, -3470), (6158,
    -1969, 3590), (-4094, -2858, 5455)), 1, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0274 : BasePool := (.leaf ⟨((-1073, -4570, -5714), (5510,
    3295, -3670), (4814, -4790, 2927)), 3, 2, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0275 : BasePool := (.node gPool3p75_pool75_part_0273
    gPool3p75_pool75_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0276 : BasePool := (.node gPool3p75_pool75_part_0272
    gPool3p75_pool75_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0277 : BasePool := (.leaf ⟨((-6545, -2890, -1870),
    (-1670,
    -847, 7154), (-3010, 6754, 97)), 4, 5,
    6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0278 : BasePool := (.leaf ⟨((-2465, -6970, -170), (-2378,
    671, 6970), (-6554, 2378, -2465)), 3, 1, 4,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0279 : BasePool := (.node gPool3p75_pool75_part_0277
    gPool3p75_pool75_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0280 : BasePool := (.leaf ⟨((2015, 3194, -6358), (1430,
    -6655, -2890), (-6970, -442, -2431)), 1, 5,
    1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0281 : BasePool := (.leaf ⟨((-6815, 2254, -1778), (-2030,
    -545, 7090), (2030, 7022, 1121)), 1, 5, 7,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0282 : BasePool := (.node gPool3p75_pool75_part_0280
    gPool3p75_pool75_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0283 : BasePool := (.node gPool3p75_pool75_part_0279
    gPool3p75_pool75_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0284 : BasePool := (.node gPool3p75_pool75_part_0276
    gPool3p75_pool75_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0285 : BasePool := (.node gPool3p75_pool75_part_0269
    gPool3p75_pool75_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0286 : BasePool := (.leaf ⟨((4705, 3190, -4730), (-4730,
    -1247, -5546),
    (-3190, 6554, 1247)), 1, 5, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0287 : BasePool := (.leaf ⟨((3857, 6026, 1870), (5974,
    -4193, 1190), (2030,
    890, -7055)), 2, 1, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0288 : BasePool := (.node gPool3p75_pool75_part_0286
    gPool3p75_pool75_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0289 : BasePool := (.leaf ⟨((-401, -7190, 1682), (4682,
    1055, 5626), (-5710,
    1370, 4495)), 2, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0290 : BasePool := (.leaf ⟨((-2975, -6770, 50), (1666,
    -785,
    -7162), (6562, -2870,
    1841)), 2, 2, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0291 : BasePool := (.node gPool3p75_pool75_part_0289
    gPool3p75_pool75_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0292 : BasePool := (.node gPool3p75_pool75_part_0288
    gPool3p75_pool75_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0293 : BasePool := (.leaf ⟨((7135, -230, -1930), (-1178,
    5329, -4990),
    (1546, 5122, 5105)), 2, 4, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0294 : BasePool := (.leaf ⟨((6913, -434, -2590), (-1666,
    4913, -5270), (2030,
    5510, 4495)), 2, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0295 : BasePool := (.node gPool3p75_pool75_part_0293
    gPool3p75_pool75_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0296 : BasePool := (.leaf ⟨((-6815, 2338, -1666), (-2030,
    -6959, -1462),
    (-2030, -890, 7055)), 2, 5, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0297 : BasePool := (.leaf ⟨((5825, -1798, 4186), (4550,
    2639, -5198), (-230,
    6670, 3185)), 2, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0298 : BasePool := (.node gPool3p75_pool75_part_0296
    gPool3p75_pool75_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0299 : BasePool := (.node gPool3p75_pool75_part_0295
    gPool3p75_pool75_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0300 : BasePool := (.node gPool3p75_pool75_part_0292
    gPool3p75_pool75_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0301 : BasePool := (.leaf ⟨((7135, 230, 1930), (1178,
    5329,
    -4990), (-1546, 5122, 5105)), 3, 1, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0302 : BasePool := (.leaf ⟨((6641, 3190, 638), (-1738,
    4705,
    -5434),
    (-2750, 4730, 4975)), 3, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0303 : BasePool := (.node gPool3p75_pool75_part_0301
    gPool3p75_pool75_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0304 : BasePool := (.leaf ⟨((6815, 70, 2870), (406, 7295,
    -1142),
    (-2842, 1210, 6719)), 3, 2, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0305 : BasePool := (.leaf ⟨((7105, 986, 1798), (1670,
    -6545,
    -3010), (1190,
    3298, -6511)), 3, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0306 : BasePool := (.node gPool3p75_pool75_part_0304
    gPool3p75_pool75_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0307 : BasePool := (.node gPool3p75_pool75_part_0303
    gPool3p75_pool75_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0308 : BasePool := (.leaf ⟨((-1615, -5270, 4930), (6602,
    961, 3190),
    (-2914, 5098, 4495)), 4, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0309 : BasePool := (.leaf ⟨((6511, -502, 3470), (170,
    -7265,
    -1370), (3502,
    1286, -6385)), 4, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0310 : BasePool := (.node gPool3p75_pool75_part_0308
    gPool3p75_pool75_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0311 : BasePool := (.leaf ⟨((-7183, -470, -1694), (-1190,
    6545, 3230),
    (1294, 3410, -6433)), 4, 2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0312 : BasePool := (.leaf ⟨((4145, -4730, -3890), (-6074,
    -3775, -1882),
    (-782, 4250, -6001)), 4, 2, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0313 : BasePool := (.node gPool3p75_pool75_part_0311
    gPool3p75_pool75_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0314 : BasePool := (.node gPool3p75_pool75_part_0310
    gPool3p75_pool75_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0315 : BasePool := (.node gPool3p75_pool75_part_0307
    gPool3p75_pool75_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0316 : BasePool := (.node gPool3p75_pool75_part_0300
    gPool3p75_pool75_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0317 : BasePool := (.node gPool3p75_pool75_part_0285
    gPool3p75_pool75_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0318 : BasePool := (.leaf ⟨((-6721,
    1078, 2890), (1910, 6895, 1870), (-2422, 2446, -6545)), 4, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0319 : BasePool := (.leaf ⟨((209, -2462,
    6970), (4370, 5665, 1870), (-5962, 4066, 1615)), 4, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0320 : BasePool := (.node gPool3p75_pool75_part_0318
    gPool3p75_pool75_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0321 : BasePool := (.leaf ⟨((5777, -4586,
    -530), (-4486, -5777, 1090), (-1090, -530, -7295)), 4, 4, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0322 : BasePool := (.leaf ⟨((6305, 3730,
    -1010), (-3170, 3887, -5434), (-2210, 5066, 4913)), 4, 5, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0323 : BasePool := (.node gPool3p75_pool75_part_0321
    gPool3p75_pool75_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0324 : BasePool := (.node gPool3p75_pool75_part_0320
    gPool3p75_pool75_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0325 : BasePool := (.leaf ⟨((-4415, -4846, 3422), (-1870,
    5185, 4930), (-5630, 2078, -4321)), 4, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0326 : BasePool := (.leaf ⟨((1105, -2210, -6970), (2942,
    -6319, 2470), (-6694, -3142, -65)), 2, 1, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0327 : BasePool := (.node gPool3p75_pool75_part_0325
    gPool3p75_pool75_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0328 : BasePool := (.leaf ⟨((1601, -5930, 4118), (1882,
    4415, 5626), (-6970, -170, 2465)), 3, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0329 : BasePool := (.leaf ⟨((1055, 2470, -6890), (-2470,
    6673, 2014), (6890, 2014, 1777)), 4, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0330 : BasePool := (.node gPool3p75_pool75_part_0328
    gPool3p75_pool75_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0331 : BasePool := (.node gPool3p75_pool75_part_0327
    gPool3p75_pool75_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0332 : BasePool := (.node gPool3p75_pool75_part_0324
    gPool3p75_pool75_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0333 : BasePool := (.leaf ⟨((-895, 926, -7282), (-670,
    7295,
    1010), (7310, 782, -799)), 1, 5, 16,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0334 : BasePool := (.leaf ⟨((5329, -1178, -4990), (-230,
    7135, -1930), (5122, 1546, 5105)), 2, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0335 : BasePool := (.node gPool3p75_pool75_part_0333
    gPool3p75_pool75_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0336 : BasePool := (.leaf ⟨((-4895, 2050, 5150), (5150,
    4223, 3214), (-2050, 5714, -4223)), 2, 5, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0337 : BasePool := (.leaf ⟨((785, -4730, 5630), (-1766,
    5375, 4762), (-7138, -1850, -559)), 3, 2, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0338 : BasePool := (.node gPool3p75_pool75_part_0336
    gPool3p75_pool75_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0339 : BasePool := (.node gPool3p75_pool75_part_0335
    gPool3p75_pool75_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0340 : BasePool := (.leaf ⟨((2975, -3730, -5650), (6766,
    1855, 2338), (238, -6110, 4159)), 1, 2,
    17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0341 : BasePool := (.leaf ⟨((-3695, 5410, 3430), (-1490,
    -4577, 5614), (6230, 2114, 3377)), 1, 5, 7,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0342 : BasePool := (.node gPool3p75_pool75_part_0340
    gPool3p75_pool75_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0343 : BasePool := (.leaf ⟨((-5137, 4730, 2434), (-950,
    -4145, 6050), (5234, 3890, 3487)), 2, 2, 10,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0344 : BasePool := (.leaf ⟨((-4097, 170, 6154), (-5930,
    -2095, -3890), (1654, -7090, 1297)), 3, 2, 9,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0345 : BasePool := (.node gPool3p75_pool75_part_0343
    gPool3p75_pool75_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0346 : BasePool := (.node gPool3p75_pool75_part_0342
    gPool3p75_pool75_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0347 : BasePool := (.node gPool3p75_pool75_part_0339
    gPool3p75_pool75_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0348 : BasePool := (.node gPool3p75_pool75_part_0332
    gPool3p75_pool75_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0349 : BasePool := (.leaf ⟨((-1855, 7150, -350), (-6650,
    -1855, -2650),
    (-2650, -350, 6895)), 4, 0, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0350 : BasePool := (.leaf ⟨((-4577, -1490, 5614), (5410,
    -3695, 3430), (2114,
    6230, 3377)), 1, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0351 : BasePool := (.node gPool3p75_pool75_part_0349
    gPool3p75_pool75_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0352 : BasePool := (.leaf ⟨((-6335, 3430, 1670), (-3562,
    -4159, -4970),
    (-1366, -5062, 5215)), 2, 4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0353 : BasePool := (.leaf ⟨((1583, 5494, -4690), (-5494,
    4033, 2870), (4690,
    2870, 4945)), 3, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0354 : BasePool := (.node gPool3p75_pool75_part_0352
    gPool3p75_pool75_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0355 : BasePool := (.node gPool3p75_pool75_part_0351
    gPool3p75_pool75_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0356 : BasePool := (.leaf ⟨((-5089, -5198, 1330), (5230,
    -5215,
    -370), (1198, 686, 7265)), 4, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0357 : BasePool := (.leaf ⟨((3247, 4930, 4454), (-4046,
    -2465, 5678),
    (5270, -4930, 1615)), 2, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0358 : BasePool := (.node gPool3p75_pool75_part_0356
    gPool3p75_pool75_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0359 : BasePool := (.leaf ⟨((3409, 6562, 70), (5650,
    -2975,
    3730),
    (3338, -1666, -6385)), 1, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0360 : BasePool := (.leaf ⟨((2095, -3890, -5930), (-1822,
    -6271, 3470),
    (-6854, 478, -2735)), 1, 1, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0361 : BasePool := (.node gPool3p75_pool75_part_0359
    gPool3p75_pool75_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0362 : BasePool := (.node gPool3p75_pool75_part_0358
    gPool3p75_pool75_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0363 : BasePool := (.node gPool3p75_pool75_part_0355
    gPool3p75_pool75_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0364 : BasePool := (.leaf ⟨((881, 6770, -2842),
    (-7342, 785, -406), (-70, 2870, 6815)), 1, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0365 : BasePool := (.leaf ⟨((-559, 7370, -238), (-6538,
    -385, 3434), (3410, 470, 6545)), 1, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0366 : BasePool := (.node gPool3p75_pool75_part_0364
    gPool3p75_pool75_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0367 : BasePool := (.leaf ⟨((-1727, -6050, 3886), (-6670,
    -145, -3190), (2686, -4250, -5423)), 1, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0368 : BasePool := (.leaf ⟨((1343, -2074, -6970), (4426,
    5857,
    -890), (5770, -4010, 2305)), 1, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0369 : BasePool := (.node gPool3p75_pool75_part_0367
    gPool3p75_pool75_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0370 : BasePool := (.node gPool3p75_pool75_part_0366
    gPool3p75_pool75_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0371 : BasePool := (.leaf ⟨((5185, 3970, -3470),
    (3298, -6239, -2210), (-4114, 2, -6145)), 1, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0372 : BasePool := (.leaf ⟨((6895, 1078, 2446), (-1910,
    6721, 2422), (-1870, -2890, 6545)), 1, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0373 : BasePool := (.node gPool3p75_pool75_part_0371
    gPool3p75_pool75_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0374 : BasePool := (.leaf ⟨((-4847, -4046, -3850),
    (2254, 3247, -6250), (5110, -5270, -895)), 2, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0375 : BasePool := (.leaf ⟨((-6767, -2906, -670),
    (-2806, 6767, -1010), (1010, -670, -7295)), 2, 1, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0376 : BasePool := (.node gPool3p75_pool75_part_0374
    gPool3p75_pool75_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0377 : BasePool := (.node gPool3p75_pool75_part_0373
    gPool3p75_pool75_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0378 : BasePool := (.node gPool3p75_pool75_part_0370
    gPool3p75_pool75_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0379 : BasePool := (.node gPool3p75_pool75_part_0363
    gPool3p75_pool75_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0380 : BasePool := (.node gPool3p75_pool75_part_0348
    gPool3p75_pool75_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0381 : BasePool := (.node gPool3p75_pool75_part_0317
    gPool3p75_pool75_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0382 : BasePool := (.leaf ⟨((1327, 6370, -3514), (-5950,
    -1105, -4250), (-4186, 3590, 4927)), 2, 2,
    6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0383 : BasePool := (.leaf ⟨((719, 5150, -5258), (7358,
    -625,
    394), (-170, -5270, -5185)), 2, 2, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0384 : BasePool := (.node gPool3p75_pool75_part_0382
    gPool3p75_pool75_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0385 : BasePool := (.leaf ⟨((-1055, 5410, -4930), (7310,
    527, -986), (-370, -5014, -5423)), 2, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0386 : BasePool := (.leaf ⟨((-559, -7370, 238), (6538,
    -385,
    3434), (-3410, 470, 6545)), 4, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0387 : BasePool := (.node gPool3p75_pool75_part_0385
    gPool3p75_pool75_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0388 : BasePool := (.node gPool3p75_pool75_part_0384
    gPool3p75_pool75_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0389 : BasePool := (.leaf ⟨((-3247, -5270, -4046), (1610,
    3745, -6170), (6446, -3590, -497)), 4, 2, 13,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0390 : BasePool := (.leaf ⟨((-3247, -1610, -6446), (5270,
    3745, -3590), (4046, -6170, -497)), 4, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0391 : BasePool := (.node gPool3p75_pool75_part_0389
    gPool3p75_pool75_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0392 : BasePool := (.leaf ⟨((-3521, 5678, 3170), (2030,
    -2465, 6670), (6178, 4046, -385)), 4, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0393 : BasePool := (.leaf ⟨((49, 4418, 5930), (4610,
    -4655,
    3430), (5782, 3674, -2785)), 4, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0394 : BasePool := (.node gPool3p75_pool75_part_0392
    gPool3p75_pool75_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0395 : BasePool := (.node gPool3p75_pool75_part_0391
    gPool3p75_pool75_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0396 : BasePool := (.node gPool3p75_pool75_part_0388
    gPool3p75_pool75_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0397 : BasePool := (.leaf ⟨((1073, -4814, -5510), (-5714,
    2927, -3670), (4570, 4790, -3295)), 4, 4,
    16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0398 : BasePool := (.leaf ⟨((4495, 2330, 5390), (-5510,
    -673, 4886), (2030, -6986, 1327)), 4, 5, 8,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0399 : BasePool := (.node gPool3p75_pool75_part_0397
    gPool3p75_pool75_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0400 : BasePool := (.leaf ⟨((-1615, 5962, 4066), (6970,
    209,
    2462), (1870, 4370, -5665)), 4, 5, 17,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0401 : BasePool := (.leaf ⟨((5345, -5110, 70), (-4690,
    -4945, -2870), (2030, 2030, -6815)), 2, 0, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0402 : BasePool := (.node gPool3p75_pool75_part_0400
    gPool3p75_pool75_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0403 : BasePool := (.node gPool3p75_pool75_part_0399
    gPool3p75_pool75_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0404 : BasePool := (.leaf ⟨((4415, -3382, 4874), (170,
    -6001, -4318), (5930, 2690, -3505)), 1, 5,
    9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0405 : BasePool := (.leaf ⟨((-145, 590, -7370), (-3422,
    6529, 590), (6554, 3422, 145)), 2, 1, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0406 : BasePool := (.node gPool3p75_pool75_part_0404
    gPool3p75_pool75_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0407 : BasePool := (.leaf ⟨((-4961, -2402, -4930),
    (-5410,
    1055, 4930), (-898, 6914, -2465)), 2, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0408 : BasePool := (.leaf ⟨((-895, 670, -7310), (-926,
    7295,
    782), (7282, 1010, -799)), 4, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0409 : BasePool := (.node gPool3p75_pool75_part_0407
    gPool3p75_pool75_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0410 : BasePool := (.node gPool3p75_pool75_part_0406
    gPool3p75_pool75_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0411 : BasePool := (.node gPool3p75_pool75_part_0403
    gPool3p75_pool75_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0412 : BasePool := (.node gPool3p75_pool75_part_0396
    gPool3p75_pool75_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0413 : BasePool := (.leaf ⟨((3313, 6530, 1034), (-6610,
    3295, 370), (-134, -1090, 7313)), 4,
    2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0414 : BasePool := (.leaf ⟨((-4607, 3026, -4930), (-4226,
    2543, 5510), (3950, 6250, 145)), 4, 4, 13,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0415 : BasePool := (.node gPool3p75_pool75_part_0413
    gPool3p75_pool75_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0416 : BasePool := (.leaf ⟨((-3247, 1610, 6446), (-5270,
    3745, -3590), (-4046, -6170, -497)), 1, 3,
    17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0417 : BasePool := (.leaf ⟨((-2095, 5570, -4390), (-6670,
    -3103, -754), (-2410, 3746, 5903)), 1, 5, 9,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0418 : BasePool := (.node gPool3p75_pool75_part_0416
    gPool3p75_pool75_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0419 : BasePool := (.node gPool3p75_pool75_part_0415
    gPool3p75_pool75_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0420 : BasePool := (.leaf ⟨((435, 5796, -4572), (5220,
    2997,
    4296), (5220, -3480, -3915)), 0,
    5, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0421 : BasePool := (.leaf ⟨((5185, -5066, 1462), (-4730,
    -5375, -1850), (2330, 362, -7009)), 1, 5, 7,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0422 : BasePool := (.node gPool3p75_pool75_part_0420
    gPool3p75_pool75_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0423 : BasePool := (.leaf ⟨((-2465, 6970, 170), (2378,
    671,
    6970), (6554, 2378, -2465)), 2, 4, 1,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0424 : BasePool := (.leaf ⟨((-2095, -6782, 2074), (7090,
    -1951, 782), (-170, 2210, 7055)), 4, 5, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0425 : BasePool := (.node gPool3p75_pool75_part_0423
    gPool3p75_pool75_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0426 : BasePool := (.node gPool3p75_pool75_part_0422
    gPool3p75_pool75_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0427 : BasePool := (.node gPool3p75_pool75_part_0419
    gPool3p75_pool75_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0428 : BasePool := (.leaf ⟨((4495, 4930, -3190), (-2914,
    -1615, -6602), (-5098, 5270, 961)),
    2, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0429 : BasePool := (.leaf ⟨((5551, -3170, 3718), (4718,
    2015, -5326), (1270, 6370, 3535)), 1, 2,
    12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0430 : BasePool := (.node gPool3p75_pool75_part_0428
    gPool3p75_pool75_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0431 : BasePool := (.leaf ⟨((-1105, 3290, 6530), (-6902,
    1711, -2030), (-2414, -6398, 2815)), 1,
    4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0432 : BasePool := (.leaf ⟨((-4895, 2890, 4730), (5542,
    2431, 4250), (106, 6358, -3775)), 2, 1, 3,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0433 : BasePool := (.node gPool3p75_pool75_part_0431
    gPool3p75_pool75_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0434 : BasePool := (.node gPool3p75_pool75_part_0430
    gPool3p75_pool75_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0435 : BasePool := (.leaf ⟨((-847, -7246, 1210), (-7346,
    847, -70), (-70, -1210, -7295)), 2,
    1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0436 : BasePool := (.leaf ⟨((-3089, -6302, 2330), (530,
    -2785, -6830), (6698, -2686, 1615)), 2, 1, 12,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0437 : BasePool := (.node gPool3p75_pool75_part_0435
    gPool3p75_pool75_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0438 : BasePool := (.leaf ⟨((-6593, -2074, 2630), (-2326,
    -1343, -6890), (2410, -6970, 545)), 4, 1,
    3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0439 : BasePool := (.leaf ⟨((-785, -2870, -6770), (406,
    -6815, 2842), (-7342, -70, 881)), 1, 3, 14,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0440 : BasePool := (.node gPool3p75_pool75_part_0438
    gPool3p75_pool75_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0441 : BasePool := (.node gPool3p75_pool75_part_0437
    gPool3p75_pool75_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0442 : BasePool := (.node gPool3p75_pool75_part_0434
    gPool3p75_pool75_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0443 : BasePool := (.node gPool3p75_pool75_part_0427
    gPool3p75_pool75_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0444 : BasePool := (.node gPool3p75_pool75_part_0412
    gPool3p75_pool75_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0445 : BasePool := (.leaf ⟨((-1615, -7030, -1630), (7174,
    -1745,
    418), (-782, -1490, 7201)), 1, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0446 : BasePool := (.leaf ⟨((4895, -526, 5518), (4370,
    4895,
    -3410),
    (-3410, 5518, 3551)), 2, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0447 : BasePool := (.node gPool3p75_pool75_part_0445
    gPool3p75_pool75_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0448 : BasePool := (.leaf ⟨((-4223, 86, -6070), (5914,
    1727,
    -4090),
    (1370, -7190, -1055)), 4, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0449 : BasePool := (.leaf ⟨((6511, 3470, -502), (3502,
    -6385, 1286), (170,
    -1370, -7265)), 4, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0450 : BasePool := (.node gPool3p75_pool75_part_0448
    gPool3p75_pool75_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0451 : BasePool := (.node gPool3p75_pool75_part_0447
    gPool3p75_pool75_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0452 : BasePool := (.leaf ⟨((1745, 6862, 2134), (5410,
    191,
    -5038), (-4730, 2750, -4975)), 4, 6, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0453 : BasePool := (.leaf ⟨((-4577, 5614, -1490), (-2114,
    -3377,
    -6230), (-5410, -3430, 3695)), 1, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0454 : BasePool := (.node gPool3p75_pool75_part_0452
    gPool3p75_pool75_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0455 : BasePool := (.leaf ⟨((49, -4610, 5782), (-4418,
    -4655, -3674), (5930, -3430, -2785)), 1, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0456 : BasePool := (.leaf ⟨((-6641, -2750, 1738), (-638,
    4975, 5434), (-3190, 4730, -4705)), 1, 3, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0457 : BasePool := (.node gPool3p75_pool75_part_0455
    gPool3p75_pool75_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0458 : BasePool := (.node gPool3p75_pool75_part_0454
    gPool3p75_pool75_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0459 : BasePool := (.node gPool3p75_pool75_part_0451
    gPool3p75_pool75_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0460 : BasePool := (.leaf ⟨((-4097,
    -2210, 5746), (-6110, 2305, -3470), (-754, -6670, -3103)), 1, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0461 : BasePool := (.leaf ⟨((6655, 442,
    -3194), (2890, 2431, 6358), (1430, -6970, 2015)), 1, 5, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0462 : BasePool := (.node gPool3p75_pool75_part_0460
    gPool3p75_pool75_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0463 : BasePool := (.leaf ⟨((1855, 6766,
    2338), (-3730, 2975, -5650), (-6110, 238, 4159)), 1, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0464 : BasePool := (.leaf ⟨((4895, 5150, -2050),
    (4370, -1903, 5654), (3410, -4954, -4303)), 1, 6, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0465 : BasePool := (.node gPool3p75_pool75_part_0463
    gPool3p75_pool75_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0466 : BasePool := (.node gPool3p75_pool75_part_0462
    gPool3p75_pool75_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0467 : BasePool := (.leaf ⟨((385,
    -7370, 470), (-6538, -559, -3410), (3434, -238, -6545)), 2, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0468 : BasePool := (.leaf ⟨((4321, -5510,
    2378), (-922, -3505, -6446), (5930, 3470, -2735)), 2, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0469 : BasePool := (.node gPool3p75_pool75_part_0467
    gPool3p75_pool75_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0470 : BasePool := (.leaf ⟨((4753, 5110,
    -2446), (-4250, 1105, -5950), (-3746, 5230, 3647)), 2, 2, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0471 : BasePool := (.leaf ⟨((1615, 1870,
    -6970), (-2686, 6785, 1198), (6698, 2270, 2161)), 2, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0472 : BasePool := (.node gPool3p75_pool75_part_0470
    gPool3p75_pool75_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0473 : BasePool := (.node gPool3p75_pool75_part_0469
    gPool3p75_pool75_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0474 : BasePool := (.node gPool3p75_pool75_part_0466
    gPool3p75_pool75_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0475 : BasePool := (.node gPool3p75_pool75_part_0459
    gPool3p75_pool75_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0476 : BasePool := (.leaf ⟨((1343, -5770, 4426), (6970,
    2305, 890), (-2074, 4010, 5857)), 2, 3, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0477 : BasePool := (.leaf ⟨((625, 7174, 1682), (5270,
    -1615,
    4930), (5150, 782, -5249)), 2, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0478 : BasePool := (.node gPool3p75_pool75_part_0476
    gPool3p75_pool75_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0479 : BasePool := (.leaf ⟨((1135, 442, -7294), (-5930,
    4369, -658), (4270, 5950, 1025)), 2, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0480 : BasePool := (.leaf ⟨((7105, 1450, -1450), (-1190,
    -1343, -7174), (-1670, 7126, -1057)), 2, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0481 : BasePool := (.node gPool3p75_pool75_part_0479
    gPool3p75_pool75_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0482 : BasePool := (.node gPool3p75_pool75_part_0478
    gPool3p75_pool75_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0483 : BasePool := (.leaf ⟨((-4975, 638, 5434), (2750,
    6641,
    1738), (-4730, 3190, -4705)), 2, 5, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0484 : BasePool := (.leaf ⟨((895, -7310, -670), (-1150,
    527,
    -7286), (7250, 986, -1073)), 2, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0485 : BasePool := (.node gPool3p75_pool75_part_0483
    gPool3p75_pool75_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0486 : BasePool := (.leaf ⟨((-847, -1670, 7154), (-2890,
    -6545, -1870), (6754, -3010, 97)), 3, 2, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0487 : BasePool := (.leaf ⟨((5423, 4990, 614), (-4930,
    5455,
    -790), (-986, 170, 7327)), 3, 2, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0488 : BasePool := (.node gPool3p75_pool75_part_0486
    gPool3p75_pool75_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0489 : BasePool := (.node gPool3p75_pool75_part_0485
    gPool3p75_pool75_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0490 : BasePool := (.node gPool3p75_pool75_part_0482
    gPool3p75_pool75_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0491 : BasePool := (.leaf ⟨((1265, 5830, 4370), (-2438,
    -3841, 5830), (6866, -2438, 1265)), 3, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0492 : BasePool := (.leaf ⟨((-4159, 5062, -3430), (4970,
    5215, 1670), (3562, -1366, -6335)), 3, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0493 : BasePool := (.node gPool3p75_pool75_part_0491
    gPool3p75_pool75_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0494 : BasePool := (.leaf ⟨((6785, -398, -2914), (-1870,
    -6239, -3502), (-2270, 3950, -5825)), 3, 5, 8,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0495 : BasePool := (.leaf ⟨((6433, 3230, 1694), (3410,
    -6545, -470), (1294, 1190, -7183)), 4, 2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0496 : BasePool := (.node gPool3p75_pool75_part_0494
    gPool3p75_pool75_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0497 : BasePool := (.node gPool3p75_pool75_part_0493
    gPool3p75_pool75_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0498 : BasePool := (.leaf ⟨((7009, 1850, -1462), (-362,
    5375, 5066), (2330, -4730, 5185)), 4, 3, 1,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0499 : BasePool := (.leaf ⟨((6319, 2210, -3142), (2942,
    1105, 6694), (2470, -6970, 65)), 4, 3, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0500 : BasePool := (.node gPool3p75_pool75_part_0498
    gPool3p75_pool75_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0501 : BasePool := (.leaf ⟨((5375, 4270, -2750), (2674,
    1025, 6818), (4318, -5950, -799)), 4, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0502 : BasePool := (.leaf ⟨((1105, 2210, -6970), (-2942,
    -6319, -2470), (-6694, 3142, -65)), 4, 4, 6,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0503 : BasePool := (.node gPool3p75_pool75_part_0501
    gPool3p75_pool75_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0504 : BasePool := (.node gPool3p75_pool75_part_0500
    gPool3p75_pool75_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0505 : BasePool := (.node gPool3p75_pool75_part_0497
    gPool3p75_pool75_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0506 : BasePool := (.node gPool3p75_pool75_part_0490
    gPool3p75_pool75_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0507 : BasePool := (.node gPool3p75_pool75_part_0475
    gPool3p75_pool75_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0508 : BasePool := (.node gPool3p75_pool75_part_0444
    gPool3p75_pool75_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0509 : BasePool := (.node gPool3p75_pool75_part_0381
    gPool3p75_pool75_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p75_pool75_part_0510 : BasePool := (.node gPool3p75_pool75_part_0254
    gPool3p75_pool75_part_0509)

/-- Generated certificate root. -/
noncomputable def pool75 : BasePool := gPool3p75_pool75_part_0510

theorem pool75_ok : poolValid 17 29 dirs17 dirs29 pool75 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
