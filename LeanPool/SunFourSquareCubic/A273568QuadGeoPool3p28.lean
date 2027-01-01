/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p28 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool28` for the quad geo pool3p28 case. -/
noncomputable abbrev gPool3p28_pool28_part_0000 : BasePool := (.leaf ⟨((545, -6890, 2630), (6970,
    1343, 2074), (-2410, 2326, 6593)), 3, 5, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0001 : BasePool := (.leaf ⟨((-1745, -5410, -4730), (3970,
    -4783,
    4006), (-5990, -1594, 4033)), 3, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0002 : BasePool := (.node gPool3p28_pool28_part_0000
    gPool3p28_pool28_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0003 : BasePool := (.leaf ⟨((-1105, 6970, 2210), (950,
    2353,
    -6946), (-7250, -754, -1247)), 3, 5, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0004 : BasePool := (.leaf ⟨((-1265, -6994, -2042),
    (-4030,
    -1055,
    6110), (-6070, 2158, -3631)), 3, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0005 : BasePool := (.node gPool3p28_pool28_part_0003
    gPool3p28_pool28_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0006 : BasePool := (.node gPool3p28_pool28_part_0002
    gPool3p28_pool28_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0007 : BasePool := (.leaf ⟨((-1105, -7310, 170),
    (-3250, 337, -6634), (6550, -1066, -3263)), 3, 5, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0008 : BasePool := (.leaf ⟨((-3745, 2062, -6034),
    (4990, -3409, -4262), (-3970, -6230, 335)), 3, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0009 : BasePool := (.node gPool3p28_pool28_part_0007
    gPool3p28_pool28_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0010 : BasePool := (.leaf ⟨((4145, -3890,
    4730), (6050, 3487, -2434), (-950, 5234, 5137)), 3, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0011 : BasePool := (.leaf ⟨((-4945, -5306, 1442),
    (2870, -4145, -5410), (4690, -3058, 4831)), 3, 5, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0012 : BasePool := (.node gPool3p28_pool28_part_0010
    gPool3p28_pool28_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0013 : BasePool := (.node gPool3p28_pool28_part_0009
    gPool3p28_pool28_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0014 : BasePool := (.node gPool3p28_pool28_part_0006
    gPool3p28_pool28_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0015 : BasePool := (.leaf ⟨((7295, -530, -1090), (1090,
    5777, 4486), (530, -4586, 5777)), 3, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0016 : BasePool := (.leaf ⟨((-6895,
    2650, 350), (-2330, -6433, 2806), (1310, 2506, 6833)), 3, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0017 : BasePool := (.node gPool3p28_pool28_part_0015
    gPool3p28_pool28_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0018 : BasePool := (.leaf ⟨((-1615,
    4066, -5962), (1870, -5665, -4370), (-6970, -2462, 209)), 3, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0019 : BasePool := (.leaf ⟨((-5185,
    -974, -5182), (1870, -7135, -530), (-4930, -1682, 5249)), 3, 5, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0020 : BasePool := (.node gPool3p28_pool28_part_0018
    gPool3p28_pool28_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0021 : BasePool := (.node gPool3p28_pool28_part_0017
    gPool3p28_pool28_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0022 : BasePool := (.leaf ⟨((2815, 6398, -2414), (-2030,
    -1711, -6902), (-6530, 3290, 1105)), 3, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0023 : BasePool := (.leaf ⟨((2815, 6818, 526), (-6530,
    2849,
    -1982), (-2030, 290, 7105)), 3, 6, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0024 : BasePool := (.node gPool3p28_pool28_part_0022
    gPool3p28_pool28_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0025 : BasePool := (.leaf ⟨((5185, -4318, -3026), (5230,
    4751, 2182), (670, -3670, 6385)), 3, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0026 : BasePool := (.leaf ⟨((-1025, 7322, 154), (3850,
    671,
    -6278), (-6230, -790, -3905)), 3, 6, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0027 : BasePool := (.node gPool3p28_pool28_part_0025
    gPool3p28_pool28_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0028 : BasePool := (.node gPool3p28_pool28_part_0024
    gPool3p28_pool28_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0029 : BasePool := (.node gPool3p28_pool28_part_0021
    gPool3p28_pool28_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0030 : BasePool := (.node gPool3p28_pool28_part_0014
    gPool3p28_pool28_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0031 : BasePool := (.leaf ⟨((-895, 7078, 1946), (6490,
    1679,
    -3122), (-3430, 1330, -6415)),
    3, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0032 : BasePool := (.leaf ⟨((5105, 5122, -1546), (-4990,
    5329, 1178), (1930, 230, 7135)), 3, 6, 12,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0033 : BasePool := (.node gPool3p28_pool28_part_0031
    gPool3p28_pool28_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0034 : BasePool := (.leaf ⟨((-7295, -406, -1142), (-70,
    -6815, 2870), (-1210, 2842, 6719)), 3, 6,
    13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0035 : BasePool := (.leaf ⟨((145, 7250, 1450), (-590,
    1457,
    -7226), (-7370, 26, 607)), 3, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0036 : BasePool := (.node gPool3p28_pool28_part_0034
    gPool3p28_pool28_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0037 : BasePool := (.node gPool3p28_pool28_part_0033
    gPool3p28_pool28_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0038 : BasePool := (.leaf ⟨((5105, 5350, 50), (-1930,
    1777,
    6914), (4990, -4786, 2623)), 3, 6, 13,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0039 : BasePool := (.leaf ⟨((3775, -6334, 562), (3730,
    2735,
    5770), (-5150, -2662, 4591)), 3, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0040 : BasePool := (.node gPool3p28_pool28_part_0038
    gPool3p28_pool28_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0041 : BasePool := (.leaf ⟨((2543, -3026, 6250), (-4226,
    4607, 3950), (-5510, -4930, -145)), 4, 1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0042 : BasePool := (.leaf ⟨((145, 5510, -4930), (6998,
    1489,
    1870), (2386, -4702, -5185)), 4, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0043 : BasePool := (.node gPool3p28_pool28_part_0041
    gPool3p28_pool28_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0044 : BasePool := (.node gPool3p28_pool28_part_0040
    gPool3p28_pool28_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0045 : BasePool := (.node gPool3p28_pool28_part_0037
    gPool3p28_pool28_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0046 : BasePool := (.leaf ⟨((-5423, 986, -4930), (4486,
    4223, -4090), (2270, -5990, -3695)), 4, 1,
    8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0047 : BasePool := (.leaf ⟨((2833, 4394, -5230), (106,
    5633,
    4790), (6830, -1910, 2095)), 4, 1, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0048 : BasePool := (.node gPool3p28_pool28_part_0046
    gPool3p28_pool28_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0049 : BasePool := (.leaf ⟨((4145, 5410, -2870), (-3058,
    4831, 4690), (5306, -1442, 4945)), 4, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0050 : BasePool := (.leaf ⟨((-1393, -1274, 7150), (-3926,
    6257, 350), (-6110, -3730, -1855)), 4, 1, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0051 : BasePool := (.node gPool3p28_pool28_part_0049
    gPool3p28_pool28_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0052 : BasePool := (.node gPool3p28_pool28_part_0048
    gPool3p28_pool28_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0053 : BasePool := (.leaf ⟨((-559, 7138, -1850), (5630,
    -785, -4730), (-4762, -1766, -5375)), 4, 1,
    13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0054 : BasePool := (.leaf ⟨((-2785, -530, -6830), (6302,
    -3089, -2330), (-2686, -6698, 1615)), 4, 1, 14,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0055 : BasePool := (.node gPool3p28_pool28_part_0053
    gPool3p28_pool28_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0056 : BasePool := (.leaf ⟨((-3311, -4798, 4550), (370,
    -5215, -5230), (6602, -2114, 2575)), 4, 1,
    14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0057 : BasePool := (.leaf ⟨((-3695, 5990, 2270), (5878,
    2129, 3950), (2546, 3778, -5825)), 4, 1, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0058 : BasePool := (.node gPool3p28_pool28_part_0056
    gPool3p28_pool28_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0059 : BasePool := (.node gPool3p28_pool28_part_0055
    gPool3p28_pool28_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0060 : BasePool := (.node gPool3p28_pool28_part_0052
    gPool3p28_pool28_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0061 : BasePool := (.node gPool3p28_pool28_part_0045
    gPool3p28_pool28_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0062 : BasePool := (.node gPool3p28_pool28_part_0030
    gPool3p28_pool28_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0063 : BasePool := (.leaf ⟨((-3487, 2434, -6050), (5234,
    5137,
    -950), (3890, -4730, -4145)), 4, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0064 : BasePool := (.leaf ⟨((-5215, 5230, 370), (-5198,
    -5089,
    -1330), (-686, -1198, 7265)), 4, 1, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0065 : BasePool := (.node gPool3p28_pool28_part_0063
    gPool3p28_pool28_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0066 : BasePool := (.leaf ⟨((895, 5270, -5110), (5446,
    2975,
    4022), (4922, -4250, -3521)), 4, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0067 : BasePool := (.leaf ⟨((-6239, 2210, -3298), (2,
    6145,
    4114),
    (3970, 3470, -5185)), 4, 3, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0068 : BasePool := (.node gPool3p28_pool28_part_0066
    gPool3p28_pool28_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0069 : BasePool := (.node gPool3p28_pool28_part_0065
    gPool3p28_pool28_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0070 : BasePool := (.leaf ⟨((-4607, -4930, 3026), (5710,
    -4495, 1370), (926, 3190, 6607)), 4, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0071 : BasePool := (.leaf ⟨((5615, -2630, 4030), (4454,
    5185,
    -2822), (-1822, 4570, 5521)), 4, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0072 : BasePool := (.node gPool3p28_pool28_part_0070
    gPool3p28_pool28_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0073 : BasePool := (.leaf ⟨((-5567, 3170, -3694), (-2270,
    -6655, -2290), (-4306, -590, 5983)), 4, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0074 : BasePool := (.leaf ⟨((-5215, 5230, 370), (-2114,
    -2575, 6602), (4798, 4550, 3311)), 4, 3, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0075 : BasePool := (.node gPool3p28_pool28_part_0073
    gPool3p28_pool28_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0076 : BasePool := (.node gPool3p28_pool28_part_0072
    gPool3p28_pool28_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0077 : BasePool := (.node gPool3p28_pool28_part_0069
    gPool3p28_pool28_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0078 : BasePool := (.leaf ⟨((3887,
    -5066, 3730), (-5434, -4913, -1010), (3170, -2210, -6305)), 4, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0079 : BasePool := (.leaf ⟨((5665,
    -1870, 4370), (-3502, -6239, 1870), (3214, -3502, -5665)), 4, 4, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0080 : BasePool := (.node gPool3p28_pool28_part_0078
    gPool3p28_pool28_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0081 : BasePool := (.leaf ⟨((-4847, 4046, -3850), (-2254,
    3247, 6250), (5110, 5270, -895)), 4, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0082 : BasePool := (.leaf ⟨((5249, -1682, 4930), (-530,
    -7135, -1870), (5182, 974, -5185)), 4, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0083 : BasePool := (.node gPool3p28_pool28_part_0081
    gPool3p28_pool28_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0084 : BasePool := (.node gPool3p28_pool28_part_0080
    gPool3p28_pool28_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0085 : BasePool := (.leaf ⟨((6511, -3298, 1190), (3170,
    4465, -4970), (1498, 4886, 5345)), 4, 4, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0086 : BasePool := (.leaf ⟨((3409, 3338, -5650), (70,
    -6385,
    -3730), (-6562, 1666, -2975)), 4, 4, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0087 : BasePool := (.node gPool3p28_pool28_part_0085
    gPool3p28_pool28_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0088 : BasePool := (.leaf ⟨((-5825, 3950, 2270), (3502,
    6239, -1870), (-2914, -398, -6785)), 4, 4, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0089 : BasePool := (.leaf ⟨((-5279, 4922, 1610), (-1610,
    -3745, 6170), (4922, 4054, 3745)), 4, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0090 : BasePool := (.node gPool3p28_pool28_part_0088
    gPool3p28_pool28_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0091 : BasePool := (.node gPool3p28_pool28_part_0087
    gPool3p28_pool28_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0092 : BasePool := (.node gPool3p28_pool28_part_0084
    gPool3p28_pool28_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0093 : BasePool := (.node gPool3p28_pool28_part_0077
    gPool3p28_pool28_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0094 : BasePool := (.leaf ⟨((-3775, -5150, 3730), (562,
    -4591, -5770), (6334, -2662,
    2735)), 4, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0095 : BasePool := (.leaf ⟨((1615, -6970, -1870), (-5962,
    -209, -4370), (4066, 2462,
    -5665)), 4, 4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0096 : BasePool := (.node gPool3p28_pool28_part_0094
    gPool3p28_pool28_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0097 : BasePool := (.leaf ⟨((2017, 1094, -7030), (6694,
    -2767, 1490), (-2410,
    -6770, -1745)), 4, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0098 : BasePool := (.leaf ⟨((-3295, 6610, 370), (-782,
    -799,
    7310), (6574, 3218,
    1055)), 4, 4, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0099 : BasePool := (.node gPool3p28_pool28_part_0097
    gPool3p28_pool28_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0100 : BasePool := (.node gPool3p28_pool28_part_0096
    gPool3p28_pool28_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0101 : BasePool := (.leaf ⟨((-2273, 6914, 1310), (2414,
    -527, 6970),
    (6610, 2570, -2095)), 4, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0102 : BasePool := (.leaf ⟨((-6001, -782, -4250), (-3730,
    -2735, 5770),
    (-2182, 6826, 1825)), 4, 4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0103 : BasePool := (.node gPool3p28_pool28_part_0101
    gPool3p28_pool28_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0104 : BasePool := (.leaf ⟨((-3281, -4642, 4730), (-1870,
    -4415,
    -5630), (6358, -3694, 785)), 4, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0105 : BasePool := (.leaf ⟨((625, -7174, 1682), (-5270,
    -1615, -4930),
    (5150, -782, -5249)), 4, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0106 : BasePool := (.node gPool3p28_pool28_part_0104
    gPool3p28_pool28_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0107 : BasePool := (.node gPool3p28_pool28_part_0103
    gPool3p28_pool28_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0108 : BasePool := (.node gPool3p28_pool28_part_0100
    gPool3p28_pool28_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0109 : BasePool := (.leaf ⟨((4145, 5950, 1450),
    (-5410, 2737, 4234), (2870, -3434, 5887)), 4, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0110 : BasePool := (.leaf ⟨((-4655, -5746, -22), (-1330,
    1105, -7190), (5590, -4522, -1729)), 4, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0111 : BasePool := (.node gPool3p28_pool28_part_0109
    gPool3p28_pool28_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0112 : BasePool := (.leaf ⟨((-2255, -6970, 1010),
    (-4310, 527, -5986), (5570, -2414, -4223)), 4, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0113 : BasePool := (.leaf ⟨((3425, 4114, -5102),
    (-5230, 5185, 670), (3950, 3298, 5311)), 4, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0114 : BasePool := (.node gPool3p28_pool28_part_0112
    gPool3p28_pool28_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0115 : BasePool := (.node gPool3p28_pool28_part_0111
    gPool3p28_pool28_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0116 : BasePool := (.leaf ⟨((6785, 1198,
    2686), (2270, 2161, -6698), (-1870, 6970, 1615)), 4, 6, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0117 : BasePool := (.leaf ⟨((-3505, -5510,
    -3470), (5930, -1073, -4286), (2690, -4814, 4927)), 4, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0118 : BasePool := (.node gPool3p28_pool28_part_0116
    gPool3p28_pool28_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0119 : BasePool := (.leaf ⟨((385, 7238,
    1466), (-470, -1441, 7238), (7370, -470, 385)), 4, 6, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0120 : BasePool := (.leaf ⟨((-895, 7282, -926),
    (-7310, -799, 782), (670, 1010, 7295)), 4, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0121 : BasePool := (.node gPool3p28_pool28_part_0119
    gPool3p28_pool28_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0122 : BasePool := (.node gPool3p28_pool28_part_0118
    gPool3p28_pool28_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0123 : BasePool := (.node gPool3p28_pool28_part_0115
    gPool3p28_pool28_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0124 : BasePool := (.node gPool3p28_pool28_part_0108
    gPool3p28_pool28_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0125 : BasePool := (.node gPool3p28_pool28_part_0093
    gPool3p28_pool28_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0126 : BasePool := (.node gPool3p28_pool28_part_0062
    gPool3p28_pool28_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0127 : BasePool := (.leaf ⟨((-5455, 3130, -3890), (-3590,
    -6463, -166), (-3470, 1766, 6287)), 4, 6, 11,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0128 : BasePool := (.leaf ⟨((1105, -5950, 4250), (6370,
    -1327, -3514), (3590, 4186, 4927)), 4, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0129 : BasePool := (.node gPool3p28_pool28_part_0127
    gPool3p28_pool28_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0130 : BasePool := (.leaf ⟨((-335, -6034, 4262), (3970,
    -3745, -4990), (6230, 2062, 3409)), 4, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0131 : BasePool := (.leaf ⟨((7265, -842, -1094), (1370,
    5119, 5158), (170, -5270, 5185)), 4, 6, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0132 : BasePool := (.node gPool3p28_pool28_part_0130
    gPool3p28_pool28_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0133 : BasePool := (.node gPool3p28_pool28_part_0129
    gPool3p28_pool28_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0134 : BasePool := (.leaf ⟨((-4495, -2030, -5510), (4930,
    2465, -4930), (3190, -6670, -145)), 4, 0, 11,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0135 : BasePool := (.leaf ⟨((-2805, -3060, 6120), (-3060,
    -5355, -4080), (6120, -4080, 765)), 0, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0136 : BasePool := (.node gPool3p28_pool28_part_0134
    gPool3p28_pool28_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0137 : BasePool := (.leaf ⟨((145, 7250, 1450), (7250,
    145,
    -1450), (-1450, 1450, -7105)), 3, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0138 : BasePool := (.leaf ⟨((1615, -1870, 6970), (5270,
    5185, 170), (-4930, 4930, 2465)), 3, 0, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0139 : BasePool := (.node gPool3p28_pool28_part_0137
    gPool3p28_pool28_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0140 : BasePool := (.node gPool3p28_pool28_part_0136
    gPool3p28_pool28_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0141 : BasePool := (.node gPool3p28_pool28_part_0133
    gPool3p28_pool28_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0142 : BasePool := (.leaf ⟨((-2805, 3060, -6120), (3060,
    -5355, -4080), (-6120, -4080, 765)), 0, 0,
    0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0143 : BasePool := (.leaf ⟨((1105, -5950, 4250), (4250,
    -2975, -5270), (5950, 3230, 2975)), 4, 0, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0144 : BasePool := (.node gPool3p28_pool28_part_0142
    gPool3p28_pool28_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0145 : BasePool := (.leaf ⟨((2465, 4930, -4930), (-6970,
    1615, -1870), (-170, 5270, 5185)), 3, 0, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0146 : BasePool := (.leaf ⟨((-4437, -4284, 4080), (5916,
    -3213, 3060), (0, 5100, 5355)), 0, 4, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0147 : BasePool := (.node gPool3p28_pool28_part_0145
    gPool3p28_pool28_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0148 : BasePool := (.node gPool3p28_pool28_part_0144
    gPool3p28_pool28_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0149 : BasePool := (.leaf ⟨((1105, -170, 7310), (-2210,
    -7055, 170), (6970, -2210, -1105)), 2, 0, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0150 : BasePool := (.leaf ⟨((-867, 0, -7344), (0, 7395,
    0),
    (7344, 0, -867)), 0, 3, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0151 : BasePool := (.node gPool3p28_pool28_part_0149
    gPool3p28_pool28_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0152 : BasePool := (.leaf ⟨((-4321, 5510, -2378), (3422,
    -145, -6554), (-4930, -4930, -2465)), 2, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0153 : BasePool := (.leaf ⟨((145, 638, 7366), (-3190,
    -6641,
    638), (6670, -3190, 145)), 3, 6, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0154 : BasePool := (.node gPool3p28_pool28_part_0152
    gPool3p28_pool28_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0155 : BasePool := (.node gPool3p28_pool28_part_0151
    gPool3p28_pool28_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0156 : BasePool := (.node gPool3p28_pool28_part_0148
    gPool3p28_pool28_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0157 : BasePool := (.node gPool3p28_pool28_part_0141
    gPool3p28_pool28_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0158 : BasePool := (.leaf ⟨((-5249, -1682, -4930),
    (-3190,
    -4495, 4930), (-4118, 5626, 2465)), 2,
    1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0159 : BasePool := (.leaf ⟨((-2465, 6902, -986), (6670,
    2639, 1798), (2030, -290, -7105)), 3, 6, 6,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0160 : BasePool := (.node gPool3p28_pool28_part_0158
    gPool3p28_pool28_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0161 : BasePool := (.leaf ⟨((-765, -4080, 6120), (7344,
    -765, 408), (408, 6120, 4131)), 0, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0162 : BasePool := (.leaf ⟨((-5713, 1450, 4466), (2030,
    7105, 290), (-4234, 1450, -5887)), 3, 2, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0163 : BasePool := (.node gPool3p28_pool28_part_0161
    gPool3p28_pool28_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0164 : BasePool := (.node gPool3p28_pool28_part_0160
    gPool3p28_pool28_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0165 : BasePool := (.leaf ⟨((1615, -6970, 1870), (-1258,
    1615, 7106), (-7106, -1870, -833)), 3, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0166 : BasePool := (.leaf ⟨((-4275, -4500, 4020), (5700,
    -1395, 4500), (-1980, 5700, 4275)), 0, 0, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0167 : BasePool := (.node gPool3p28_pool28_part_0165
    gPool3p28_pool28_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0168 : BasePool := (.leaf ⟨((-6165, -720, -4020), (-4080,
    765, 6120), (-180, 7320, -1035)), 0, 0, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0169 : BasePool := (.leaf ⟨((4063, -5950, 1666), (-1666,
    -2975, -6562), (5950, 3230, -2975)), 3, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0170 : BasePool := (.node gPool3p28_pool28_part_0168
    gPool3p28_pool28_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0171 : BasePool := (.node gPool3p28_pool28_part_0167
    gPool3p28_pool28_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0172 : BasePool := (.node gPool3p28_pool28_part_0164
    gPool3p28_pool28_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0173 : BasePool := (.leaf ⟨((4913, -2210, 5066), (-1666,
    -7055, -1462), (5270, -170,
    -5185)), 3, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0174 : BasePool := (.leaf ⟨((4063, 1666, -5950), (5950,
    -2975, 3230), (-1666, -6562,
    -2975)), 2, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0175 : BasePool := (.node gPool3p28_pool28_part_0173
    gPool3p28_pool28_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0176 : BasePool := (.leaf ⟨((-6435, 1080, -3480), (3480,
    3915, -5220), (1080,
    -6180, -3915)), 0, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0177 : BasePool := (.leaf ⟨((-6239, 3298, 2210), (3502,
    6511, 170), (-1870, 1190,
    -7055)), 2, 1, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0178 : BasePool := (.node gPool3p28_pool28_part_0176
    gPool3p28_pool28_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0179 : BasePool := (.node gPool3p28_pool28_part_0175
    gPool3p28_pool28_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0180 : BasePool := (.leaf ⟨((-527, 2414, -6970), (-7310,
    -1105, 170),
    (-986, 6902, 2465)), 4, 1, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0181 : BasePool := (.leaf ⟨((5345, 5110, 70), (4690,
    -4945,
    2870), (2030,
    -2030, -6815)), 4, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0182 : BasePool := (.node gPool3p28_pool28_part_0180
    gPool3p28_pool28_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0183 : BasePool := (.leaf ⟨((-2975, -3730, -5650),
    (-4250,
    -3775, 4730),
    (-5270, 5150, -625)), 4, 0, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0184 : BasePool := (.leaf ⟨((4725, 2520, -5100), (-3480,
    6525, 0), (4500,
    2400, 5355)), 0, 0, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0185 : BasePool := (.node gPool3p28_pool28_part_0183
    gPool3p28_pool28_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0186 : BasePool := (.node gPool3p28_pool28_part_0182
    gPool3p28_pool28_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0187 : BasePool := (.node gPool3p28_pool28_part_0179
    gPool3p28_pool28_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0188 : BasePool := (.node gPool3p28_pool28_part_0172
    gPool3p28_pool28_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0189 : BasePool := (.node gPool3p28_pool28_part_0157
    gPool3p28_pool28_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0190 : BasePool := (.leaf ⟨((-1395, -4500,
    -5700), (-5700, 4275, -1980), (4500, 4020, -4275)), 0, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0191 : BasePool := (.leaf ⟨((5355, 780, 5040),
    (-3060, -5355, 4080), (4080, -5040, -3555)), 0, 0, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0192 : BasePool := (.node gPool3p28_pool28_part_0190
    gPool3p28_pool28_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0193 : BasePool := (.leaf ⟨((545, 6970,
    2410), (2030, -2465, 6670), (7090, 170, -2095)), 4, 0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0194 : BasePool := (.leaf ⟨((-7105, -290, -2030),
    (1610, 3745, -6170), (1270, -6370, -3535)), 4, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0195 : BasePool := (.node gPool3p28_pool28_part_0193
    gPool3p28_pool28_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0196 : BasePool := (.node gPool3p28_pool28_part_0192
    gPool3p28_pool28_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0197 : BasePool := (.leaf ⟨((6545,
    -1190, -3230), (-290, -7105, 2030), (-3430, -1670, -6335)), 4, 0, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0198 : BasePool := (.leaf ⟨((1485,
    -4620, 5580), (-3780, 4365, 4620), (-6180, -3780, -1485)), 0, 0, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0199 : BasePool := (.node gPool3p28_pool28_part_0197
    gPool3p28_pool28_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0200 : BasePool := (.leaf ⟨((3915, 1080, 6180), (-3480,
    6435, 1080), (-5220, -3480, 3915)), 0, 0, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0201 : BasePool := (.leaf ⟨((3915, -1080, -6180), (3480,
    6435, 1080), (5220, -3480, 3915)), 0, 0, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0202 : BasePool := (.node gPool3p28_pool28_part_0200
    gPool3p28_pool28_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0203 : BasePool := (.node gPool3p28_pool28_part_0199
    gPool3p28_pool28_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0204 : BasePool := (.node gPool3p28_pool28_part_0196
    gPool3p28_pool28_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0205 : BasePool := (.leaf ⟨((-765, 720, 7320), (-4080,
    -6165, 180), (6120, -4020, 1035)), 0, 0, 17,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0206 : BasePool := (.leaf ⟨((5105, -3250, -4250), (-4250,
    1105, -5950), (3250, 6550, -1105)), 2, 0, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0207 : BasePool := (.node gPool3p28_pool28_part_0205
    gPool3p28_pool28_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0208 : BasePool := (.leaf ⟨((-545, 7090, 2030), (2410,
    2095,
    -6670), (-6970, 170, -2465)), 2, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0209 : BasePool := (.leaf ⟨((-1105, 7250, -950), (4250,
    -145, -6050), (-5950, -1450, -4145)), 2, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0210 : BasePool := (.node gPool3p28_pool28_part_0208
    gPool3p28_pool28_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0211 : BasePool := (.node gPool3p28_pool28_part_0207
    gPool3p28_pool28_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0212 : BasePool := (.leaf ⟨((-2095, -3890, 5930), (-4390,
    -4145, -4270), (5570, -4730, -1135)), 3,
    0, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0213 : BasePool := (.leaf ⟨((-545, 6110, -4130), (6890,
    -1055, -2470), (-2630, -4030, -5615)), 3, 0,
    10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0214 : BasePool := (.node gPool3p28_pool28_part_0212
    gPool3p28_pool28_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0215 : BasePool := (.leaf ⟨((2735, -3470, 5930), (-5770,
    2305, 4010), (-3730, -6110, -1855)), 3,
    0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0216 : BasePool := (.leaf ⟨((-7055, 2210, -170), (1190,
    4255, 5930), (1870, 5630, -4415)), 3, 0, 17,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0217 : BasePool := (.node gPool3p28_pool28_part_0215
    gPool3p28_pool28_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0218 : BasePool := (.node gPool3p28_pool28_part_0214
    gPool3p28_pool28_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0219 : BasePool := (.node gPool3p28_pool28_part_0211
    gPool3p28_pool28_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0220 : BasePool := (.node gPool3p28_pool28_part_0204
    gPool3p28_pool28_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0221 : BasePool := (.leaf ⟨((2575, -6550, 2270), (-5230,
    -3425, -3950),
    (4550, -230, -5825)), 4, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0222 : BasePool := (.leaf ⟨((5215, 1670, 4970), (-3230,
    6545, 1190), (-4130,
    -3010, 5345)), 4, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0223 : BasePool := (.node gPool3p28_pool28_part_0221
    gPool3p28_pool28_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0224 : BasePool := (.leaf ⟨((-3123, -5964, 3060), (-4020,
    -1035, -6120),
    (5364, -4248, -2805)), 0, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0225 : BasePool := (.leaf ⟨((5133, 1044, 5220), (-4500,
    4725, 3480), (-2844,
    -5592, 3915)), 0, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0226 : BasePool := (.node gPool3p28_pool28_part_0224
    gPool3p28_pool28_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0227 : BasePool := (.node gPool3p28_pool28_part_0223
    gPool3p28_pool28_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0228 : BasePool := (.leaf ⟨((6525, 2400, 2520), (2784,
    -6813, -720),
    (2088, 1584, -6915)), 0, 1, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0229 : BasePool := (.leaf ⟨((3213, 5484, -3780), (5100,
    -4725, -2520),
    (-4284, -1512, -5835)), 0, 1, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0230 : BasePool := (.node gPool3p28_pool28_part_0228
    gPool3p28_pool28_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0231 : BasePool := (.leaf ⟨((3213, 3060, -5916), (6516,
    -2805,
    2088), (-1380, -6120, -3915)), 0, 2, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0232 : BasePool := (.leaf ⟨((6165, -4080, -180), (-3648,
    -5355,
    -3564), (1836, 3060, -6477)), 0, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0233 : BasePool := (.node gPool3p28_pool28_part_0231
    gPool3p28_pool28_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0234 : BasePool := (.node gPool3p28_pool28_part_0230
    gPool3p28_pool28_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0235 : BasePool := (.node gPool3p28_pool28_part_0227
    gPool3p28_pool28_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0236 : BasePool := (.leaf ⟨((5643, 4620,
    1224), (-2676, 1485, 6732), (3960, -5580, 2805)), 0, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0237 : BasePool := (.leaf ⟨((4725, -2520, 5100),
    (1512, -5835, -4284), (5484, 3780, -3213)), 0, 2, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0238 : BasePool := (.node gPool3p28_pool28_part_0236
    gPool3p28_pool28_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0239 : BasePool := (.leaf ⟨((3285, -4080,
    5220), (-4992, -5355, -1044), (4356, -3060, -5133)), 0, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0240 : BasePool := (.leaf ⟨((1035, 7320, -180),
    (-456, -117, -7380), (-7308, 1044, 435)), 0, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0241 : BasePool := (.node gPool3p28_pool28_part_0239
    gPool3p28_pool28_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0242 : BasePool := (.node gPool3p28_pool28_part_0238
    gPool3p28_pool28_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0243 : BasePool := (.leaf ⟨((-2205,
    -2160, -6720), (-7056, 483, 2160), (-192, 7056, -2205)), 0, 4, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0244 : BasePool := (.leaf ⟨((-7245, -396,
    1428), (-1260, 5397, -4896), (-780, -5040, -5355)), 0, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0245 : BasePool := (.node gPool3p28_pool28_part_0243
    gPool3p28_pool28_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0246 : BasePool := (.leaf ⟨((-5835,
    -4284, 1512), (-3780, 3213, -5484), (2520, -5100, -4725)), 0, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0247 : BasePool := (.leaf ⟨((-765, 408,
    -7344), (-7320, -765, 720), (-720, 7344, 483)), 0, 6, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0248 : BasePool := (.node gPool3p28_pool28_part_0246
    gPool3p28_pool28_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0249 : BasePool := (.node gPool3p28_pool28_part_0245
    gPool3p28_pool28_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0250 : BasePool := (.node gPool3p28_pool28_part_0242
    gPool3p28_pool28_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0251 : BasePool := (.node gPool3p28_pool28_part_0235
    gPool3p28_pool28_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0252 : BasePool := (.node gPool3p28_pool28_part_0220
    gPool3p28_pool28_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0253 : BasePool := (.node gPool3p28_pool28_part_0189
    gPool3p28_pool28_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0254 : BasePool := (.node gPool3p28_pool28_part_0126
    gPool3p28_pool28_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0255 : BasePool := (.leaf ⟨((6645, -1800, -2700), (3240,
    3339, 5748), (-180, -6348,
    3789)), 0, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0256 : BasePool := (.leaf ⟨((5355, 2160, 4620), (0,
    -6699,
    3132), (5100, -2268, -4851)),
    0, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0257 : BasePool := (.node gPool3p28_pool28_part_0255
    gPool3p28_pool28_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0258 : BasePool := (.leaf ⟨((405, -7380, -240), (-3540,
    -405, 6480), (-6480, -240,
    -3555)), 0, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0259 : BasePool := (.leaf ⟨((-435, -180, 7380), (-5220,
    5235, -180), (-5220, -5220, -435)),
    0, 0, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0260 : BasePool := (.node gPool3p28_pool28_part_0258
    gPool3p28_pool28_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0261 : BasePool := (.node gPool3p28_pool28_part_0257
    gPool3p28_pool28_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0262 : BasePool := (.leaf ⟨((-765, -720, -7320), (4080,
    -6165, 180), (-6120,
    -4020, 1035)), 0, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0263 : BasePool := (.leaf ⟨((-145, 4250, -6050), (7250,
    -1105, -950), (-1450,
    -5950, -4145)), 2, 0, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0264 : BasePool := (.node gPool3p28_pool28_part_0262
    gPool3p28_pool28_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0265 : BasePool := (.leaf ⟨((-785, -2870, 6770), (-5630,
    -4145, -2410),
    (4730, -5410, -1745)), 2, 0, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0266 : BasePool := (.leaf ⟨((6895, -350, -2650), (2650,
    1855, 6650), (350,
    -7150, 1855)), 2, 0, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0267 : BasePool := (.node gPool3p28_pool28_part_0265
    gPool3p28_pool28_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0268 : BasePool := (.node gPool3p28_pool28_part_0264
    gPool3p28_pool28_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0269 : BasePool := (.node gPool3p28_pool28_part_0261
    gPool3p28_pool28_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0270 : BasePool := (.leaf ⟨((-65, 3470, -6530), (2470,
    -6145, -3290), (-6970, -2210, -1105)), 3, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0271 : BasePool := (.leaf ⟨((3535, -6370, 1270), (-6170,
    -3745, -1610), (2030, -290, -7105)), 3, 0, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0272 : BasePool := (.node gPool3p28_pool28_part_0270
    gPool3p28_pool28_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0273 : BasePool := (.leaf ⟨((145, 3950, 6250), (1450,
    -6145, 3850), (7250, 1150, -895)), 3, 0, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0274 : BasePool := (.leaf ⟨((-3905, -4510, 4370), (-1610,
    -4255,
    -5830), (6070, -4030, 1265)), 4, 0, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0275 : BasePool := (.node gPool3p28_pool28_part_0273
    gPool3p28_pool28_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0276 : BasePool := (.node gPool3p28_pool28_part_0272
    gPool3p28_pool28_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0277 : BasePool := (.leaf ⟨((-5105, 5150, -1450),
    (5350, 4895, -1450), (-50, -2050, -7105)), 4, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0278 : BasePool := (.leaf ⟨((-3915, 1380, -6120), (5916,
    3213, -3060), (2088, -6516, -2805)), 0, 1, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0279 : BasePool := (.node gPool3p28_pool28_part_0277
    gPool3p28_pool28_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0280 : BasePool := (.leaf ⟨((4725, -5100, 2520), (84,
    -3213, -6660), (5688, 4284, -1995)), 0, 1, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0281 : BasePool := (.leaf ⟨((-3123, -5364, 4020), (3060,
    2805,
    6120), (-5964, 4248, 1035)), 0, 1, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0282 : BasePool := (.node gPool3p28_pool28_part_0280
    gPool3p28_pool28_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0283 : BasePool := (.node gPool3p28_pool28_part_0279
    gPool3p28_pool28_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0284 : BasePool := (.node gPool3p28_pool28_part_0276
    gPool3p28_pool28_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0285 : BasePool := (.node gPool3p28_pool28_part_0269
    gPool3p28_pool28_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0286 : BasePool := (.leaf ⟨((-3075,
    1800, -6480), (-4104, -6147, 240), (-5328, 3696, 3555)), 0, 1, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0287 : BasePool := (.leaf ⟨((7293, -576,
    1080), (0, -6525, -3480), (1224, 3432, -6435)), 0, 1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0288 : BasePool := (.node gPool3p28_pool28_part_0286
    gPool3p28_pool28_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0289 : BasePool := (.leaf ⟨((3213, 2484,
    6180), (3060, -6645, 1080), (5916, 2088, -3915)), 0, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0290 : BasePool := (.leaf ⟨((1899, 2400, 6732),
    (-4080, -5355, 3060), (5868, -4500, -51)), 0, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0291 : BasePool := (.node gPool3p28_pool28_part_0289
    gPool3p28_pool28_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0292 : BasePool := (.node gPool3p28_pool28_part_0288
    gPool3p28_pool28_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0293 : BasePool := (.leaf ⟨((2589,
    -6480, -2448), (5040, 3555, -4080), (4752, -240, 5661)), 0, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0294 : BasePool := (.leaf ⟨((-1131, 0,
    -7308), (5040, 5355, -780), (5292, -5100, -819)), 0, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0295 : BasePool := (.node gPool3p28_pool28_part_0293
    gPool3p28_pool28_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0296 : BasePool := (.leaf ⟨((-5931, 4080,
    1692), (-2400, -5355, 4500), (3708, 3060, 5619)), 0, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0297 : BasePool := (.leaf ⟨((5619, -3060, -3708),
    (-4500, -5355, -2400), (-1692, 4080, -5931)), 0, 2, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0298 : BasePool := (.node gPool3p28_pool28_part_0296
    gPool3p28_pool28_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0299 : BasePool := (.node gPool3p28_pool28_part_0295
    gPool3p28_pool28_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0300 : BasePool := (.node gPool3p28_pool28_part_0292
    gPool3p28_pool28_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0301 : BasePool := (.leaf ⟨((5397, -1260, 4896), (-396,
    -7245, -1428), (5040, 780, -5355)), 0, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0302 : BasePool := (.leaf ⟨((4941,
    3540, -4212), (-4620, -405, -5760), (-2988, 6480, 1941)), 0, 2, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0303 : BasePool := (.node gPool3p28_pool28_part_0301
    gPool3p28_pool28_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0304 : BasePool := (.leaf ⟨((-3915, -3480, -5220), (2568,
    4725, -5076), (5724, -4500, -1293)), 0, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0305 : BasePool := (.leaf ⟨((3213, -6180, 2484), (-5916,
    -3915, -2088), (3060, -1080, -6645)), 0, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0306 : BasePool := (.node gPool3p28_pool28_part_0304
    gPool3p28_pool28_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0307 : BasePool := (.node gPool3p28_pool28_part_0303
    gPool3p28_pool28_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0308 : BasePool := (.leaf ⟨((1899, -2400, -6732), (4080,
    -5355, 3060), (-5868, -4500, -51)), 0, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0309 : BasePool := (.leaf ⟨((-483, 720, 7344), (-7344,
    -765,
    -408), (720, -7320, 765)), 0, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0310 : BasePool := (.node gPool3p28_pool28_part_0308
    gPool3p28_pool28_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0311 : BasePool := (.leaf ⟨((387, -2400, 6984), (2784,
    6525,
    2088), (-6840, 2520, 1245)), 0, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0312 : BasePool := (.leaf ⟨((-2595, 1080, -6840), (2952,
    -6435, -2136), (-6264, -3480, 1827)), 0, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0313 : BasePool := (.node gPool3p28_pool28_part_0311
    gPool3p28_pool28_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0314 : BasePool := (.node gPool3p28_pool28_part_0310
    gPool3p28_pool28_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0315 : BasePool := (.node gPool3p28_pool28_part_0307
    gPool3p28_pool28_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0316 : BasePool := (.node gPool3p28_pool28_part_0300
    gPool3p28_pool28_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0317 : BasePool := (.node gPool3p28_pool28_part_0285
    gPool3p28_pool28_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0318 : BasePool := (.leaf ⟨((-765, 4080, 6120), (6288,
    3555,
    -1584), (-3816, 5040,
    -3837)), 0, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0319 : BasePool := (.leaf ⟨((-867, 6480, 3456), (7344,
    765,
    408), (0, 3480, -6525)), 0,
    3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0320 : BasePool := (.node gPool3p28_pool28_part_0318
    gPool3p28_pool28_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0321 : BasePool := (.leaf ⟨((3723, 1836, -6120), (4500,
    4275, 4020), (4536, -5748, 1035)), 0,
    4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0322 : BasePool := (.leaf ⟨((-2325, 2700, -6480), (-3564,
    5427, 3540), (6048, 4236, -405)), 0, 4, 5,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0323 : BasePool := (.node gPool3p28_pool28_part_0321
    gPool3p28_pool28_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0324 : BasePool := (.node gPool3p28_pool28_part_0320
    gPool3p28_pool28_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0325 : BasePool := (.leaf ⟨((-3243, -1476, 6480), (-540,
    7245, 1380), (-6624, 132, -3285)),
    0, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0326 : BasePool := (.leaf ⟨((6909, -1512, 2160), (1512,
    -2691, -6720), (2160, 6720, -2205)), 0, 4,
    8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0327 : BasePool := (.node gPool3p28_pool28_part_0325
    gPool3p28_pool28_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0328 : BasePool := (.leaf ⟨((765, 4080, -6120), (5424,
    3843,
    3240), (4968, -4824, -2595)), 0, 4,
    11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0329 : BasePool := (.leaf ⟨((5619, -1692, -4500), (-3708,
    -5931, -2400), (-3060, 4080, -5355)), 0, 4, 13,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0330 : BasePool := (.node gPool3p28_pool28_part_0328
    gPool3p28_pool28_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0331 : BasePool := (.node gPool3p28_pool28_part_0327
    gPool3p28_pool28_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0332 : BasePool := (.node gPool3p28_pool28_part_0324
    gPool3p28_pool28_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0333 : BasePool := (.leaf ⟨((-1941, 2988, -6480), (4212,
    -4941, -3540), (-5760,
    -4620, -405)), 0, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0334 : BasePool := (.leaf ⟨((5133, -1044, -5220), (3060,
    -5355, 4080), (-4356,
    -4992, -3285)), 0, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0335 : BasePool := (.node gPool3p28_pool28_part_0333
    gPool3p28_pool28_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0336 : BasePool := (.leaf ⟨((-765, 720, -7320), (7344,
    483,
    -720), (408,
    -7344, -765)), 0, 4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0337 : BasePool := (.leaf ⟨((-765, -7344, -408), (720,
    -483,
    7344), (-7320, 720,
    765)), 0, 6, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0338 : BasePool := (.node gPool3p28_pool28_part_0336
    gPool3p28_pool28_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0339 : BasePool := (.node gPool3p28_pool28_part_0335
    gPool3p28_pool28_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0340 : BasePool := (.leaf ⟨((1035, -456, 7308), (-7320,
    117,
    1044), (-180,
    -7380, -435)), 0, 6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0341 : BasePool := (.leaf ⟨((1729, 4522, -5590), (-7190,
    1105, -1330), (22, 5746,
    4655)), 2, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0342 : BasePool := (.node gPool3p28_pool28_part_0340
    gPool3p28_pool28_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0343 : BasePool := (.leaf ⟨((-5887, -4066, 1870), (-4466,
    5137, -2890), (290,
    -3430, -6545)), 2, 1, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0344 : BasePool := (.leaf ⟨((1057, 1450, -7174), (-1670,
    7105, 1190), (7126, 1450,
    1343)), 2, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0345 : BasePool := (.node gPool3p28_pool28_part_0343
    gPool3p28_pool28_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0346 : BasePool := (.node gPool3p28_pool28_part_0342
    gPool3p28_pool28_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0347 : BasePool := (.node gPool3p28_pool28_part_0339
    gPool3p28_pool28_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0348 : BasePool := (.node gPool3p28_pool28_part_0332
    gPool3p28_pool28_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0349 : BasePool := (.leaf ⟨((6913, 2590, 434), (-2030,
    4495,
    5510), (1666, -5270, 4913)), 2, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0350 : BasePool := (.leaf ⟨((-337, -3250, 6634), (-7310,
    1105, 170),
    (-1066, -6550, -3263)), 2, 2, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0351 : BasePool := (.node gPool3p28_pool28_part_0349
    gPool3p28_pool28_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0352 : BasePool := (.leaf ⟨((-4369, 5930, 658), (-442,
    -1135,
    7294), (5950, 4270, 1025)), 2, 2, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0353 : BasePool := (.leaf ⟨((3745, 4990, -3970), (-2062,
    -3409,
    -6230), (-6034, 4262, -335)), 2, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0354 : BasePool := (.node gPool3p28_pool28_part_0352
    gPool3p28_pool28_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0355 : BasePool := (.node gPool3p28_pool28_part_0351
    gPool3p28_pool28_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0356 : BasePool := (.leaf ⟨((607, -26, 7370), (7226,
    1457, -590), (-1450, 7250, 145)), 2, 4, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0357 : BasePool := (.leaf ⟨((545, -6970, 2410), (6890,
    1343,
    2326), (-2630, 2074, 6593)), 2, 6, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0358 : BasePool := (.node gPool3p28_pool28_part_0356
    gPool3p28_pool28_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0359 : BasePool := (.leaf ⟨((3775, 106, -6358), (-4730,
    -4895,
    -2890), (-4250, 5542, -2431)), 2, 6, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0360 : BasePool := (.leaf ⟨((1615, -782, -7174), (-1630,
    -7201,
    418), (-7030, 1490, -1745)), 2, 6, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0361 : BasePool := (.node gPool3p28_pool28_part_0359
    gPool3p28_pool28_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0362 : BasePool := (.node gPool3p28_pool28_part_0358
    gPool3p28_pool28_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0363 : BasePool := (.node gPool3p28_pool28_part_0355
    gPool3p28_pool28_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0364 : BasePool := (.leaf ⟨((-4625, 1282,
    -5626), (50, -7201, -1682), (-5770, -1090, 4495)), 2, 6, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0365 : BasePool := (.leaf ⟨((-5105, -50, -5350),
    (3250, -5903, -3046), (-4250, -4454, 4097)), 2, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0366 : BasePool := (.node gPool3p28_pool28_part_0364
    gPool3p28_pool28_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0367 : BasePool := (.leaf ⟨((4145, 4730,
    -3890), (-950, 5137, 5234), (6050, -2434, 3487)), 2, 6, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0368 : BasePool := (.leaf ⟨((5105, -5122, 1546),
    (4990, 5329, 1178), (-1930, 230, 7135)), 2, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0369 : BasePool := (.node gPool3p28_pool28_part_0367
    gPool3p28_pool28_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0370 : BasePool := (.node gPool3p28_pool28_part_0366
    gPool3p28_pool28_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0371 : BasePool := (.leaf ⟨((145, -6554,
    3422), (-230, -3425, -6550), (7390, 22, -271)), 2, 6, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0372 : BasePool := (.leaf ⟨((2465, 4118, 5626),
    (170, -6001, 4318), (6970, -1310, -2095)), 2, 6, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0373 : BasePool := (.node gPool3p28_pool28_part_0371
    gPool3p28_pool28_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0374 : BasePool := (.leaf ⟨((-6767, -1450,
    -2606), (-2630, -145, 6910), (-1406, 7250, -383)), 3, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0375 : BasePool := (.leaf ⟨((-1343, -1450, 7126),
    (1190, 7105, 1670), (-7174, 1450, -1057)), 3, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0376 : BasePool := (.node gPool3p28_pool28_part_0374
    gPool3p28_pool28_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0377 : BasePool := (.node gPool3p28_pool28_part_0373
    gPool3p28_pool28_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0378 : BasePool := (.node gPool3p28_pool28_part_0370
    gPool3p28_pool28_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0379 : BasePool := (.node gPool3p28_pool28_part_0363
    gPool3p28_pool28_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0380 : BasePool := (.node gPool3p28_pool28_part_0348
    gPool3p28_pool28_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0381 : BasePool := (.node gPool3p28_pool28_part_0317
    gPool3p28_pool28_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0382 : BasePool := (.leaf ⟨((-6239, 2210, 3298), (-3298,
    -6305, -2014), (2210, -3170, 6305)), 3, 2,
    17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0383 : BasePool := (.leaf ⟨((4655, 1630, 5510), (-4994,
    4655, 2842), (-2842, -5510, 4031)), 3, 3, 6,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0384 : BasePool := (.node gPool3p28_pool28_part_0382
    gPool3p28_pool28_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0385 : BasePool := (.leaf ⟨((1105, -5230, 5110), (-5746,
    2575, 3878), (-4522, -4550, -3679)), 3, 3,
    17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0386 : BasePool := (.leaf ⟨((-1615, -2330, 6830), (6698,
    -3089, 530), (2686, 6302, 2785)), 3, 4, 18,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0387 : BasePool := (.node gPool3p28_pool28_part_0385
    gPool3p28_pool28_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0388 : BasePool := (.node gPool3p28_pool28_part_0384
    gPool3p28_pool28_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0389 : BasePool := (.leaf ⟨((-4145, -5950, 1450), (-4270,
    4063, 4466), (-4390, 1666, -5713)),
    3, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0390 : BasePool := (.leaf ⟨((-5665, 2374, 4118), (-470,
    -6655, 3190), (4730, 2182, 5249)), 3, 6, 10,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0391 : BasePool := (.node gPool3p28_pool28_part_0389
    gPool3p28_pool28_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0392 : BasePool := (.leaf ⟨((-7135, -698, 1814), (1930,
    -3361, 6298), (230, 6550, 3425)), 3, 6, 10,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0393 : BasePool := (.leaf ⟨((-1105, -2210, -6970),
    (-3250,
    6463, -1534), (6550, 2834, -1937)), 3, 6, 14,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0394 : BasePool := (.node gPool3p28_pool28_part_0392
    gPool3p28_pool28_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0395 : BasePool := (.node gPool3p28_pool28_part_0391
    gPool3p28_pool28_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0396 : BasePool := (.node gPool3p28_pool28_part_0388
    gPool3p28_pool28_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0397 : BasePool := (.leaf ⟨((4415, 3382, 4874), (-170,
    -6001, 4318), (5930, -2690,
    -3505)), 3, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0398 : BasePool := (.leaf ⟨((-6335, 1670, -3430), (3802,
    3311, -5410), (314, -6398,
    -3695)), 4, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0399 : BasePool := (.node gPool3p28_pool28_part_0397
    gPool3p28_pool28_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0400 : BasePool := (.leaf ⟨((6895, 1310, 2330), (-2642,
    4319, 5390), (-406, -5858,
    4495)), 4, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0401 : BasePool := (.leaf ⟨((-2177, -2290, 6686), (3230,
    -6545, -1190), (6286, 2570,
    2927)), 4, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0402 : BasePool := (.node gPool3p28_pool28_part_0400
    gPool3p28_pool28_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0403 : BasePool := (.node gPool3p28_pool28_part_0399
    gPool3p28_pool28_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0404 : BasePool := (.leaf ⟨((3425, 5230, -3950), (-3746,
    -2095, -6022),
    (-5378, 4790, 1679)), 4, 3, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0405 : BasePool := (.leaf ⟨((-1153, -5630, 4654), (4510,
    -4255, -4030),
    (5746, 2210, 4097)), 4, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0406 : BasePool := (.node gPool3p28_pool28_part_0404
    gPool3p28_pool28_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0407 : BasePool := (.leaf ⟨((-6655, -2270, 2290), (-1454,
    -2575,
    -6778), (2878, -6550, 1871)), 4, 3, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0408 : BasePool := (.leaf ⟨((-2737, -3434, 5950), (4234,
    -5887,
    -1450), (5410, 2870, 4145)), 4, 4, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0409 : BasePool := (.node gPool3p28_pool28_part_0407
    gPool3p28_pool28_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0410 : BasePool := (.node gPool3p28_pool28_part_0406
    gPool3p28_pool28_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0411 : BasePool := (.node gPool3p28_pool28_part_0403
    gPool3p28_pool28_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0412 : BasePool := (.node gPool3p28_pool28_part_0396
    gPool3p28_pool28_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0413 : BasePool := (.leaf ⟨((-1903,
    4954, -5150), (5654, 4303, 2050), (4370, -3410, -4895)), 4, 4, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0414 : BasePool := (.leaf ⟨((3247, 6554,
    -1090), (4454, -1247, 5770), (4930, -3190, -4495)), 4, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0415 : BasePool := (.node gPool3p28_pool28_part_0413
    gPool3p28_pool28_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0416 : BasePool := (.leaf ⟨((-1855,
    -6962, 1666), (6910, -2191, -1462), (1870, 1190, 7055)), 4, 6, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0417 : BasePool := (.leaf ⟨((895, -670,
    7310), (7250, -1073, -986), (1150, 7286, 527)), 4, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0418 : BasePool := (.node gPool3p28_pool28_part_0416
    gPool3p28_pool28_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0419 : BasePool := (.node gPool3p28_pool28_part_0415
    gPool3p28_pool28_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0420 : BasePool := (.leaf ⟨((-5375,
    1358, -4894), (2750, 6769, -1142), (4270, -2650, -5425)), 4, 6, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0421 : BasePool := (.leaf ⟨((-1105, 6970,
    -2210), (-6550, -1937, -2834), (-3250, 1534, 6463)), 4, 6, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0422 : BasePool := (.node gPool3p28_pool28_part_0420
    gPool3p28_pool28_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0423 : BasePool := (.leaf ⟨((-1265,
    2438, 6866), (-5830, 3841, -2438), (-4370, -5830, 1265)), 4, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0424 : BasePool := (.leaf ⟨((-7055,
    -1090, -1930), (-2210, 3953, 5846), (170, 6154, -4097)), 4, 6, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0425 : BasePool := (.node gPool3p28_pool28_part_0423
    gPool3p28_pool28_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0426 : BasePool := (.node gPool3p28_pool28_part_0422
    gPool3p28_pool28_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0427 : BasePool := (.node gPool3p28_pool28_part_0419
    gPool3p28_pool28_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0428 : BasePool := (.leaf ⟨((2465, -2030, -6670), (4930,
    -4495, 3190), (-4930, -5510, -145)), 3, 0, 17,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0429 : BasePool := (.leaf ⟨((1395, 1860, -7020), (180,
    -7155, -1860), (-7260, 180, -1395)), 0, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0430 : BasePool := (.node gPool3p28_pool28_part_0428
    gPool3p28_pool28_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0431 : BasePool := (.leaf ⟨((-765, 4080, 6120), (-7344,
    -765, -408), (408, -6120, 4131)), 0, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0432 : BasePool := (.leaf ⟨((-2465, 6902, -986), (170,
    1105,
    7310), (6970, 2414, -527)), 3, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0433 : BasePool := (.node gPool3p28_pool28_part_0431
    gPool3p28_pool28_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0434 : BasePool := (.node gPool3p28_pool28_part_0430
    gPool3p28_pool28_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0435 : BasePool := (.leaf ⟨((4725, -2520, 5100), (3480,
    6525, 0), (-4500, 2400, 5355)), 0, 0, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0436 : BasePool := (.leaf ⟨((-3285, -6480, -1380), (4080,
    -765, -6120), (5220, -3480, 3915)), 0, 0, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0437 : BasePool := (.node gPool3p28_pool28_part_0435
    gPool3p28_pool28_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0438 : BasePool := (.leaf ⟨((-1485, 6180, -3780), (-5580,
    1485, 4620), (4620, 3780, 4365)), 0, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0439 : BasePool := (.leaf ⟨((5185, 4318, 3026), (4930,
    -2465, -4930), (-1870, 5474, -4607)), 2, 6, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0440 : BasePool := (.node gPool3p28_pool28_part_0438
    gPool3p28_pool28_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0441 : BasePool := (.node gPool3p28_pool28_part_0437
    gPool3p28_pool28_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0442 : BasePool := (.node gPool3p28_pool28_part_0434
    gPool3p28_pool28_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0443 : BasePool := (.node gPool3p28_pool28_part_0427
    gPool3p28_pool28_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0444 : BasePool := (.node gPool3p28_pool28_part_0412
    gPool3p28_pool28_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0445 : BasePool := (.leaf ⟨((2305, 4010, 5770), (-6110,
    -1855, 3730), (3470,
    -5930, 2735)), 3, 0, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0446 : BasePool := (.leaf ⟨((-625, -5270, -5150), (-5650,
    -2975, 3730), (-4730,
    4250, -3775)), 4, 0, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0447 : BasePool := (.node gPool3p28_pool28_part_0445
    gPool3p28_pool28_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0448 : BasePool := (.leaf ⟨((1105, 170, 7310), (6902,
    -2465,
    -986), (2414,
    6970, -527)), 4, 3, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0449 : BasePool := (.leaf ⟨((5215, 5230, -370), (-2570,
    2095, -6610), (-4570, 4790,
    3295)), 2, 0, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0450 : BasePool := (.node gPool3p28_pool28_part_0448
    gPool3p28_pool28_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0451 : BasePool := (.node gPool3p28_pool28_part_0447
    gPool3p28_pool28_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0452 : BasePool := (.leaf ⟨((2255, 4970, 4990), (-5570,
    4465, -1930),
    (-4310, -3170, 5105)), 2, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0453 : BasePool := (.leaf ⟨((4941, -3540, 4212), (4620,
    -405, -5760), (2988,
    6480, 1941)), 0, 3, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0454 : BasePool := (.node gPool3p28_pool28_part_0452
    gPool3p28_pool28_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0455 : BasePool := (.leaf ⟨((-1395, -2724, 6732), (7260,
    -693, 1224), (180,
    6840, 2805)), 0, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0456 : BasePool := (.leaf ⟨((765, -1104, 7272), (-4080,
    -6147, -504), (6120, -3960,
    -1245)), 0, 6, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0457 : BasePool := (.node gPool3p28_pool28_part_0455
    gPool3p28_pool28_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0458 : BasePool := (.node gPool3p28_pool28_part_0454
    gPool3p28_pool28_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0459 : BasePool := (.node gPool3p28_pool28_part_0451
    gPool3p28_pool28_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0460 : BasePool := (.leaf ⟨((6145, -3470, 2210), (1150,
    5263,
    5066), (-3950, -3866, 4913)), 2, 6, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0461 : BasePool := (.leaf ⟨((6433, 3230, -1694), (3410,
    -6545, 470),
    (-1294, -1190, -7183)), 3, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0462 : BasePool := (.node gPool3p28_pool28_part_0460
    gPool3p28_pool28_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0463 : BasePool := (.leaf ⟨((-4495, -5270, -2590), (-406,
    -2975,
    6758), (-5858, 4250, 1519)), 3, 3, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0464 : BasePool := (.leaf ⟨((1855, -6910, -1870), (-6962,
    -2191,
    1190), (-1666, 1462, -7055)), 4, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0465 : BasePool := (.node gPool3p28_pool28_part_0463
    gPool3p28_pool28_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0466 : BasePool := (.node gPool3p28_pool28_part_0462
    gPool3p28_pool28_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0467 : BasePool := (.leaf ⟨((5599, 4730, -982),
    (-2182, 1135, -6974), (-4310, 5570, 2255)), 4, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0468 : BasePool := (.leaf ⟨((6815, 70, -2870), (406,
    7295, 1142), (2842, -1210, 6719)), 4, 3, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0469 : BasePool := (.node gPool3p28_pool28_part_0467
    gPool3p28_pool28_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0470 : BasePool := (.leaf ⟨((-3695, 1778, -6154),
    (1490, -6671, -2822), (-6230, -2650, 2975)), 4, 6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0471 : BasePool := (.leaf ⟨((1105, 170, -7310), (2210,
    -7055, 170), (-6970, -2210, -1105)), 3, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0472 : BasePool := (.node gPool3p28_pool28_part_0470
    gPool3p28_pool28_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0473 : BasePool := (.node gPool3p28_pool28_part_0469
    gPool3p28_pool28_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0474 : BasePool := (.node gPool3p28_pool28_part_0466
    gPool3p28_pool28_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0475 : BasePool := (.node gPool3p28_pool28_part_0459
    gPool3p28_pool28_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0476 : BasePool := (.leaf ⟨((51, 3060, -6732), (-6732,
    2805,
    1224), (3060, 6120, 2805)), 0, 2, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0477 : BasePool := (.leaf ⟨((2465,
    2030, 6670), (-986, 7105, -1798), (-6902, -290, 2639)), 2, 2, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0478 : BasePool := (.node gPool3p28_pool28_part_0476
    gPool3p28_pool28_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0479 : BasePool := (.leaf ⟨((-5249,
    1682, 4930), (3190, -4495, 4930), (4118, 5626, 2465)), 3, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0480 : BasePool := (.leaf ⟨((1055, -370,
    -7310), (1370, 7265, -170), (7190, -1330, 1105)), 2, 0, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0481 : BasePool := (.node gPool3p28_pool28_part_0479
    gPool3p28_pool28_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0482 : BasePool := (.node gPool3p28_pool28_part_0478
    gPool3p28_pool28_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0483 : BasePool := (.leaf ⟨((-4437, 4284, -4080), (-5916,
    -3213, 3060), (0, 5100, 5355)), 0, 1, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0484 : BasePool := (.leaf ⟨((3247,
    4454, -4930), (-5270, -1615, -4930), (-4046, 5678, 2465)), 4, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0485 : BasePool := (.node gPool3p28_pool28_part_0483
    gPool3p28_pool28_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0486 : BasePool := (.leaf ⟨((-765, 7344, 408), (-720,
    -483,
    7344), (7320, 720, 765)), 0, 6, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0487 : BasePool := (.leaf ⟨((3285,
    -6624, 132), (-6480, -3243, -1476), (1380, 540, -7245)), 0, 6, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0488 : BasePool := (.node gPool3p28_pool28_part_0486
    gPool3p28_pool28_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0489 : BasePool := (.node gPool3p28_pool28_part_0485
    gPool3p28_pool28_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0490 : BasePool := (.node gPool3p28_pool28_part_0482
    gPool3p28_pool28_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0491 : BasePool := (.leaf ⟨((-1615, -4930, -5270),
    (-6970,
    2465, -170), (1870, 4930, -5185)), 2, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0492 : BasePool := (.leaf ⟨((-7055, 1190, -1870), (2074,
    1343, -6970), (-782, -7174, -1615)), 4, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0493 : BasePool := (.node gPool3p28_pool28_part_0491
    gPool3p28_pool28_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0494 : BasePool := (.leaf ⟨((-3695, -5410, 3430), (-4090,
    -1055, -6070), (4930, -4930, -2465)), 3, 0, 5,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0495 : BasePool := (.leaf ⟨((1035, -6120, 4020), (-4536,
    -3723, -4500), (5748, -1836, -4275)), 0, 1, 2,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0496 : BasePool := (.node gPool3p28_pool28_part_0494
    gPool3p28_pool28_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0497 : BasePool := (.node gPool3p28_pool28_part_0493
    gPool3p28_pool28_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0498 : BasePool := (.leaf ⟨((-1245, -3960, -6120), (-504,
    -6147, 4080), (-7272, 1104, 765)),
    0, 1, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0499 : BasePool := (.leaf ⟨((-2805, 3060, 6120), (-5364,
    3123, -4020), (-4248, -5964, 1035)), 0, 1,
    10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0500 : BasePool := (.node gPool3p28_pool28_part_0498
    gPool3p28_pool28_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0501 : BasePool := (.leaf ⟨((693, 2724, 6840), (-7260,
    1395,
    180), (-1224, -6732, 2805)), 0, 1,
    14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0502 : BasePool := (.leaf ⟨((3243, -540, -6624), (-1476,
    -7245, -132), (-6480, 1380, -3285)), 0, 3, 14,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0503 : BasePool := (.node gPool3p28_pool28_part_0501
    gPool3p28_pool28_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0504 : BasePool := (.node gPool3p28_pool28_part_0500
    gPool3p28_pool28_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0505 : BasePool := (.node gPool3p28_pool28_part_0497
    gPool3p28_pool28_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0506 : BasePool := (.node gPool3p28_pool28_part_0490
    gPool3p28_pool28_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0507 : BasePool := (.node gPool3p28_pool28_part_0475
    gPool3p28_pool28_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0508 : BasePool := (.node gPool3p28_pool28_part_0444
    gPool3p28_pool28_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0509 : BasePool := (.node gPool3p28_pool28_part_0381
    gPool3p28_pool28_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p28_pool28_part_0510 : BasePool := (.node gPool3p28_pool28_part_0254
    gPool3p28_pool28_part_0509)

/-- Generated certificate root. -/
noncomputable def pool28 : BasePool := gPool3p28_pool28_part_0510

theorem pool28_ok : poolValid 17 29 dirs17 dirs29 pool28 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
