/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p78 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool78` for the quad geo pool3p78 case. -/
noncomputable abbrev gPool3p78_pool78_part_0000 : BasePool := (.leaf ⟨((-4607, 1870, -5474), (4990,
    -2255, -4970), (-2926, -6790, 143)), 1, 3, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0001 : BasePool := (.leaf ⟨((3983, -6070, 1406), (-6230,
    -3905, 790), (94, -1610, -7217)), 1, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0002 : BasePool := (.node gPool3p78_pool78_part_0000
    gPool3p78_pool78_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0003 : BasePool := (.leaf ⟨((6641, -3190, -638), (1738,
    4705, -5434), (2750, 4730, 4975)), 2, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0004 : BasePool := (.leaf ⟨((-769, 6242, -3890), (-4930,
    2465,
    4930), (5458, 3106, 3905)), 2, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0005 : BasePool := (.node gPool3p78_pool78_part_0003
    gPool3p78_pool78_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0006 : BasePool := (.node gPool3p78_pool78_part_0002
    gPool3p78_pool78_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0007 : BasePool := (.leaf ⟨((7055, -170, 2210), (-2074,
    2095, 6782), (-782, -7090, 1951)), 3, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0008 : BasePool := (.leaf ⟨((5089, -5230, -1198), (-5198,
    -5215,
    686), (-1330, 370, -7265)), 4, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0009 : BasePool := (.node gPool3p78_pool78_part_0007
    gPool3p78_pool78_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0010 : BasePool := (.leaf ⟨((4415, 5626, 1882), (-170,
    2465,
    -6970), (-5930, 4118, 1601)), 4, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0011 : BasePool := (.leaf ⟨((-5185, 5270, 170), (-3782,
    -3551,
    -5270), (-3674, -3782, 5185)), 1, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0012 : BasePool := (.node gPool3p78_pool78_part_0010
    gPool3p78_pool78_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0013 : BasePool := (.node gPool3p78_pool78_part_0009
    gPool3p78_pool78_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0014 : BasePool := (.node gPool3p78_pool78_part_0006
    gPool3p78_pool78_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0015 : BasePool := (.leaf ⟨((6145, 1150,
    -3950), (3470, -5263, 3866), (-2210, -5066, -4913)), 1, 5, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0016 : BasePool := (.leaf ⟨((2785, 5782,
    -3674), (-5930, 49, -4418), (-3430, 4610, 4655)), 1, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0017 : BasePool := (.node gPool3p78_pool78_part_0015
    gPool3p78_pool78_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0018 : BasePool := (.leaf ⟨((-2207, 2774,
    6490), (6326, 3793, 530), (-3130, 5710, -3505)), 3, 1, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0019 : BasePool := (.leaf ⟨((2015, -1286, -6998),
    (-6970, 1105, -2210), (1430, 7198, -911)), 4, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0020 : BasePool := (.node gPool3p78_pool78_part_0018
    gPool3p78_pool78_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0021 : BasePool := (.node gPool3p78_pool78_part_0017
    gPool3p78_pool78_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0022 : BasePool := (.leaf ⟨((1615, 1258,
    -7106), (-5270, -4769, -2042), (-4930, 5510, -145)), 1, 5, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0023 : BasePool := (.leaf ⟨((145, -1450,
    7250), (-7370, -607, 26), (590, -7226, -1457)), 4, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0024 : BasePool := (.node gPool3p78_pool78_part_0022
    gPool3p78_pool78_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0025 : BasePool := (.leaf ⟨((-6257, -3730,
    -1274), (-350, -1855, 7150), (-3926, 6110, 1393)), 3, 3, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0026 : BasePool := (.leaf ⟨((145, -4894, 5542),
    (-6670, 2305, 2210), (-3190, -5042, -4369)), 3, 6, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0027 : BasePool := (.node gPool3p78_pool78_part_0025
    gPool3p78_pool78_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0028 : BasePool := (.node gPool3p78_pool78_part_0024
    gPool3p78_pool78_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0029 : BasePool := (.node gPool3p78_pool78_part_0021
    gPool3p78_pool78_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0030 : BasePool := (.node gPool3p78_pool78_part_0014
    gPool3p78_pool78_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0031 : BasePool := (.leaf ⟨((-145, 7366, -638), (-7030,
    -335, -2270), (-2290, 562, 7009)), 4, 6, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0032 : BasePool := (.leaf ⟨((-1327, -4186, -5950),
    (-3514,
    -4927, 4250), (-6370, 3590, -1105)), 1, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0033 : BasePool := (.node gPool3p78_pool78_part_0031
    gPool3p78_pool78_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0034 : BasePool := (.leaf ⟨((3887, -5434, 3170), (5066,
    4913, 2210), (-3730, 1010, 6305)), 1, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0035 : BasePool := (.leaf ⟨((7135, 1930, -230), (-1546,
    5105, -5122), (-1178, 4990, 5329)), 1, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0036 : BasePool := (.node gPool3p78_pool78_part_0034
    gPool3p78_pool78_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0037 : BasePool := (.node gPool3p78_pool78_part_0033
    gPool3p78_pool78_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0038 : BasePool := (.leaf ⟨((5729, 1190, -4522), (1078,
    -7295, -554), (-4550, -230, -5825)), 1, 3, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0039 : BasePool := (.leaf ⟨((7295, 554, -1078), (230,
    5825,
    4550), (1190, -4522, 5729)), 1, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0040 : BasePool := (.node gPool3p78_pool78_part_0038
    gPool3p78_pool78_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0041 : BasePool := (.leaf ⟨((4145, 782, 6074), (-3890,
    6001,
    1882), (-4730, -4250, 3775)), 1, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0042 : BasePool := (.leaf ⟨((-527, -7286, -1150), (986,
    1073, -7250), (7310, -670, 895)), 2, 1, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0043 : BasePool := (.node gPool3p78_pool78_part_0041
    gPool3p78_pool78_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0044 : BasePool := (.node gPool3p78_pool78_part_0040
    gPool3p78_pool78_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0045 : BasePool := (.node gPool3p78_pool78_part_0037
    gPool3p78_pool78_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0046 : BasePool := (.leaf ⟨((5311, 670, 5102), (3298,
    5185,
    -4114), (-3950, 5230, 3425)), 2,
    3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0047 : BasePool := (.leaf ⟨((2975, 4022, 5446), (-4250,
    -3521, 4922), (5270, -5110, 895)), 2, 5, 18,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0048 : BasePool := (.node gPool3p78_pool78_part_0046
    gPool3p78_pool78_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0049 : BasePool := (.leaf ⟨((-6815, 2254, 1778), (-2030,
    -545, -7090), (-2030, -7022, 1121)), 2, 6,
    8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0050 : BasePool := (.leaf ⟨((5713, 4130, -2234), (2030,
    -5345, -4690), (-4234, 3010, -5263)), 3, 3, 13,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0051 : BasePool := (.node gPool3p78_pool78_part_0049
    gPool3p78_pool78_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0052 : BasePool := (.node gPool3p78_pool78_part_0048
    gPool3p78_pool78_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0053 : BasePool := (.leaf ⟨((-6385, 3178, -1954), (-3130,
    -6671, -622), (-2030, 290, 7105)),
    3, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0054 : BasePool := (.leaf ⟨((-4415, -4642, -3694),
    (-1870,
    -3281, 6358), (-5630, 4730, 785)), 4, 6,
    10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0055 : BasePool := (.node gPool3p78_pool78_part_0053
    gPool3p78_pool78_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0056 : BasePool := (.leaf ⟨((5185, -1462, 5066), (-2630,
    5441, 4262), (-4570, -4790, 3295)), 4,
    6, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0057 : BasePool := (.leaf ⟨((-6545, 1190, 3230), (470,
    7183,
    -1694), (-3410, -1294, -6433)), 4, 6,
    16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0058 : BasePool := (.node gPool3p78_pool78_part_0056
    gPool3p78_pool78_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0059 : BasePool := (.node gPool3p78_pool78_part_0055
    gPool3p78_pool78_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0060 : BasePool := (.node gPool3p78_pool78_part_0052
    gPool3p78_pool78_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0061 : BasePool := (.node gPool3p78_pool78_part_0045
    gPool3p78_pool78_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0062 : BasePool := (.node gPool3p78_pool78_part_0030
    gPool3p78_pool78_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0063 : BasePool := (.leaf ⟨((3569, -670, -6442), (2942,
    -6385,
    2294), (-5770, -3670, -2815)), 1, 3, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0064 : BasePool := (.leaf ⟨((5615, 4802, -314), (4130,
    -4561,
    4102), (2470, -3290, -6145)), 2, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0065 : BasePool := (.node gPool3p78_pool78_part_0063
    gPool3p78_pool78_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0066 : BasePool := (.leaf ⟨((-335, -7030, 2270), (2602,
    -2239, -6550), (6914, 502, 2575)), 4, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0067 : BasePool := (.leaf ⟨((-6385, 2182, -3026), (3670,
    4751,
    -4318), (670, -5230, -5185)), 4, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0068 : BasePool := (.node gPool3p78_pool78_part_0066
    gPool3p78_pool78_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0069 : BasePool := (.node gPool3p78_pool78_part_0065
    gPool3p78_pool78_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0070 : BasePool := (.leaf ⟨((2465, -4930, -4930),
    (6242, -769, 3890), (-3106, -5458, 3905)), 1, 1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0071 : BasePool := (.leaf ⟨((-1601, 1882, -6970),
    (5930, 4415, -170), (4118, -5626, -2465)), 2, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0072 : BasePool := (.node gPool3p78_pool78_part_0070
    gPool3p78_pool78_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0073 : BasePool := (.leaf ⟨((1135, 1618, -7126),
    (-4270, 5999, 682), (5930, 4010, 1855)), 2, 5, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0074 : BasePool := (.leaf ⟨((-3535, -2078, 6154), (6370,
    -2479, 2822), (1270, 6650, 2975)), 4, 6, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0075 : BasePool := (.node gPool3p78_pool78_part_0073
    gPool3p78_pool78_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0076 : BasePool := (.node gPool3p78_pool78_part_0072
    gPool3p78_pool78_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0077 : BasePool := (.node gPool3p78_pool78_part_0069
    gPool3p78_pool78_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0078 : BasePool := (.leaf ⟨((-799,
    -6818, -2750), (-5950, -1025, 4270), (-4318, 2674, -5375)), 4, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0079 : BasePool := (.leaf ⟨((5455,
    -622, 4954), (4990, 929, -5378), (-170, 7310, 1105)), 3, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0080 : BasePool := (.node gPool3p78_pool78_part_0078
    gPool3p78_pool78_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0081 : BasePool := (.leaf ⟨((3103,
    -4054, -5350), (6554, 3103, 1450), (1450, -5350, 4895)), 4, 4, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0082 : BasePool := (.leaf ⟨((2575, 6778,
    1454), (-6550, 1871, 2878), (2270, -2290, 6655)), 2, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0083 : BasePool := (.node gPool3p78_pool78_part_0081
    gPool3p78_pool78_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0084 : BasePool := (.node gPool3p78_pool78_part_0080
    gPool3p78_pool78_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0085 : BasePool := (.leaf ⟨((3247, 4930, 4454), (1090,
    4495,
    -5770), (-6554, 3190, 1247)), 2, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0086 : BasePool := (.leaf ⟨((-1199,
    470, 7282), (-4618, 5665, -1126), (-5650, -4730, -625)), 3, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0087 : BasePool := (.node gPool3p78_pool78_part_0085
    gPool3p78_pool78_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0088 : BasePool := (.leaf ⟨((-3185, 5474, 3818), (-6670,
    -2465, -2030), (-230, -4318, 5999)), 4, 6, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0089 : BasePool := (.leaf ⟨((-5375, 4318, 2674), (-2750,
    799, -6818), (-4270, -5950, 1025)), 1, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0090 : BasePool := (.node gPool3p78_pool78_part_0088
    gPool3p78_pool78_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0091 : BasePool := (.node gPool3p78_pool78_part_0087
    gPool3p78_pool78_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0092 : BasePool := (.node gPool3p78_pool78_part_0084
    gPool3p78_pool78_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0093 : BasePool := (.node gPool3p78_pool78_part_0077
    gPool3p78_pool78_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0094 : BasePool := (.leaf ⟨((6145, -2, 4114), (-2210,
    -6239,
    3298), (3470, -3970, -5185)),
    1, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0095 : BasePool := (.leaf ⟨((5185, -2822, -4454), (-4730,
    271, -5678), (2330, 6830, -1615)), 1, 6,
    1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0096 : BasePool := (.node gPool3p78_pool78_part_0094
    gPool3p78_pool78_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0097 : BasePool := (.leaf ⟨((2015, -6358, 3194), (6970,
    2431, 442), (-1430, 2890, 6655)), 1, 6,
    2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0098 : BasePool := (.leaf ⟨((-145, 7250, -1450), (-2290,
    -1423, -6886), (-7030, 314, 2273)), 1, 6, 11,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0099 : BasePool := (.node gPool3p78_pool78_part_0097
    gPool3p78_pool78_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0100 : BasePool := (.node gPool3p78_pool78_part_0096
    gPool3p78_pool78_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0101 : BasePool := (.leaf ⟨((3311, -6398, 1670), (-5410,
    -3695, -3430), (3802, 314, -6335)),
    3, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0102 : BasePool := (.leaf ⟨((-5425, 442, 5006), (3850,
    -4369, 4558), (3230, 5950, 2975)), 3, 5, 2,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0103 : BasePool := (.node gPool3p78_pool78_part_0101
    gPool3p78_pool78_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0104 : BasePool := (.leaf ⟨((5185, -4114, 3298), (3470,
    6145, 2210), (-3970, -2, 6239)), 3, 5, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0105 : BasePool := (.leaf ⟨((-7135, -974, 1682), (1870,
    -5185, 4930), (530, 5182, 5249)), 3, 6, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0106 : BasePool := (.node gPool3p78_pool78_part_0104
    gPool3p78_pool78_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0107 : BasePool := (.node gPool3p78_pool78_part_0103
    gPool3p78_pool78_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0108 : BasePool := (.node gPool3p78_pool78_part_0100
    gPool3p78_pool78_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0109 : BasePool := (.leaf ⟨((-5249, -2410, -4618), (4118,
    2095, -5774), (3190, -6670,
    -145)), 4, 3, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0110 : BasePool := (.leaf ⟨((-7201, -782, -1490), (-1630,
    1615, 7030), (-418, 7174,
    -1745)), 4, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0111 : BasePool := (.node gPool3p78_pool78_part_0109
    gPool3p78_pool78_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0112 : BasePool := (.leaf ⟨((4895, 526, 5518), (-4370,
    4895,
    3410), (-3410, -5518,
    3551)), 4, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0113 : BasePool := (.leaf ⟨((6145, 314, -4102), (2470,
    5615,
    4130), (3290, -4802, 4561)),
    4, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0114 : BasePool := (.node gPool3p78_pool78_part_0112
    gPool3p78_pool78_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0115 : BasePool := (.node gPool3p78_pool78_part_0111
    gPool3p78_pool78_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0116 : BasePool := (.leaf ⟨((-4159, -3562, 4970), (3430,
    -6335, -1670), (5062,
    1366, 5215)), 1, 1, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0117 : BasePool := (.leaf ⟨((-4255, -4510, -4030), (5630,
    -1153, -4654), (2210,
    -5746, 4097)), 1, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0118 : BasePool := (.node gPool3p78_pool78_part_0116
    gPool3p78_pool78_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0119 : BasePool := (.leaf ⟨((-6287, -3890, -166), (-3470,
    5455, 3590),
    (-1766, 3130, -6463)), 2, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0120 : BasePool := (.leaf ⟨((-5777, 4510, 986), (3890,
    3905,
    4930), (2486,
    4370, -5423)), 2, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0121 : BasePool := (.node gPool3p78_pool78_part_0119
    gPool3p78_pool78_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0122 : BasePool := (.node gPool3p78_pool78_part_0118
    gPool3p78_pool78_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0123 : BasePool := (.node gPool3p78_pool78_part_0115
    gPool3p78_pool78_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0124 : BasePool := (.node gPool3p78_pool78_part_0108
    gPool3p78_pool78_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0125 : BasePool := (.node gPool3p78_pool78_part_0093
    gPool3p78_pool78_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0126 : BasePool := (.node gPool3p78_pool78_part_0062
    gPool3p78_pool78_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0127 : BasePool := (.leaf ⟨((1729,
    5590, -4522), (22, -4655, -5746), (-7190, 1330, -1105)), 2, 3, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0128 : BasePool := (.leaf ⟨((799, -782,
    7310), (6610, 3295, -370), (-3218, 6574, 1055)), 2, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0129 : BasePool := (.node gPool3p78_pool78_part_0127
    gPool3p78_pool78_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0130 : BasePool := (.leaf ⟨((7055, 2210,
    -170), (-782, 1951, -7090), (-2074, 6782, 2095)), 2, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0131 : BasePool := (.leaf ⟨((-6385, -3598, -986),
    (2030, -1711, -6902), (3130, -6230, 2465)), 2, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0132 : BasePool := (.node gPool3p78_pool78_part_0130
    gPool3p78_pool78_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0133 : BasePool := (.node gPool3p78_pool78_part_0129
    gPool3p78_pool78_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0134 : BasePool := (.leaf ⟨((-145, 2290,
    -7030), (638, 7009, 2270), (7366, -562, -335)), 3, 1, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0135 : BasePool := (.leaf ⟨((-7057, 2050, -826),
    (-2030, -7105, -290), (-874, -50, 7343)), 3, 2, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0136 : BasePool := (.node gPool3p78_pool78_part_0134
    gPool3p78_pool78_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0137 : BasePool := (.leaf ⟨((3857, 2650, 5726),
    (5510, 1855, -4570), (-3074, 6650, -1007)), 3, 2, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0138 : BasePool := (.leaf ⟨((4847, 2254, -5110),
    (-4046, -3247, -5270), (-3850, 6250, -895)), 3, 4, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0139 : BasePool := (.node gPool3p78_pool78_part_0137
    gPool3p78_pool78_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0140 : BasePool := (.node gPool3p78_pool78_part_0136
    gPool3p78_pool78_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0141 : BasePool := (.node gPool3p78_pool78_part_0133
    gPool3p78_pool78_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0142 : BasePool := (.leaf ⟨((-3695, -5410, 3430), (1490,
    -4577, -5614), (6230, -2114, 3377)), 3, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0143 : BasePool := (.leaf ⟨((3151, 518, -6670), (-5110,
    4945, -2030), (4318, 5474, 2465)), 4, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0144 : BasePool := (.node gPool3p78_pool78_part_0142
    gPool3p78_pool78_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0145 : BasePool := (.leaf ⟨((-6385, 3130, -2030), (-3178,
    -6671, -290), (-1954, 622, 7105)), 4, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0146 : BasePool := (.leaf ⟨((-1519, -6758, 2590), (4250,
    -2975, -5270), (5858, 406, 4495)), 4, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0147 : BasePool := (.node gPool3p78_pool78_part_0145
    gPool3p78_pool78_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0148 : BasePool := (.node gPool3p78_pool78_part_0144
    gPool3p78_pool78_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0149 : BasePool := (.leaf ⟨((-5423, -3886, -3190), (2686,
    1727, -6670), (4250, -6050, 145)), 4, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0150 : BasePool := (.leaf ⟨((-6895, -2642, 406), (-1310,
    4319, 5858), (-2330, 5390, -4495)), 4, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0151 : BasePool := (.node gPool3p78_pool78_part_0149
    gPool3p78_pool78_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0152 : BasePool := (.leaf ⟨((7009, 1462, -1850), (2330,
    -5185, 4730), (-362, -5066, -5375)), 1, 1, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0153 : BasePool := (.leaf ⟨((-5089, 5198, -1330), (-5230,
    -5215, -370), (-1198, 686, 7265)), 1, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0154 : BasePool := (.node gPool3p78_pool78_part_0152
    gPool3p78_pool78_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0155 : BasePool := (.node gPool3p78_pool78_part_0151
    gPool3p78_pool78_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0156 : BasePool := (.node gPool3p78_pool78_part_0148
    gPool3p78_pool78_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0157 : BasePool := (.node gPool3p78_pool78_part_0141
    gPool3p78_pool78_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0158 : BasePool := (.leaf ⟨((-3089, 530, 6698), (-6302,
    -2785, -2686), (2330, -6830,
    1615)), 4, 2, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0159 : BasePool := (.leaf ⟨((4577, 3250, -4814), (-5150,
    5105, -1450), (2686, 4250, 5423)),
    4, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0160 : BasePool := (.node gPool3p78_pool78_part_0158
    gPool3p78_pool78_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0161 : BasePool := (.leaf ⟨((799, 4130, -6082), (4318,
    -5215, -2974), (-5950, -3230,
    -2975)), 4, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0162 : BasePool := (.leaf ⟨((4031, 5510, -2842), (-5642,
    1855, -4406), (-2570, 4570,
    5215)), 1, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0163 : BasePool := (.node gPool3p78_pool78_part_0161
    gPool3p78_pool78_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0164 : BasePool := (.node gPool3p78_pool78_part_0160
    gPool3p78_pool78_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0165 : BasePool := (.leaf ⟨((-175, 3230, -6650), (1406,
    6545, 3142),
    (7258, -1190, -769)), 2, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0166 : BasePool := (.leaf ⟨((-4097, -170, 6154), (5930,
    -2095, 3890), (1654,
    7090, 1297)), 1, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0167 : BasePool := (.node gPool3p78_pool78_part_0165
    gPool3p78_pool78_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0168 : BasePool := (.leaf ⟨((5599, -1190, 4682), (-2918,
    -6545, 1826),
    (3850, -3230, -5425)), 2, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0169 : BasePool := (.leaf ⟨((929, -7078, -1930), (-4390,
    -2095, 5570),
    (-5878, 446, -4465)), 1, 1, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0170 : BasePool := (.node gPool3p78_pool78_part_0168
    gPool3p78_pool78_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0171 : BasePool := (.node gPool3p78_pool78_part_0167
    gPool3p78_pool78_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0172 : BasePool := (.node gPool3p78_pool78_part_0164
    gPool3p78_pool78_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0173 : BasePool := (.leaf ⟨((3103, 4054, 5350),
    (-6554, 3103, 1450), (-1450, -5350, 4895)), 1, 1, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0174 : BasePool := (.leaf ⟨((1855, 1870, 6910), (1666,
    -7055, 1462), (6962, 1190, -2191)), 1, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0175 : BasePool := (.node gPool3p78_pool78_part_0173
    gPool3p78_pool78_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0176 : BasePool := (.leaf ⟨((-1, 7310, 1118), (-1118,
    1105, -7226), (-7310, -170, 1105)), 1, 3, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0177 : BasePool := (.leaf ⟨((-175, -6574, -3382), (-3230,
    -2975, 5950), (-6650, 1618, -2801)), 1, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0178 : BasePool := (.node gPool3p78_pool78_part_0176
    gPool3p78_pool78_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0179 : BasePool := (.node gPool3p78_pool78_part_0175
    gPool3p78_pool78_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0180 : BasePool := (.leaf ⟨((3905, -6202,
    986), (-1610, -2111, -6902), (6070, 3430, -2465)), 1, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0181 : BasePool := (.leaf ⟨((-3695, 3430, 5410),
    (6230, 3377, 2114), (-1490, 5614, -4577)), 1, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0182 : BasePool := (.node gPool3p78_pool78_part_0180
    gPool3p78_pool78_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0183 : BasePool := (.leaf ⟨((-5345, -4886,
    1498), (4970, -4465, 3170), (-1190, 3298, 6511)), 1, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0184 : BasePool := (.leaf ⟨((6335, 2030, -3230),
    (1742, 4031, 5950), (3394, -5858, 2975)), 2, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0185 : BasePool := (.node gPool3p78_pool78_part_0183
    gPool3p78_pool78_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0186 : BasePool := (.node gPool3p78_pool78_part_0182
    gPool3p78_pool78_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0187 : BasePool := (.node gPool3p78_pool78_part_0179
    gPool3p78_pool78_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0188 : BasePool := (.node gPool3p78_pool78_part_0172
    gPool3p78_pool78_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0189 : BasePool := (.node gPool3p78_pool78_part_0157
    gPool3p78_pool78_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0190 : BasePool := (.leaf ⟨((7055, 890, -2030), (1190,
    4193,
    5974), (1870, -6026, 3857)), 2, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0191 : BasePool := (.leaf ⟨((-3505, -6082, 2326), (5710,
    -1601, 4418), (-3130, 3890, 5455)), 2, 6, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0192 : BasePool := (.node gPool3p78_pool78_part_0190
    gPool3p78_pool78_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0193 : BasePool := (.leaf ⟨((-5329, 5122, 230), (-4990,
    -5105, -1930), (-1178, -1546, 7135)), 3, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0194 : BasePool := (.leaf ⟨((-5599, -2918, -3850), (1190,
    -6545, 3230), (-4682, 1826, 5425)), 3, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0195 : BasePool := (.node gPool3p78_pool78_part_0193
    gPool3p78_pool78_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0196 : BasePool := (.node gPool3p78_pool78_part_0192
    gPool3p78_pool78_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0197 : BasePool := (.leaf ⟨((2975, 6562, -1666), (-5650,
    3409, 3338), (3730, -70, 6385)), 3, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0198 : BasePool := (.leaf ⟨((-161, 6902, -2650), (3130,
    2465, 6230), (6698, -986, -2975)), 4, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0199 : BasePool := (.node gPool3p78_pool78_part_0197
    gPool3p78_pool78_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0200 : BasePool := (.leaf ⟨((-895, -7310, 670), (-7282,
    799,
    -1010), (926, -782, -7295)), 4, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0201 : BasePool := (.leaf ⟨((-3247, -4046, -5270), (6446,
    -497, -3590), (1610, -6170, 3745)), 4, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0202 : BasePool := (.node gPool3p78_pool78_part_0200
    gPool3p78_pool78_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0203 : BasePool := (.node gPool3p78_pool78_part_0199
    gPool3p78_pool78_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0204 : BasePool := (.node gPool3p78_pool78_part_0196
    gPool3p78_pool78_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0205 : BasePool := (.leaf ⟨((4561, 2198, 5390), (1190,
    -7055, 1870), (5698, -286, -4705)), 4, 1,
    12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0206 : BasePool := (.leaf ⟨((-2273, -6610, 2414), (-1310,
    -2095, -6970), (6914, -2570, -527)), 4, 3, 4,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0207 : BasePool := (.node gPool3p78_pool78_part_0205
    gPool3p78_pool78_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0208 : BasePool := (.leaf ⟨((2255, -6554, 2578), (6970,
    2465, 170), (-1010, 2378, 6929)), 4, 5, 9,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0209 : BasePool := (.leaf ⟨((-6305, -3046, 2378), (-3670,
    3295, -5510), (1210, -5878, -4321)), 4, 6, 16,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0210 : BasePool := (.node gPool3p78_pool78_part_0208
    gPool3p78_pool78_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0211 : BasePool := (.node gPool3p78_pool78_part_0207
    gPool3p78_pool78_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0212 : BasePool := (.leaf ⟨((-7055, 1930, 1090), (-2074,
    -4465, -5518), (-782, -5570, 4801)),
    1, 3, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0213 : BasePool := (.leaf ⟨((-929, -5378, -4990), (-7310,
    1105, 170), (622, 4954, -5455)), 2, 4,
    14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0214 : BasePool := (.node gPool3p78_pool78_part_0212
    gPool3p78_pool78_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0215 : BasePool := (.leaf ⟨((3983, 1406, 6070), (94,
    -7217,
    1610), (6230, -790, -3905)), 2, 4,
    14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0216 : BasePool := (.leaf ⟨((-6335, -3430, -1670), (3562,
    -4159, -4970), (1366, -5062, 5215)), 3, 1, 6,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0217 : BasePool := (.node gPool3p78_pool78_part_0215
    gPool3p78_pool78_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0218 : BasePool := (.node gPool3p78_pool78_part_0214
    gPool3p78_pool78_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0219 : BasePool := (.node gPool3p78_pool78_part_0211
    gPool3p78_pool78_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0220 : BasePool := (.node gPool3p78_pool78_part_0204
    gPool3p78_pool78_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0221 : BasePool := (.leaf ⟨((-3695, 1490, -6230), (-1778,
    6671, 2650), (6154,
    2822, -2975)), 3, 1, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0222 : BasePool := (.leaf ⟨((4465, -4970, -3170), (4886,
    5345, -1498), (3298,
    -1190, 6511)), 1, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0223 : BasePool := (.node gPool3p78_pool78_part_0221
    gPool3p78_pool78_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0224 : BasePool := (.leaf ⟨((-4369, 5930, -658), (-442,
    -1135, -7294),
    (-5950, -4270, 1025)), 1, 3, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0225 : BasePool := (.leaf ⟨((4705, 5434, 1738), (-4730,
    4975, -2750),
    (-3190, 638, 6641)), 1, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0226 : BasePool := (.node gPool3p78_pool78_part_0224
    gPool3p78_pool78_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0227 : BasePool := (.node gPool3p78_pool78_part_0223
    gPool3p78_pool78_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0228 : BasePool := (.leaf ⟨((833, 4994, -5390), (7106,
    833,
    1870), (1870, -5390, -4705)), 2, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0229 : BasePool := (.leaf ⟨((-3103, 5746, 3470), (754,
    4097,
    -6110),
    (-6670, -2210, -2305)), 3, 1, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0230 : BasePool := (.node gPool3p78_pool78_part_0228
    gPool3p78_pool78_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0231 : BasePool := (.leaf ⟨((-7105, -290, 2030), (50,
    -7343,
    -874),
    (2050, -826, 7057)), 3, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0232 : BasePool := (.leaf ⟨((-5215, 3230, -4130), (2974,
    -2975, -6082),
    (-4318, -5950, 799)), 2, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0233 : BasePool := (.node gPool3p78_pool78_part_0231
    gPool3p78_pool78_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0234 : BasePool := (.node gPool3p78_pool78_part_0230
    gPool3p78_pool78_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0235 : BasePool := (.node gPool3p78_pool78_part_0227
    gPool3p78_pool78_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0236 : BasePool := (.leaf ⟨((-3505, -6490, -530),
    (3130, -2207, 6326), (-5710, 2774, 3793)), 2, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0237 : BasePool := (.leaf ⟨((-3551, -5270, -3782),
    (-3782, 5185, -3674), (5270, 170, -5185)), 1, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0238 : BasePool := (.node gPool3p78_pool78_part_0236
    gPool3p78_pool78_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0239 : BasePool := (.leaf ⟨((4495, -3190, 4930),
    (5098, -961, -5270), (2914, 6602, 1615)), 3, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0240 : BasePool := (.leaf ⟨((-3023, -4730, -4814), (5350,
    -4895, 1450), (-4114, -2890, 5423)), 1, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0241 : BasePool := (.node gPool3p78_pool78_part_0239
    gPool3p78_pool78_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0242 : BasePool := (.node gPool3p78_pool78_part_0238
    gPool3p78_pool78_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0243 : BasePool := (.leaf ⟨((4367, 1430,
    -5794), (3670, -6305, 1210), (-4706, -3590, -4433)), 1, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0244 : BasePool := (.leaf ⟨((-3247, 6050,
    -2746), (4930, 145, -5510), (-4454, -4250, -4097)), 1, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0245 : BasePool := (.node gPool3p78_pool78_part_0243
    gPool3p78_pool78_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0246 : BasePool := (.leaf ⟨((-4321,
    5930, -922), (-2378, -2735, -6446), (-5510, -3470, 3505)), 1, 3, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0247 : BasePool := (.leaf ⟨((1615,
    -5270, 4930), (-4646, -4625, -3422), (5522, -2350, -4321)), 1, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0248 : BasePool := (.node gPool3p78_pool78_part_0246
    gPool3p78_pool78_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0249 : BasePool := (.node gPool3p78_pool78_part_0245
    gPool3p78_pool78_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0250 : BasePool := (.node gPool3p78_pool78_part_0242
    gPool3p78_pool78_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0251 : BasePool := (.node gPool3p78_pool78_part_0235
    gPool3p78_pool78_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0252 : BasePool := (.node gPool3p78_pool78_part_0220
    gPool3p78_pool78_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0253 : BasePool := (.node gPool3p78_pool78_part_0189
    gPool3p78_pool78_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0254 : BasePool := (.node gPool3p78_pool78_part_0126
    gPool3p78_pool78_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0255 : BasePool := (.leaf ⟨((-4369, -3190, 5042), (-5542,
    -145, -4894), (2210,
    -6670, -2305)), 1, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0256 : BasePool := (.leaf ⟨((145, 7030, 2290), (-1450,
    2273,
    -6886), (-7250, -314,
    1423)), 1, 5, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0257 : BasePool := (.node gPool3p78_pool78_part_0255
    gPool3p78_pool78_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0258 : BasePool := (.leaf ⟨((2465, -3106, 6242), (-4930,
    3905, 3890), (-4930,
    -5458, -769)), 1, 5, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0259 : BasePool := (.leaf ⟨((-1727, -6050, -3886),
    (-6670,
    -145, 3190), (-2686,
    4250, -5423)), 2, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0260 : BasePool := (.node gPool3p78_pool78_part_0258
    gPool3p78_pool78_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0261 : BasePool := (.node gPool3p78_pool78_part_0257
    gPool3p78_pool78_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0262 : BasePool := (.leaf ⟨((6145, 4114, 2), (3470,
    -5185,
    3970),
    (2210, -3298, -6239)), 2, 5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0263 : BasePool := (.leaf ⟨((-5185, -2330, 4730), (4454,
    1615, 5678),
    (-2822, 6830, 271)), 3, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0264 : BasePool := (.node gPool3p78_pool78_part_0262
    gPool3p78_pool78_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0265 : BasePool := (.leaf ⟨((-6815, -2254, -1778), (2030,
    -545,
    -7090), (2030, -7022, 1121)), 3, 6, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0266 : BasePool := (.leaf ⟨((-4255, 5458, 2606), (-2210,
    -4369,
    5542), (5630, 2410, 4145)), 3, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0267 : BasePool := (.node gPool3p78_pool78_part_0265
    gPool3p78_pool78_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0268 : BasePool := (.node gPool3p78_pool78_part_0264
    gPool3p78_pool78_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0269 : BasePool := (.node gPool3p78_pool78_part_0261
    gPool3p78_pool78_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0270 : BasePool := (.leaf ⟨((6545, 2422,
    -2446), (2890, -6721, 1078), (-1870, -1910, -6895)), 3, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0271 : BasePool := (.leaf ⟨((961, -3190,
    6602), (5098, -4495, -2914), (5270, 4930, 1615)), 4, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0272 : BasePool := (.node gPool3p78_pool78_part_0270
    gPool3p78_pool78_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0273 : BasePool := (.leaf ⟨((-1183, -290,
    7294), (2050, -7105, 50), (7006, 2030, 1217)), 4, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0274 : BasePool := (.leaf ⟨((5423, 1450, -4814),
    (2890, 4895, 4730), (4114, -5350, 3023)), 4, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0275 : BasePool := (.node gPool3p78_pool78_part_0273
    gPool3p78_pool78_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0276 : BasePool := (.node gPool3p78_pool78_part_0272
    gPool3p78_pool78_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0277 : BasePool := (.leaf ⟨((4415, 3382,
    -4874), (-170, -6001, -4318), (-5930, 2690, -3505)), 4, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0278 : BasePool := (.leaf ⟨((-1615, -7030,
    1630), (7174, -1745, -418), (782, 1490, 7201)), 2, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0279 : BasePool := (.node gPool3p78_pool78_part_0277
    gPool3p78_pool78_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0280 : BasePool := (.leaf ⟨((-2465, 2030,
    6670), (-4046, 5345, -3122), (-5678, -4690, -671)), 3, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0281 : BasePool := (.leaf ⟨((-6049, -182,
    -4250), (3590, 3745, -5270), (2282, -6374, -2975)), 4, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0282 : BasePool := (.node gPool3p78_pool78_part_0280
    gPool3p78_pool78_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0283 : BasePool := (.node gPool3p78_pool78_part_0279
    gPool3p78_pool78_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0284 : BasePool := (.node gPool3p78_pool78_part_0276
    gPool3p78_pool78_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0285 : BasePool := (.node gPool3p78_pool78_part_0269
    gPool3p78_pool78_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0286 : BasePool := (.leaf ⟨((-2095, 1822, 6854), (3890,
    6271, -478), (-5930, 3470, -2735)), 3, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0287 : BasePool := (.leaf ⟨((-4655, 1330, -5590), (-5746,
    -1105, 4522), (-22, 7190, 1729)), 2, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0288 : BasePool := (.node gPool3p78_pool78_part_0286
    gPool3p78_pool78_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0289 : BasePool := (.leaf ⟨((-5215, 3230, -4130), (4978,
    4879, -2470), (1646, -4522, -5615)), 2, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0290 : BasePool := (.leaf ⟨((4145, -5950, 1450), (5410,
    2737, -4234), (2870, 3434, 5887)), 2, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0291 : BasePool := (.node gPool3p78_pool78_part_0289
    gPool3p78_pool78_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0292 : BasePool := (.node gPool3p78_pool78_part_0288
    gPool3p78_pool78_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0293 : BasePool := (.leaf ⟨((6655, -2834, 1538), (3170,
    5105, -4310), (590, 4538, 5809)), 2, 5, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0294 : BasePool := (.leaf ⟨((4895, 526, -5518), (-4370,
    4895, -3410), (3410, 5518, 3551)), 3, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0295 : BasePool := (.node gPool3p78_pool78_part_0293
    gPool3p78_pool78_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0296 : BasePool := (.leaf ⟨((6655, 1538, -2834), (590,
    5809,
    4538), (3170, -4310, 5105)), 3, 6, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0297 : BasePool := (.leaf ⟨((4321,
    -5522, 2350), (-4930, -1615, 5270), (-3422, -4646, -4625)), 1, 1, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0298 : BasePool := (.node gPool3p78_pool78_part_0296
    gPool3p78_pool78_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0299 : BasePool := (.node gPool3p78_pool78_part_0295
    gPool3p78_pool78_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0300 : BasePool := (.node gPool3p78_pool78_part_0292
    gPool3p78_pool78_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0301 : BasePool := (.leaf ⟨((4369, 2410, -5458), (5542,
    -4145, 2606), (-2210, -5630, -4255)), 2, 2, 17,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0302 : BasePool := (.leaf ⟨((-3857, 5510, -3074), (-5590,
    -4655, -1330), (-2926, 1630, 6593)), 3, 3, 11,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0303 : BasePool := (.node gPool3p78_pool78_part_0301
    gPool3p78_pool78_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0304 : BasePool := (.leaf ⟨((-145, -7366, 638), (7030,
    -335,
    -2270), (2290, 562, 7009)), 1, 6, 10,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0305 : BasePool := (.leaf ⟨((-3647, -5950, 2446), (5230,
    -1105, 5110), (-3746, 4250, 4753)), 3, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0306 : BasePool := (.node gPool3p78_pool78_part_0304
    gPool3p78_pool78_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0307 : BasePool := (.node gPool3p78_pool78_part_0303
    gPool3p78_pool78_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0308 : BasePool := (.leaf ⟨((-3745, 6370, -290), (2414,
    1105, -6902), (-5902, -3590, -2639)), 4, 3,
    12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0309 : BasePool := (.leaf ⟨((3905, -3890, 4930), (-4510,
    -5777, -986), (4370, -2486, -5423)), 4, 5, 1,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0310 : BasePool := (.node gPool3p78_pool78_part_0308
    gPool3p78_pool78_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0311 : BasePool := (.leaf ⟨((3505, -1406, -6358), (-530,
    7135, -1870), (6490, 1342, 3281)), 2, 5, 1,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0312 : BasePool := (.leaf ⟨((-7327, 170, 986), (-950,
    1105,
    -7250), (-314, -7310, -1073)), 1, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0313 : BasePool := (.node gPool3p78_pool78_part_0311
    gPool3p78_pool78_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0314 : BasePool := (.node gPool3p78_pool78_part_0310
    gPool3p78_pool78_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0315 : BasePool := (.node gPool3p78_pool78_part_0307
    gPool3p78_pool78_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0316 : BasePool := (.node gPool3p78_pool78_part_0300
    gPool3p78_pool78_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0317 : BasePool := (.node gPool3p78_pool78_part_0285
    gPool3p78_pool78_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0318 : BasePool := (.leaf ⟨((-1615, -5962, -4066),
    (-6970,
    209, 2462), (-1870,
    4370, -5665)), 1, 5, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0319 : BasePool := (.leaf ⟨((-2975, 2974, 6082), (3230,
    -5215, 4130), (5950, 4318,
    799)), 1, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0320 : BasePool := (.node gPool3p78_pool78_part_0318
    gPool3p78_pool78_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0321 : BasePool := (.leaf ⟨((-175, 6650, -3230), (7258,
    769,
    1190), (1406, -3142,
    -6545)), 2, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0322 : BasePool := (.leaf ⟨((3247, -4454, -4930), (2746,
    -4097, 5510), (-6050, -4250,
    -145)), 2, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0323 : BasePool := (.node gPool3p78_pool78_part_0321
    gPool3p78_pool78_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0324 : BasePool := (.node gPool3p78_pool78_part_0320
    gPool3p78_pool78_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0325 : BasePool := (.leaf ⟨((-6001, 4118, -1310), (170,
    2465, 6970), (4318,
    5626, -2095)), 2, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0326 : BasePool := (.leaf ⟨((1121, -1778, -7090), (2030,
    -6815, 2030), (-7022,
    -2254, -545)), 3, 4, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0327 : BasePool := (.node gPool3p78_pool78_part_0325
    gPool3p78_pool78_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0328 : BasePool := (.leaf ⟨((2431, -6358, 2890), (-4250,
    -3775, -4730),
    (5542, -106, -4895)), 3, 4, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0329 : BasePool := (.leaf ⟨((-2095, -3746, -6022), (5230,
    3425, -3950),
    (4790, -5378, 1679)), 3, 6, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0330 : BasePool := (.node gPool3p78_pool78_part_0328
    gPool3p78_pool78_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0331 : BasePool := (.node gPool3p78_pool78_part_0327
    gPool3p78_pool78_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0332 : BasePool := (.node gPool3p78_pool78_part_0324
    gPool3p78_pool78_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0333 : BasePool := (.leaf ⟨((-5215, 5062, -1366),
    (-4970, -4159, 3562), (1670, 3430, 6335)), 3, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0334 : BasePool := (.leaf ⟨((2465, 3106, 6242), (4930,
    3905, -3890), (-4930, 5458, -769)), 3, 6, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0335 : BasePool := (.node gPool3p78_pool78_part_0333
    gPool3p78_pool78_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0336 : BasePool := (.leaf ⟨((-2639, -5902, 3590),
    (-290, -3745, -6370), (6902, -2414, 1105)), 4, 1, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0337 : BasePool := (.leaf ⟨((4927, 3470, 4286), (-2690,
    -3505, 5930), (4814, -5510, -1073)), 4, 2, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0338 : BasePool := (.node gPool3p78_pool78_part_0336
    gPool3p78_pool78_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0339 : BasePool := (.node gPool3p78_pool78_part_0335
    gPool3p78_pool78_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0340 : BasePool := (.leaf ⟨((-3023, 4730,
    4814), (-5350, -4895, 1450), (4114, -2890, 5423)), 4, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0341 : BasePool := (.leaf ⟨((-4063, 1330, 6034),
    (-5950, 1105, -4250), (-1666, -7190, 463)), 4, 3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0342 : BasePool := (.node gPool3p78_pool78_part_0340
    gPool3p78_pool78_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0343 : BasePool := (.leaf ⟨((4415, -4874,
    3382), (-5930, -3505, 2690), (-170, -4318, -6001)), 4, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0344 : BasePool := (.leaf ⟨((5665, 3214, 3502),
    (-4370, 5665, 1870), (-1870, -3502, 6239)), 1, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0345 : BasePool := (.node gPool3p78_pool78_part_0343
    gPool3p78_pool78_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0346 : BasePool := (.node gPool3p78_pool78_part_0342
    gPool3p78_pool78_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0347 : BasePool := (.node gPool3p78_pool78_part_0339
    gPool3p78_pool78_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0348 : BasePool := (.node gPool3p78_pool78_part_0332
    gPool3p78_pool78_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0349 : BasePool := (.leaf ⟨((145, 1450, -7250), (7370,
    -607,
    26), (-590, -7226, -1457)), 1, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0350 : BasePool := (.leaf ⟨((-3263, -1066, -6550), (6634,
    -337, -3250), (170, -7310, 1105)), 4, 4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0351 : BasePool := (.node gPool3p78_pool78_part_0349
    gPool3p78_pool78_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0352 : BasePool := (.leaf ⟨((4415, 4874, 3382), (5930,
    -3505, -2690), (-170, 4318, -6001)), 2, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0353 : BasePool := (.leaf ⟨((7295, 670, 1010), (-926,
    -895,
    7282), (782, -7310, -799)), 3, 2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0354 : BasePool := (.node gPool3p78_pool78_part_0352
    gPool3p78_pool78_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0355 : BasePool := (.node gPool3p78_pool78_part_0351
    gPool3p78_pool78_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0356 : BasePool := (.leaf ⟨((-4913, 5270, 1666), (3430,
    4655, -4610), (-4334, -2290, -5537)), 3, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0357 : BasePool := (.leaf ⟨((5999, -1618, 4010), (-4270,
    -1135, 5930), (-682, -7126, -1855)), 1, 1, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0358 : BasePool := (.node gPool3p78_pool78_part_0356
    gPool3p78_pool78_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0359 : BasePool := (.leaf ⟨((4097, 5846, -1930), (6154,
    -3953, 1090), (-170, -2210, -7055)), 1, 1, 17,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0360 : BasePool := (.leaf ⟨((4561, -5390, -2198), (-5698,
    -4705, -286), (-1190, 1870, -7055)), 1, 3, 10,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0361 : BasePool := (.node gPool3p78_pool78_part_0359
    gPool3p78_pool78_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0362 : BasePool := (.node gPool3p78_pool78_part_0358
    gPool3p78_pool78_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0363 : BasePool := (.node gPool3p78_pool78_part_0355
    gPool3p78_pool78_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0364 : BasePool := (.leaf ⟨((-2849, 6790, 682), (-6182,
    -2255, -3374), (-2890, -1870,
    6545)), 1, 3, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0365 : BasePool := (.leaf ⟨((-3841, -5830, 2438), (2438,
    1265, 6866), (-5830, 4370,
    1265)), 1, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0366 : BasePool := (.node gPool3p78_pool78_part_0364
    gPool3p78_pool78_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0367 : BasePool := (.leaf ⟨((-5809, 3962, -2290), (-4570,
    -5215, 2570), (-238,
    3434, 6545)), 1, 4, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0368 : BasePool := (.leaf ⟨((1937, -1534, 6970), (2834,
    -6463, -2210), (6550, 3250,
    -1105)), 2, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0369 : BasePool := (.node gPool3p78_pool78_part_0367
    gPool3p78_pool78_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0370 : BasePool := (.node gPool3p78_pool78_part_0366
    gPool3p78_pool78_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0371 : BasePool := (.leaf ⟨((-2479, 2078, -6650), (-6370,
    -3535, 1270),
    (-2822, 6154, 2975)), 2, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0372 : BasePool := (.leaf ⟨((2737, -6530, -2134), (-5950,
    -1105, -4250),
    (3434, 3290, -5663)), 2, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0373 : BasePool := (.node gPool3p78_pool78_part_0371
    gPool3p78_pool78_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0374 : BasePool := (.leaf ⟨((-1327, -6986, 2030), (-4886,
    -673,
    -5510), (5390, -2330, -4495)), 3, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0375 : BasePool := (.leaf ⟨((-2639, 4970, 4798), (1798,
    -4465,
    5614), (6670, 3170, 385)), 3, 2, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0376 : BasePool := (.node gPool3p78_pool78_part_0374
    gPool3p78_pool78_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0377 : BasePool := (.node gPool3p78_pool78_part_0373
    gPool3p78_pool78_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0378 : BasePool := (.node gPool3p78_pool78_part_0370
    gPool3p78_pool78_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0379 : BasePool := (.node gPool3p78_pool78_part_0363
    gPool3p78_pool78_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0380 : BasePool := (.node gPool3p78_pool78_part_0348
    gPool3p78_pool78_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0381 : BasePool := (.node gPool3p78_pool78_part_0317
    gPool3p78_pool78_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0382 : BasePool := (.leaf ⟨((799, 7310, -782), (-3218,
    1055,
    6574), (6610, -370, 3295)), 3, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0383 : BasePool := (.leaf ⟨((-1457, 26, -7250), (-7226,
    -607, 1450), (-590, 7370, 145)), 3, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0384 : BasePool := (.node gPool3p78_pool78_part_0382
    gPool3p78_pool78_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0385 : BasePool := (.leaf ⟨((-5759, 3590, -2938), (-3862,
    -6305, -134), (-2570, 1430, 6785)), 4, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0386 : BasePool := (.leaf ⟨((-4097, -6154, 170), (5846,
    -3953, -2210), (1930, -1090, 7055)), 4, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0387 : BasePool := (.node gPool3p78_pool78_part_0385
    gPool3p78_pool78_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0388 : BasePool := (.node gPool3p78_pool78_part_0384
    gPool3p78_pool78_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0389 : BasePool := (.leaf ⟨((4945, -5110, 2030), (518,
    3151,
    6670), (-5474, -4318, 2465)), 4, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0390 : BasePool := (.leaf ⟨((-6767, -670, -2906), (1010,
    -7295, -670), (-2806, -1010, 6767)), 3, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0391 : BasePool := (.node gPool3p78_pool78_part_0389
    gPool3p78_pool78_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0392 : BasePool := (.leaf ⟨((2785, -6830, -530), (-6802,
    -2689, -1090), (814, 898, -7295)), 1, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0393 : BasePool := (.leaf ⟨((5903, 3746, -2410), (-754,
    -3103, -6670), (-4390, 5570, -2095)), 1, 4, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0394 : BasePool := (.node gPool3p78_pool78_part_0392
    gPool3p78_pool78_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0395 : BasePool := (.node gPool3p78_pool78_part_0391
    gPool3p78_pool78_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0396 : BasePool := (.node gPool3p78_pool78_part_0388
    gPool3p78_pool78_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0397 : BasePool := (.leaf ⟨((-1711, 3290, 6398), (6902,
    -1105, 2414), (2030, 6530, -2815)),
    1, 3, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0398 : BasePool := (.leaf ⟨((-2191, -1190, 6962), (1462,
    7055, 1666), (-6910, 1870, -1855)), 3, 2,
    2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0399 : BasePool := (.node gPool3p78_pool78_part_0397
    gPool3p78_pool78_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0400 : BasePool := (.leaf ⟨((2737, 6530, 2134), (5950,
    -1105, -4250), (-3434, 3290, -5663)), 3,
    3, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0401 : BasePool := (.leaf ⟨((833, -4994, 5390), (-7106,
    833,
    1870), (-1870, -5390, -4705)), 3, 4, 17,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0402 : BasePool := (.node gPool3p78_pool78_part_0400
    gPool3p78_pool78_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0403 : BasePool := (.node gPool3p78_pool78_part_0399
    gPool3p78_pool78_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0404 : BasePool := (.leaf ⟨((7009, -1850, 1462), (362,
    5375,
    5066), (-2330, -4730, 5185)), 1,
    2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0405 : BasePool := (.leaf ⟨((961, 3190, -6602), (-5098,
    -4495, -2914), (-5270, 4930, 1615)), 1, 2, 8,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0406 : BasePool := (.node gPool3p78_pool78_part_0404
    gPool3p78_pool78_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0407 : BasePool := (.leaf ⟨((-1903, -5150, 4954), (4370,
    -4895, -3410), (5654, 2050, 4303)), 4, 3,
    12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0408 : BasePool := (.leaf ⟨((4145, 3890, 4730), (-6050,
    3487, 2434), (-950, -5234, 5137)), 1, 6, 11,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0409 : BasePool := (.node gPool3p78_pool78_part_0407
    gPool3p78_pool78_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0410 : BasePool := (.node gPool3p78_pool78_part_0406
    gPool3p78_pool78_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0411 : BasePool := (.node gPool3p78_pool78_part_0403
    gPool3p78_pool78_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0412 : BasePool := (.node gPool3p78_pool78_part_0396
    gPool3p78_pool78_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0413 : BasePool := (.leaf ⟨((769, 4930, 5458), (-6242,
    -2465, 3106), (3890,
    -4930, 3905)), 1, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0414 : BasePool := (.leaf ⟨((4753, 5110, 2446), (-4250,
    1105, 5950), (3746, -5230,
    3647)), 1, 3, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0415 : BasePool := (.node gPool3p78_pool78_part_0413
    gPool3p78_pool78_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0416 : BasePool := (.leaf ⟨((-5185, 4730, 2330), (-2822,
    271, -6830), (-4454,
    -5678, 1615)), 1, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0417 : BasePool := (.leaf ⟨((5105, -5350, 50), (1930,
    1777,
    -6914), (4990, 4786,
    2623)), 1, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0418 : BasePool := (.node gPool3p78_pool78_part_0416
    gPool3p78_pool78_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0419 : BasePool := (.node gPool3p78_pool78_part_0415
    gPool3p78_pool78_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0420 : BasePool := (.leaf ⟨((2015, -5326, 4718), (6370,
    3535, 1270),
    (-3170, 3718, 5551)), 1, 6, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0421 : BasePool := (.leaf ⟨((-6335, 3430, -1670), (-3562,
    -4159, 4970),
    (1366, 5062, 5215)), 1, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0422 : BasePool := (.node gPool3p78_pool78_part_0420
    gPool3p78_pool78_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0423 : BasePool := (.leaf ⟨((3247, 6250, 2254), (5270,
    -895,
    -5110),
    (-4046, 3850, -4847)), 1, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0424 : BasePool := (.leaf ⟨((4895, 1450, -5350), (5350,
    -3103, 4054),
    (-1450, -6554, -3103)), 3, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0425 : BasePool := (.node gPool3p78_pool78_part_0423
    gPool3p78_pool78_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0426 : BasePool := (.node gPool3p78_pool78_part_0422
    gPool3p78_pool78_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0427 : BasePool := (.node gPool3p78_pool78_part_0419
    gPool3p78_pool78_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0428 : BasePool := (.leaf ⟨((2305, -6442, 2806),
    (4010, 3631, 5042), (-5770, -50, 4625)), 3, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0429 : BasePool := (.leaf ⟨((-4255, 5146, -3178), (5930,
    2785, -3430), (-1190, -4522, -5729)), 3, 6, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0430 : BasePool := (.node gPool3p78_pool78_part_0428
    gPool3p78_pool78_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0431 : BasePool := (.leaf ⟨((-4751, 3670, 4318),
    (2182, 6385, -3026), (-5230, -670, -5185)), 1, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0432 : BasePool := (.leaf ⟨((-5185, -1870, -4930),
    (-4702, -1489, 5510), (-2386, 6998, -145)), 1, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0433 : BasePool := (.node gPool3p78_pool78_part_0431
    gPool3p78_pool78_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0434 : BasePool := (.node gPool3p78_pool78_part_0430
    gPool3p78_pool78_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0435 : BasePool := (.leaf ⟨((4655,
    5590, -1330), (-5510, 3857, -3074), (-1630, 2926, 6593)), 3, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0436 : BasePool := (.leaf ⟨((4031, 2842,
    5510), (-5510, 4655, 1630), (-2842, -4994, 4655)), 3, 4, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0437 : BasePool := (.node gPool3p78_pool78_part_0435
    gPool3p78_pool78_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0438 : BasePool := (.leaf ⟨((527, -6914,
    2570), (2414, -2273, -6610), (6970, 1310, 2095)), 3, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0439 : BasePool := (.leaf ⟨((-4321, 4930, 3422),
    (-2078, -5185, 4846), (5630, 1870, 4415)), 3, 2, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0440 : BasePool := (.node gPool3p78_pool78_part_0438
    gPool3p78_pool78_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0441 : BasePool := (.node gPool3p78_pool78_part_0437
    gPool3p78_pool78_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0442 : BasePool := (.node gPool3p78_pool78_part_0434
    gPool3p78_pool78_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0443 : BasePool := (.node gPool3p78_pool78_part_0427
    gPool3p78_pool78_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0444 : BasePool := (.node gPool3p78_pool78_part_0412
    gPool3p78_pool78_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0445 : BasePool := (.leaf ⟨((7057, 2210, -26), (-2210,
    7055,
    -170), (-26, 170, 7393)), 3, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0446 : BasePool := (.leaf ⟨((-401, 7190, -1682), (-4682,
    1055, 5626), (5710, 1370, 4495)), 3, 3, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0447 : BasePool := (.node gPool3p78_pool78_part_0445
    gPool3p78_pool78_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0448 : BasePool := (.leaf ⟨((1135, 5570, -4730), (-6974,
    2255, 982), (2182, 4310, 5599)), 3, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0449 : BasePool := (.leaf ⟨((-929, -4990, -5378), (622,
    -5455, 4954), (-7310, 170, 1105)), 3, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0450 : BasePool := (.node gPool3p78_pool78_part_0448
    gPool3p78_pool78_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0451 : BasePool := (.node gPool3p78_pool78_part_0447
    gPool3p78_pool78_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0452 : BasePool := (.leaf ⟨((-3535, -4334, 4838), (2030,
    4495, 5510), (-6170, 3962, -959)), 3, 5, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0453 : BasePool := (.leaf ⟨((2095, 4318, 5626), (-1310,
    6001, -4118), (-6970, 170, 2465)), 1, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0454 : BasePool := (.node gPool3p78_pool78_part_0452
    gPool3p78_pool78_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0455 : BasePool := (.leaf ⟨((-385, -5614, -4798), (3170,
    -4465, 4970), (-6670, -1798, 2639)), 1, 6, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0456 : BasePool := (.leaf ⟨((-3295, 6242, -2206), (-1090,
    1919, 7058), (6530, 3470, 65)), 1, 6, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0457 : BasePool := (.node gPool3p78_pool78_part_0455
    gPool3p78_pool78_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0458 : BasePool := (.node gPool3p78_pool78_part_0454
    gPool3p78_pool78_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0459 : BasePool := (.node gPool3p78_pool78_part_0451
    gPool3p78_pool78_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0460 : BasePool := (.leaf ⟨((769, -4930, -5458), (6242,
    -2465, 3106), (-3890, -4930, 3905)),
    4, 2, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0461 : BasePool := (.leaf ⟨((5633, -4394, 1910), (-106,
    2833, 6830), (-4790, -5230, 2095)), 3, 4, 9,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0462 : BasePool := (.node gPool3p78_pool78_part_0460
    gPool3p78_pool78_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0463 : BasePool := (.leaf ⟨((-3409, -6230, -2062),
    (-4262,
    335, 6034), (-4990, 3970, -3745)), 3, 2,
    13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0464 : BasePool := (.leaf ⟨((5633, -4790, -106), (-1910,
    -2095, -6830), (4394, 5230, -2833)), 3, 2, 6,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0465 : BasePool := (.node gPool3p78_pool78_part_0463
    gPool3p78_pool78_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0466 : BasePool := (.node gPool3p78_pool78_part_0462
    gPool3p78_pool78_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0467 : BasePool := (.leaf ⟨((1679, -6490, 3122), (-7078,
    -895, 1946), (-1330, -3430,
    -6415)), 1, 2, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0468 : BasePool := (.leaf ⟨((-7295, -1190, -230), (1078,
    -5729, -4550), (554, -4522,
    5825)), 1, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0469 : BasePool := (.node gPool3p78_pool78_part_0467
    gPool3p78_pool78_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0470 : BasePool := (.leaf ⟨((-5185, -5158, 1094), (5270,
    -5119, 842), (170, 1370,
    7265)), 1, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0471 : BasePool := (.leaf ⟨((145, 4930, 5510), (7106,
    -1615,
    1258), (2042, 5270, -4769)),
    2, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0472 : BasePool := (.node gPool3p78_pool78_part_0470
    gPool3p78_pool78_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0473 : BasePool := (.node gPool3p78_pool78_part_0469
    gPool3p78_pool78_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0474 : BasePool := (.node gPool3p78_pool78_part_0466
    gPool3p78_pool78_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0475 : BasePool := (.node gPool3p78_pool78_part_0459
    gPool3p78_pool78_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0476 : BasePool := (.leaf ⟨((-4031, -2570, 5642), (2842,
    5215,
    4406), (-5510, 4570, -1855)), 2, 2, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0477 : BasePool := (.leaf ⟨((-4255, -5930, 1190), (5146,
    -2785,
    4522), (-3178, 3430, 5729)), 3, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0478 : BasePool := (.node gPool3p78_pool78_part_0476
    gPool3p78_pool78_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0479 : BasePool := (.leaf ⟨((6785, 2914, 398), (2270,
    -5825,
    3950), (1870, -3502, -6239)), 3, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0480 : BasePool := (.leaf ⟨((5137, 5234, 950), (2434,
    -3487,
    6050),
    (4730, -3890, -4145)), 4, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0481 : BasePool := (.node gPool3p78_pool78_part_0479
    gPool3p78_pool78_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0482 : BasePool := (.node gPool3p78_pool78_part_0478
    gPool3p78_pool78_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0483 : BasePool := (.leaf ⟨((785, -5630, -4730), (-7138,
    559, -1850), (1766, 4762, -5375)), 4, 4, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0484 : BasePool := (.leaf ⟨((2465, -6902, -986), (6070,
    2639,
    -3298), (3430, 290, 6545)), 4, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0485 : BasePool := (.node gPool3p78_pool78_part_0483
    gPool3p78_pool78_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0486 : BasePool := (.leaf ⟨((-1105, 5746, 4522), (-1330,
    -4655,
    5590), (7190, 22, 1729)), 4, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0487 : BasePool := (.leaf ⟨((-4193, -1190, 5974), (-890,
    -7055, -2030),
    (6026, -1870, 3857)), 1, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0488 : BasePool := (.node gPool3p78_pool78_part_0486
    gPool3p78_pool78_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0489 : BasePool := (.node gPool3p78_pool78_part_0485
    gPool3p78_pool78_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0490 : BasePool := (.node gPool3p78_pool78_part_0482
    gPool3p78_pool78_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0491 : BasePool := (.leaf ⟨((-3535, 4334, -4838),
    (-2030, 4495, 5510), (6170, 3962, -959)), 2, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0492 : BasePool := (.leaf ⟨((-7105, -1190, -1670),
    (1450, 1343, -7126), (1450, -7174, -1057)), 4, 5, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0493 : BasePool := (.node gPool3p78_pool78_part_0491
    gPool3p78_pool78_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0494 : BasePool := (.leaf ⟨((-7327, -314, 950),
    (-986, 1073, -7250), (170, -7310, -1105)), 3, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0495 : BasePool := (.leaf ⟨((-959, -4838, -5510), (6170,
    -3535, 2030), (-3962, -4334, 4495)), 1, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0496 : BasePool := (.node gPool3p78_pool78_part_0494
    gPool3p78_pool78_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0497 : BasePool := (.node gPool3p78_pool78_part_0493
    gPool3p78_pool78_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0498 : BasePool := (.leaf ⟨((6655, 2374,
    2182), (-470, 5665, -4730), (-3190, 4118, 5249)), 1, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0499 : BasePool := (.leaf ⟨((527, 2570, -6914),
    (6970, 2095, 1310), (2414, -6610, -2273)), 2, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0500 : BasePool := (.node gPool3p78_pool78_part_0498
    gPool3p78_pool78_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0501 : BasePool := (.leaf ⟨((5713, -2234,
    4130), (-4234, -5263, 3010), (2030, -4690, -5345)), 2, 4, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0502 : BasePool := (.leaf ⟨((4769, 1258,
    -5510), (5270, 1615, 4930), (2042, -7106, 145)), 4, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0503 : BasePool := (.node gPool3p78_pool78_part_0501
    gPool3p78_pool78_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0504 : BasePool := (.node gPool3p78_pool78_part_0500
    gPool3p78_pool78_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0505 : BasePool := (.node gPool3p78_pool78_part_0497
    gPool3p78_pool78_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0506 : BasePool := (.node gPool3p78_pool78_part_0490
    gPool3p78_pool78_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0507 : BasePool := (.node gPool3p78_pool78_part_0475
    gPool3p78_pool78_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0508 : BasePool := (.node gPool3p78_pool78_part_0444
    gPool3p78_pool78_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0509 : BasePool := (.node gPool3p78_pool78_part_0381
    gPool3p78_pool78_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78_part_0510 : BasePool := (.node gPool3p78_pool78_part_0254
    gPool3p78_pool78_part_0509)

/-- Generated certificate root. -/
noncomputable def pool78 : BasePool := gPool3p78_pool78_part_0510

theorem pool78_ok : poolValid 17 29 dirs17 dirs29 pool78 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
