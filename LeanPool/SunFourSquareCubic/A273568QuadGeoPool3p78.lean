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
noncomputable abbrev gPool3p78_pool78Part0000 : BasePool := (.leaf ⟨((-4607, 1870, -5474), (4990,
    -2255, -4970), (-2926, -6790, 143)), 1, 3, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0001 : BasePool := (.leaf ⟨((3983, -6070, 1406), (-6230,
    -3905, 790), (94, -1610, -7217)), 1, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0002 : BasePool := (.node gPool3p78_pool78Part0000
    gPool3p78_pool78Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0003 : BasePool := (.leaf ⟨((6641, -3190, -638), (1738,
    4705, -5434), (2750, 4730, 4975)), 2, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0004 : BasePool := (.leaf ⟨((-769, 6242, -3890), (-4930,
    2465,
    4930), (5458, 3106, 3905)), 2, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0005 : BasePool := (.node gPool3p78_pool78Part0003
    gPool3p78_pool78Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0006 : BasePool := (.node gPool3p78_pool78Part0002
    gPool3p78_pool78Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0007 : BasePool := (.leaf ⟨((7055, -170, 2210), (-2074,
    2095, 6782), (-782, -7090, 1951)), 3, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0008 : BasePool := (.leaf ⟨((5089, -5230, -1198), (-5198,
    -5215,
    686), (-1330, 370, -7265)), 4, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0009 : BasePool := (.node gPool3p78_pool78Part0007
    gPool3p78_pool78Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0010 : BasePool := (.leaf ⟨((4415, 5626, 1882), (-170,
    2465,
    -6970), (-5930, 4118, 1601)), 4, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0011 : BasePool := (.leaf ⟨((-5185, 5270, 170), (-3782,
    -3551,
    -5270), (-3674, -3782, 5185)), 1, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0012 : BasePool := (.node gPool3p78_pool78Part0010
    gPool3p78_pool78Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0013 : BasePool := (.node gPool3p78_pool78Part0009
    gPool3p78_pool78Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0014 : BasePool := (.node gPool3p78_pool78Part0006
    gPool3p78_pool78Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0015 : BasePool := (.leaf ⟨((6145, 1150,
    -3950), (3470, -5263, 3866), (-2210, -5066, -4913)), 1, 5, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0016 : BasePool := (.leaf ⟨((2785, 5782,
    -3674), (-5930, 49, -4418), (-3430, 4610, 4655)), 1, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0017 : BasePool := (.node gPool3p78_pool78Part0015
    gPool3p78_pool78Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0018 : BasePool := (.leaf ⟨((-2207, 2774,
    6490), (6326, 3793, 530), (-3130, 5710, -3505)), 3, 1, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0019 : BasePool := (.leaf ⟨((2015, -1286, -6998),
    (-6970, 1105, -2210), (1430, 7198, -911)), 4, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0020 : BasePool := (.node gPool3p78_pool78Part0018
    gPool3p78_pool78Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0021 : BasePool := (.node gPool3p78_pool78Part0017
    gPool3p78_pool78Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0022 : BasePool := (.leaf ⟨((1615, 1258,
    -7106), (-5270, -4769, -2042), (-4930, 5510, -145)), 1, 5, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0023 : BasePool := (.leaf ⟨((145, -1450,
    7250), (-7370, -607, 26), (590, -7226, -1457)), 4, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0024 : BasePool := (.node gPool3p78_pool78Part0022
    gPool3p78_pool78Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0025 : BasePool := (.leaf ⟨((-6257, -3730,
    -1274), (-350, -1855, 7150), (-3926, 6110, 1393)), 3, 3, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0026 : BasePool := (.leaf ⟨((145, -4894, 5542),
    (-6670, 2305, 2210), (-3190, -5042, -4369)), 3, 6, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0027 : BasePool := (.node gPool3p78_pool78Part0025
    gPool3p78_pool78Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0028 : BasePool := (.node gPool3p78_pool78Part0024
    gPool3p78_pool78Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0029 : BasePool := (.node gPool3p78_pool78Part0021
    gPool3p78_pool78Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0030 : BasePool := (.node gPool3p78_pool78Part0014
    gPool3p78_pool78Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0031 : BasePool := (.leaf ⟨((-145, 7366, -638), (-7030,
    -335, -2270), (-2290, 562, 7009)), 4, 6, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0032 : BasePool := (.leaf ⟨((-1327, -4186, -5950),
    (-3514,
    -4927, 4250), (-6370, 3590, -1105)), 1, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0033 : BasePool := (.node gPool3p78_pool78Part0031
    gPool3p78_pool78Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0034 : BasePool := (.leaf ⟨((3887, -5434, 3170), (5066,
    4913, 2210), (-3730, 1010, 6305)), 1, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0035 : BasePool := (.leaf ⟨((7135, 1930, -230), (-1546,
    5105, -5122), (-1178, 4990, 5329)), 1, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0036 : BasePool := (.node gPool3p78_pool78Part0034
    gPool3p78_pool78Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0037 : BasePool := (.node gPool3p78_pool78Part0033
    gPool3p78_pool78Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0038 : BasePool := (.leaf ⟨((5729, 1190, -4522), (1078,
    -7295, -554), (-4550, -230, -5825)), 1, 3, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0039 : BasePool := (.leaf ⟨((7295, 554, -1078), (230,
    5825,
    4550), (1190, -4522, 5729)), 1, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0040 : BasePool := (.node gPool3p78_pool78Part0038
    gPool3p78_pool78Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0041 : BasePool := (.leaf ⟨((4145, 782, 6074), (-3890,
    6001,
    1882), (-4730, -4250, 3775)), 1, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0042 : BasePool := (.leaf ⟨((-527, -7286, -1150), (986,
    1073, -7250), (7310, -670, 895)), 2, 1, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0043 : BasePool := (.node gPool3p78_pool78Part0041
    gPool3p78_pool78Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0044 : BasePool := (.node gPool3p78_pool78Part0040
    gPool3p78_pool78Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0045 : BasePool := (.node gPool3p78_pool78Part0037
    gPool3p78_pool78Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0046 : BasePool := (.leaf ⟨((5311, 670, 5102), (3298,
    5185,
    -4114), (-3950, 5230, 3425)), 2,
    3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0047 : BasePool := (.leaf ⟨((2975, 4022, 5446), (-4250,
    -3521, 4922), (5270, -5110, 895)), 2, 5, 18,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0048 : BasePool := (.node gPool3p78_pool78Part0046
    gPool3p78_pool78Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0049 : BasePool := (.leaf ⟨((-6815, 2254, 1778), (-2030,
    -545, -7090), (-2030, -7022, 1121)), 2, 6,
    8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0050 : BasePool := (.leaf ⟨((5713, 4130, -2234), (2030,
    -5345, -4690), (-4234, 3010, -5263)), 3, 3, 13,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0051 : BasePool := (.node gPool3p78_pool78Part0049
    gPool3p78_pool78Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0052 : BasePool := (.node gPool3p78_pool78Part0048
    gPool3p78_pool78Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0053 : BasePool := (.leaf ⟨((-6385, 3178, -1954), (-3130,
    -6671, -622), (-2030, 290, 7105)),
    3, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0054 : BasePool := (.leaf ⟨((-4415, -4642, -3694),
    (-1870,
    -3281, 6358), (-5630, 4730, 785)), 4, 6,
    10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0055 : BasePool := (.node gPool3p78_pool78Part0053
    gPool3p78_pool78Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0056 : BasePool := (.leaf ⟨((5185, -1462, 5066), (-2630,
    5441, 4262), (-4570, -4790, 3295)), 4,
    6, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0057 : BasePool := (.leaf ⟨((-6545, 1190, 3230), (470,
    7183,
    -1694), (-3410, -1294, -6433)), 4, 6,
    16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0058 : BasePool := (.node gPool3p78_pool78Part0056
    gPool3p78_pool78Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0059 : BasePool := (.node gPool3p78_pool78Part0055
    gPool3p78_pool78Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0060 : BasePool := (.node gPool3p78_pool78Part0052
    gPool3p78_pool78Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0061 : BasePool := (.node gPool3p78_pool78Part0045
    gPool3p78_pool78Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0062 : BasePool := (.node gPool3p78_pool78Part0030
    gPool3p78_pool78Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0063 : BasePool := (.leaf ⟨((3569, -670, -6442), (2942,
    -6385,
    2294), (-5770, -3670, -2815)), 1, 3, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0064 : BasePool := (.leaf ⟨((5615, 4802, -314), (4130,
    -4561,
    4102), (2470, -3290, -6145)), 2, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0065 : BasePool := (.node gPool3p78_pool78Part0063
    gPool3p78_pool78Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0066 : BasePool := (.leaf ⟨((-335, -7030, 2270), (2602,
    -2239, -6550), (6914, 502, 2575)), 4, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0067 : BasePool := (.leaf ⟨((-6385, 2182, -3026), (3670,
    4751,
    -4318), (670, -5230, -5185)), 4, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0068 : BasePool := (.node gPool3p78_pool78Part0066
    gPool3p78_pool78Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0069 : BasePool := (.node gPool3p78_pool78Part0065
    gPool3p78_pool78Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0070 : BasePool := (.leaf ⟨((2465, -4930, -4930),
    (6242, -769, 3890), (-3106, -5458, 3905)), 1, 1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0071 : BasePool := (.leaf ⟨((-1601, 1882, -6970),
    (5930, 4415, -170), (4118, -5626, -2465)), 2, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0072 : BasePool := (.node gPool3p78_pool78Part0070
    gPool3p78_pool78Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0073 : BasePool := (.leaf ⟨((1135, 1618, -7126),
    (-4270, 5999, 682), (5930, 4010, 1855)), 2, 5, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0074 : BasePool := (.leaf ⟨((-3535, -2078, 6154), (6370,
    -2479, 2822), (1270, 6650, 2975)), 4, 6, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0075 : BasePool := (.node gPool3p78_pool78Part0073
    gPool3p78_pool78Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0076 : BasePool := (.node gPool3p78_pool78Part0072
    gPool3p78_pool78Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0077 : BasePool := (.node gPool3p78_pool78Part0069
    gPool3p78_pool78Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0078 : BasePool := (.leaf ⟨((-799,
    -6818, -2750), (-5950, -1025, 4270), (-4318, 2674, -5375)), 4, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0079 : BasePool := (.leaf ⟨((5455,
    -622, 4954), (4990, 929, -5378), (-170, 7310, 1105)), 3, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0080 : BasePool := (.node gPool3p78_pool78Part0078
    gPool3p78_pool78Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0081 : BasePool := (.leaf ⟨((3103,
    -4054, -5350), (6554, 3103, 1450), (1450, -5350, 4895)), 4, 4, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0082 : BasePool := (.leaf ⟨((2575, 6778,
    1454), (-6550, 1871, 2878), (2270, -2290, 6655)), 2, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0083 : BasePool := (.node gPool3p78_pool78Part0081
    gPool3p78_pool78Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0084 : BasePool := (.node gPool3p78_pool78Part0080
    gPool3p78_pool78Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0085 : BasePool := (.leaf ⟨((3247, 4930, 4454), (1090,
    4495,
    -5770), (-6554, 3190, 1247)), 2, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0086 : BasePool := (.leaf ⟨((-1199,
    470, 7282), (-4618, 5665, -1126), (-5650, -4730, -625)), 3, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0087 : BasePool := (.node gPool3p78_pool78Part0085
    gPool3p78_pool78Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0088 : BasePool := (.leaf ⟨((-3185, 5474, 3818), (-6670,
    -2465, -2030), (-230, -4318, 5999)), 4, 6, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0089 : BasePool := (.leaf ⟨((-5375, 4318, 2674), (-2750,
    799, -6818), (-4270, -5950, 1025)), 1, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0090 : BasePool := (.node gPool3p78_pool78Part0088
    gPool3p78_pool78Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0091 : BasePool := (.node gPool3p78_pool78Part0087
    gPool3p78_pool78Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0092 : BasePool := (.node gPool3p78_pool78Part0084
    gPool3p78_pool78Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0093 : BasePool := (.node gPool3p78_pool78Part0077
    gPool3p78_pool78Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0094 : BasePool := (.leaf ⟨((6145, -2, 4114), (-2210,
    -6239,
    3298), (3470, -3970, -5185)),
    1, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0095 : BasePool := (.leaf ⟨((5185, -2822, -4454), (-4730,
    271, -5678), (2330, 6830, -1615)), 1, 6,
    1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0096 : BasePool := (.node gPool3p78_pool78Part0094
    gPool3p78_pool78Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0097 : BasePool := (.leaf ⟨((2015, -6358, 3194), (6970,
    2431, 442), (-1430, 2890, 6655)), 1, 6,
    2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0098 : BasePool := (.leaf ⟨((-145, 7250, -1450), (-2290,
    -1423, -6886), (-7030, 314, 2273)), 1, 6, 11,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0099 : BasePool := (.node gPool3p78_pool78Part0097
    gPool3p78_pool78Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0100 : BasePool := (.node gPool3p78_pool78Part0096
    gPool3p78_pool78Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0101 : BasePool := (.leaf ⟨((3311, -6398, 1670), (-5410,
    -3695, -3430), (3802, 314, -6335)),
    3, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0102 : BasePool := (.leaf ⟨((-5425, 442, 5006), (3850,
    -4369, 4558), (3230, 5950, 2975)), 3, 5, 2,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0103 : BasePool := (.node gPool3p78_pool78Part0101
    gPool3p78_pool78Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0104 : BasePool := (.leaf ⟨((5185, -4114, 3298), (3470,
    6145, 2210), (-3970, -2, 6239)), 3, 5, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0105 : BasePool := (.leaf ⟨((-7135, -974, 1682), (1870,
    -5185, 4930), (530, 5182, 5249)), 3, 6, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0106 : BasePool := (.node gPool3p78_pool78Part0104
    gPool3p78_pool78Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0107 : BasePool := (.node gPool3p78_pool78Part0103
    gPool3p78_pool78Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0108 : BasePool := (.node gPool3p78_pool78Part0100
    gPool3p78_pool78Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0109 : BasePool := (.leaf ⟨((-5249, -2410, -4618), (4118,
    2095, -5774), (3190, -6670,
    -145)), 4, 3, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0110 : BasePool := (.leaf ⟨((-7201, -782, -1490), (-1630,
    1615, 7030), (-418, 7174,
    -1745)), 4, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0111 : BasePool := (.node gPool3p78_pool78Part0109
    gPool3p78_pool78Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0112 : BasePool := (.leaf ⟨((4895, 526, 5518), (-4370,
    4895,
    3410), (-3410, -5518,
    3551)), 4, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0113 : BasePool := (.leaf ⟨((6145, 314, -4102), (2470,
    5615,
    4130), (3290, -4802, 4561)),
    4, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0114 : BasePool := (.node gPool3p78_pool78Part0112
    gPool3p78_pool78Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0115 : BasePool := (.node gPool3p78_pool78Part0111
    gPool3p78_pool78Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0116 : BasePool := (.leaf ⟨((-4159, -3562, 4970), (3430,
    -6335, -1670), (5062,
    1366, 5215)), 1, 1, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0117 : BasePool := (.leaf ⟨((-4255, -4510, -4030), (5630,
    -1153, -4654), (2210,
    -5746, 4097)), 1, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0118 : BasePool := (.node gPool3p78_pool78Part0116
    gPool3p78_pool78Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0119 : BasePool := (.leaf ⟨((-6287, -3890, -166), (-3470,
    5455, 3590),
    (-1766, 3130, -6463)), 2, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0120 : BasePool := (.leaf ⟨((-5777, 4510, 986), (3890,
    3905,
    4930), (2486,
    4370, -5423)), 2, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0121 : BasePool := (.node gPool3p78_pool78Part0119
    gPool3p78_pool78Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0122 : BasePool := (.node gPool3p78_pool78Part0118
    gPool3p78_pool78Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0123 : BasePool := (.node gPool3p78_pool78Part0115
    gPool3p78_pool78Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0124 : BasePool := (.node gPool3p78_pool78Part0108
    gPool3p78_pool78Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0125 : BasePool := (.node gPool3p78_pool78Part0093
    gPool3p78_pool78Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0126 : BasePool := (.node gPool3p78_pool78Part0062
    gPool3p78_pool78Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0127 : BasePool := (.leaf ⟨((1729,
    5590, -4522), (22, -4655, -5746), (-7190, 1330, -1105)), 2, 3, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0128 : BasePool := (.leaf ⟨((799, -782,
    7310), (6610, 3295, -370), (-3218, 6574, 1055)), 2, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0129 : BasePool := (.node gPool3p78_pool78Part0127
    gPool3p78_pool78Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0130 : BasePool := (.leaf ⟨((7055, 2210,
    -170), (-782, 1951, -7090), (-2074, 6782, 2095)), 2, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0131 : BasePool := (.leaf ⟨((-6385, -3598, -986),
    (2030, -1711, -6902), (3130, -6230, 2465)), 2, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0132 : BasePool := (.node gPool3p78_pool78Part0130
    gPool3p78_pool78Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0133 : BasePool := (.node gPool3p78_pool78Part0129
    gPool3p78_pool78Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0134 : BasePool := (.leaf ⟨((-145, 2290,
    -7030), (638, 7009, 2270), (7366, -562, -335)), 3, 1, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0135 : BasePool := (.leaf ⟨((-7057, 2050, -826),
    (-2030, -7105, -290), (-874, -50, 7343)), 3, 2, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0136 : BasePool := (.node gPool3p78_pool78Part0134
    gPool3p78_pool78Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0137 : BasePool := (.leaf ⟨((3857, 2650, 5726),
    (5510, 1855, -4570), (-3074, 6650, -1007)), 3, 2, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0138 : BasePool := (.leaf ⟨((4847, 2254, -5110),
    (-4046, -3247, -5270), (-3850, 6250, -895)), 3, 4, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0139 : BasePool := (.node gPool3p78_pool78Part0137
    gPool3p78_pool78Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0140 : BasePool := (.node gPool3p78_pool78Part0136
    gPool3p78_pool78Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0141 : BasePool := (.node gPool3p78_pool78Part0133
    gPool3p78_pool78Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0142 : BasePool := (.leaf ⟨((-3695, -5410, 3430), (1490,
    -4577, -5614), (6230, -2114, 3377)), 3, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0143 : BasePool := (.leaf ⟨((3151, 518, -6670), (-5110,
    4945, -2030), (4318, 5474, 2465)), 4, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0144 : BasePool := (.node gPool3p78_pool78Part0142
    gPool3p78_pool78Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0145 : BasePool := (.leaf ⟨((-6385, 3130, -2030), (-3178,
    -6671, -290), (-1954, 622, 7105)), 4, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0146 : BasePool := (.leaf ⟨((-1519, -6758, 2590), (4250,
    -2975, -5270), (5858, 406, 4495)), 4, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0147 : BasePool := (.node gPool3p78_pool78Part0145
    gPool3p78_pool78Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0148 : BasePool := (.node gPool3p78_pool78Part0144
    gPool3p78_pool78Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0149 : BasePool := (.leaf ⟨((-5423, -3886, -3190), (2686,
    1727, -6670), (4250, -6050, 145)), 4, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0150 : BasePool := (.leaf ⟨((-6895, -2642, 406), (-1310,
    4319, 5858), (-2330, 5390, -4495)), 4, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0151 : BasePool := (.node gPool3p78_pool78Part0149
    gPool3p78_pool78Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0152 : BasePool := (.leaf ⟨((7009, 1462, -1850), (2330,
    -5185, 4730), (-362, -5066, -5375)), 1, 1, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0153 : BasePool := (.leaf ⟨((-5089, 5198, -1330), (-5230,
    -5215, -370), (-1198, 686, 7265)), 1, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0154 : BasePool := (.node gPool3p78_pool78Part0152
    gPool3p78_pool78Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0155 : BasePool := (.node gPool3p78_pool78Part0151
    gPool3p78_pool78Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0156 : BasePool := (.node gPool3p78_pool78Part0148
    gPool3p78_pool78Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0157 : BasePool := (.node gPool3p78_pool78Part0141
    gPool3p78_pool78Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0158 : BasePool := (.leaf ⟨((-3089, 530, 6698), (-6302,
    -2785, -2686), (2330, -6830,
    1615)), 4, 2, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0159 : BasePool := (.leaf ⟨((4577, 3250, -4814), (-5150,
    5105, -1450), (2686, 4250, 5423)),
    4, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0160 : BasePool := (.node gPool3p78_pool78Part0158
    gPool3p78_pool78Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0161 : BasePool := (.leaf ⟨((799, 4130, -6082), (4318,
    -5215, -2974), (-5950, -3230,
    -2975)), 4, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0162 : BasePool := (.leaf ⟨((4031, 5510, -2842), (-5642,
    1855, -4406), (-2570, 4570,
    5215)), 1, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0163 : BasePool := (.node gPool3p78_pool78Part0161
    gPool3p78_pool78Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0164 : BasePool := (.node gPool3p78_pool78Part0160
    gPool3p78_pool78Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0165 : BasePool := (.leaf ⟨((-175, 3230, -6650), (1406,
    6545, 3142),
    (7258, -1190, -769)), 2, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0166 : BasePool := (.leaf ⟨((-4097, -170, 6154), (5930,
    -2095, 3890), (1654,
    7090, 1297)), 1, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0167 : BasePool := (.node gPool3p78_pool78Part0165
    gPool3p78_pool78Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0168 : BasePool := (.leaf ⟨((5599, -1190, 4682), (-2918,
    -6545, 1826),
    (3850, -3230, -5425)), 2, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0169 : BasePool := (.leaf ⟨((929, -7078, -1930), (-4390,
    -2095, 5570),
    (-5878, 446, -4465)), 1, 1, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0170 : BasePool := (.node gPool3p78_pool78Part0168
    gPool3p78_pool78Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0171 : BasePool := (.node gPool3p78_pool78Part0167
    gPool3p78_pool78Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0172 : BasePool := (.node gPool3p78_pool78Part0164
    gPool3p78_pool78Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0173 : BasePool := (.leaf ⟨((3103, 4054, 5350),
    (-6554, 3103, 1450), (-1450, -5350, 4895)), 1, 1, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0174 : BasePool := (.leaf ⟨((1855, 1870, 6910), (1666,
    -7055, 1462), (6962, 1190, -2191)), 1, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0175 : BasePool := (.node gPool3p78_pool78Part0173
    gPool3p78_pool78Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0176 : BasePool := (.leaf ⟨((-1, 7310, 1118), (-1118,
    1105, -7226), (-7310, -170, 1105)), 1, 3, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0177 : BasePool := (.leaf ⟨((-175, -6574, -3382), (-3230,
    -2975, 5950), (-6650, 1618, -2801)), 1, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0178 : BasePool := (.node gPool3p78_pool78Part0176
    gPool3p78_pool78Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0179 : BasePool := (.node gPool3p78_pool78Part0175
    gPool3p78_pool78Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0180 : BasePool := (.leaf ⟨((3905, -6202,
    986), (-1610, -2111, -6902), (6070, 3430, -2465)), 1, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0181 : BasePool := (.leaf ⟨((-3695, 3430, 5410),
    (6230, 3377, 2114), (-1490, 5614, -4577)), 1, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0182 : BasePool := (.node gPool3p78_pool78Part0180
    gPool3p78_pool78Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0183 : BasePool := (.leaf ⟨((-5345, -4886,
    1498), (4970, -4465, 3170), (-1190, 3298, 6511)), 1, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0184 : BasePool := (.leaf ⟨((6335, 2030, -3230),
    (1742, 4031, 5950), (3394, -5858, 2975)), 2, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0185 : BasePool := (.node gPool3p78_pool78Part0183
    gPool3p78_pool78Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0186 : BasePool := (.node gPool3p78_pool78Part0182
    gPool3p78_pool78Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0187 : BasePool := (.node gPool3p78_pool78Part0179
    gPool3p78_pool78Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0188 : BasePool := (.node gPool3p78_pool78Part0172
    gPool3p78_pool78Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0189 : BasePool := (.node gPool3p78_pool78Part0157
    gPool3p78_pool78Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0190 : BasePool := (.leaf ⟨((7055, 890, -2030), (1190,
    4193,
    5974), (1870, -6026, 3857)), 2, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0191 : BasePool := (.leaf ⟨((-3505, -6082, 2326), (5710,
    -1601, 4418), (-3130, 3890, 5455)), 2, 6, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0192 : BasePool := (.node gPool3p78_pool78Part0190
    gPool3p78_pool78Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0193 : BasePool := (.leaf ⟨((-5329, 5122, 230), (-4990,
    -5105, -1930), (-1178, -1546, 7135)), 3, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0194 : BasePool := (.leaf ⟨((-5599, -2918, -3850), (1190,
    -6545, 3230), (-4682, 1826, 5425)), 3, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0195 : BasePool := (.node gPool3p78_pool78Part0193
    gPool3p78_pool78Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0196 : BasePool := (.node gPool3p78_pool78Part0192
    gPool3p78_pool78Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0197 : BasePool := (.leaf ⟨((2975, 6562, -1666), (-5650,
    3409, 3338), (3730, -70, 6385)), 3, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0198 : BasePool := (.leaf ⟨((-161, 6902, -2650), (3130,
    2465, 6230), (6698, -986, -2975)), 4, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0199 : BasePool := (.node gPool3p78_pool78Part0197
    gPool3p78_pool78Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0200 : BasePool := (.leaf ⟨((-895, -7310, 670), (-7282,
    799,
    -1010), (926, -782, -7295)), 4, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0201 : BasePool := (.leaf ⟨((-3247, -4046, -5270), (6446,
    -497, -3590), (1610, -6170, 3745)), 4, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0202 : BasePool := (.node gPool3p78_pool78Part0200
    gPool3p78_pool78Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0203 : BasePool := (.node gPool3p78_pool78Part0199
    gPool3p78_pool78Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0204 : BasePool := (.node gPool3p78_pool78Part0196
    gPool3p78_pool78Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0205 : BasePool := (.leaf ⟨((4561, 2198, 5390), (1190,
    -7055, 1870), (5698, -286, -4705)), 4, 1,
    12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0206 : BasePool := (.leaf ⟨((-2273, -6610, 2414), (-1310,
    -2095, -6970), (6914, -2570, -527)), 4, 3, 4,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0207 : BasePool := (.node gPool3p78_pool78Part0205
    gPool3p78_pool78Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0208 : BasePool := (.leaf ⟨((2255, -6554, 2578), (6970,
    2465, 170), (-1010, 2378, 6929)), 4, 5, 9,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0209 : BasePool := (.leaf ⟨((-6305, -3046, 2378), (-3670,
    3295, -5510), (1210, -5878, -4321)), 4, 6, 16,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0210 : BasePool := (.node gPool3p78_pool78Part0208
    gPool3p78_pool78Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0211 : BasePool := (.node gPool3p78_pool78Part0207
    gPool3p78_pool78Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0212 : BasePool := (.leaf ⟨((-7055, 1930, 1090), (-2074,
    -4465, -5518), (-782, -5570, 4801)),
    1, 3, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0213 : BasePool := (.leaf ⟨((-929, -5378, -4990), (-7310,
    1105, 170), (622, 4954, -5455)), 2, 4,
    14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0214 : BasePool := (.node gPool3p78_pool78Part0212
    gPool3p78_pool78Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0215 : BasePool := (.leaf ⟨((3983, 1406, 6070), (94,
    -7217,
    1610), (6230, -790, -3905)), 2, 4,
    14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0216 : BasePool := (.leaf ⟨((-6335, -3430, -1670), (3562,
    -4159, -4970), (1366, -5062, 5215)), 3, 1, 6,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0217 : BasePool := (.node gPool3p78_pool78Part0215
    gPool3p78_pool78Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0218 : BasePool := (.node gPool3p78_pool78Part0214
    gPool3p78_pool78Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0219 : BasePool := (.node gPool3p78_pool78Part0211
    gPool3p78_pool78Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0220 : BasePool := (.node gPool3p78_pool78Part0204
    gPool3p78_pool78Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0221 : BasePool := (.leaf ⟨((-3695, 1490, -6230), (-1778,
    6671, 2650), (6154,
    2822, -2975)), 3, 1, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0222 : BasePool := (.leaf ⟨((4465, -4970, -3170), (4886,
    5345, -1498), (3298,
    -1190, 6511)), 1, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0223 : BasePool := (.node gPool3p78_pool78Part0221
    gPool3p78_pool78Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0224 : BasePool := (.leaf ⟨((-4369, 5930, -658), (-442,
    -1135, -7294),
    (-5950, -4270, 1025)), 1, 3, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0225 : BasePool := (.leaf ⟨((4705, 5434, 1738), (-4730,
    4975, -2750),
    (-3190, 638, 6641)), 1, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0226 : BasePool := (.node gPool3p78_pool78Part0224
    gPool3p78_pool78Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0227 : BasePool := (.node gPool3p78_pool78Part0223
    gPool3p78_pool78Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0228 : BasePool := (.leaf ⟨((833, 4994, -5390), (7106,
    833,
    1870), (1870, -5390, -4705)), 2, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0229 : BasePool := (.leaf ⟨((-3103, 5746, 3470), (754,
    4097,
    -6110),
    (-6670, -2210, -2305)), 3, 1, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0230 : BasePool := (.node gPool3p78_pool78Part0228
    gPool3p78_pool78Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0231 : BasePool := (.leaf ⟨((-7105, -290, 2030), (50,
    -7343,
    -874),
    (2050, -826, 7057)), 3, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0232 : BasePool := (.leaf ⟨((-5215, 3230, -4130), (2974,
    -2975, -6082),
    (-4318, -5950, 799)), 2, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0233 : BasePool := (.node gPool3p78_pool78Part0231
    gPool3p78_pool78Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0234 : BasePool := (.node gPool3p78_pool78Part0230
    gPool3p78_pool78Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0235 : BasePool := (.node gPool3p78_pool78Part0227
    gPool3p78_pool78Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0236 : BasePool := (.leaf ⟨((-3505, -6490, -530),
    (3130, -2207, 6326), (-5710, 2774, 3793)), 2, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0237 : BasePool := (.leaf ⟨((-3551, -5270, -3782),
    (-3782, 5185, -3674), (5270, 170, -5185)), 1, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0238 : BasePool := (.node gPool3p78_pool78Part0236
    gPool3p78_pool78Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0239 : BasePool := (.leaf ⟨((4495, -3190, 4930),
    (5098, -961, -5270), (2914, 6602, 1615)), 3, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0240 : BasePool := (.leaf ⟨((-3023, -4730, -4814), (5350,
    -4895, 1450), (-4114, -2890, 5423)), 1, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0241 : BasePool := (.node gPool3p78_pool78Part0239
    gPool3p78_pool78Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0242 : BasePool := (.node gPool3p78_pool78Part0238
    gPool3p78_pool78Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0243 : BasePool := (.leaf ⟨((4367, 1430,
    -5794), (3670, -6305, 1210), (-4706, -3590, -4433)), 1, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0244 : BasePool := (.leaf ⟨((-3247, 6050,
    -2746), (4930, 145, -5510), (-4454, -4250, -4097)), 1, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0245 : BasePool := (.node gPool3p78_pool78Part0243
    gPool3p78_pool78Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0246 : BasePool := (.leaf ⟨((-4321,
    5930, -922), (-2378, -2735, -6446), (-5510, -3470, 3505)), 1, 3, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0247 : BasePool := (.leaf ⟨((1615,
    -5270, 4930), (-4646, -4625, -3422), (5522, -2350, -4321)), 1, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0248 : BasePool := (.node gPool3p78_pool78Part0246
    gPool3p78_pool78Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0249 : BasePool := (.node gPool3p78_pool78Part0245
    gPool3p78_pool78Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0250 : BasePool := (.node gPool3p78_pool78Part0242
    gPool3p78_pool78Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0251 : BasePool := (.node gPool3p78_pool78Part0235
    gPool3p78_pool78Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0252 : BasePool := (.node gPool3p78_pool78Part0220
    gPool3p78_pool78Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0253 : BasePool := (.node gPool3p78_pool78Part0189
    gPool3p78_pool78Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0254 : BasePool := (.node gPool3p78_pool78Part0126
    gPool3p78_pool78Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0255 : BasePool := (.leaf ⟨((-4369, -3190, 5042), (-5542,
    -145, -4894), (2210,
    -6670, -2305)), 1, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0256 : BasePool := (.leaf ⟨((145, 7030, 2290), (-1450,
    2273,
    -6886), (-7250, -314,
    1423)), 1, 5, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0257 : BasePool := (.node gPool3p78_pool78Part0255
    gPool3p78_pool78Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0258 : BasePool := (.leaf ⟨((2465, -3106, 6242), (-4930,
    3905, 3890), (-4930,
    -5458, -769)), 1, 5, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0259 : BasePool := (.leaf ⟨((-1727, -6050, -3886),
    (-6670,
    -145, 3190), (-2686,
    4250, -5423)), 2, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0260 : BasePool := (.node gPool3p78_pool78Part0258
    gPool3p78_pool78Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0261 : BasePool := (.node gPool3p78_pool78Part0257
    gPool3p78_pool78Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0262 : BasePool := (.leaf ⟨((6145, 4114, 2), (3470,
    -5185,
    3970),
    (2210, -3298, -6239)), 2, 5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0263 : BasePool := (.leaf ⟨((-5185, -2330, 4730), (4454,
    1615, 5678),
    (-2822, 6830, 271)), 3, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0264 : BasePool := (.node gPool3p78_pool78Part0262
    gPool3p78_pool78Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0265 : BasePool := (.leaf ⟨((-6815, -2254, -1778), (2030,
    -545,
    -7090), (2030, -7022, 1121)), 3, 6, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0266 : BasePool := (.leaf ⟨((-4255, 5458, 2606), (-2210,
    -4369,
    5542), (5630, 2410, 4145)), 3, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0267 : BasePool := (.node gPool3p78_pool78Part0265
    gPool3p78_pool78Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0268 : BasePool := (.node gPool3p78_pool78Part0264
    gPool3p78_pool78Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0269 : BasePool := (.node gPool3p78_pool78Part0261
    gPool3p78_pool78Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0270 : BasePool := (.leaf ⟨((6545, 2422,
    -2446), (2890, -6721, 1078), (-1870, -1910, -6895)), 3, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0271 : BasePool := (.leaf ⟨((961, -3190,
    6602), (5098, -4495, -2914), (5270, 4930, 1615)), 4, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0272 : BasePool := (.node gPool3p78_pool78Part0270
    gPool3p78_pool78Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0273 : BasePool := (.leaf ⟨((-1183, -290,
    7294), (2050, -7105, 50), (7006, 2030, 1217)), 4, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0274 : BasePool := (.leaf ⟨((5423, 1450, -4814),
    (2890, 4895, 4730), (4114, -5350, 3023)), 4, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0275 : BasePool := (.node gPool3p78_pool78Part0273
    gPool3p78_pool78Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0276 : BasePool := (.node gPool3p78_pool78Part0272
    gPool3p78_pool78Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0277 : BasePool := (.leaf ⟨((4415, 3382,
    -4874), (-170, -6001, -4318), (-5930, 2690, -3505)), 4, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0278 : BasePool := (.leaf ⟨((-1615, -7030,
    1630), (7174, -1745, -418), (782, 1490, 7201)), 2, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0279 : BasePool := (.node gPool3p78_pool78Part0277
    gPool3p78_pool78Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0280 : BasePool := (.leaf ⟨((-2465, 2030,
    6670), (-4046, 5345, -3122), (-5678, -4690, -671)), 3, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0281 : BasePool := (.leaf ⟨((-6049, -182,
    -4250), (3590, 3745, -5270), (2282, -6374, -2975)), 4, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0282 : BasePool := (.node gPool3p78_pool78Part0280
    gPool3p78_pool78Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0283 : BasePool := (.node gPool3p78_pool78Part0279
    gPool3p78_pool78Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0284 : BasePool := (.node gPool3p78_pool78Part0276
    gPool3p78_pool78Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0285 : BasePool := (.node gPool3p78_pool78Part0269
    gPool3p78_pool78Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0286 : BasePool := (.leaf ⟨((-2095, 1822, 6854), (3890,
    6271, -478), (-5930, 3470, -2735)), 3, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0287 : BasePool := (.leaf ⟨((-4655, 1330, -5590), (-5746,
    -1105, 4522), (-22, 7190, 1729)), 2, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0288 : BasePool := (.node gPool3p78_pool78Part0286
    gPool3p78_pool78Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0289 : BasePool := (.leaf ⟨((-5215, 3230, -4130), (4978,
    4879, -2470), (1646, -4522, -5615)), 2, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0290 : BasePool := (.leaf ⟨((4145, -5950, 1450), (5410,
    2737, -4234), (2870, 3434, 5887)), 2, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0291 : BasePool := (.node gPool3p78_pool78Part0289
    gPool3p78_pool78Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0292 : BasePool := (.node gPool3p78_pool78Part0288
    gPool3p78_pool78Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0293 : BasePool := (.leaf ⟨((6655, -2834, 1538), (3170,
    5105, -4310), (590, 4538, 5809)), 2, 5, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0294 : BasePool := (.leaf ⟨((4895, 526, -5518), (-4370,
    4895, -3410), (3410, 5518, 3551)), 3, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0295 : BasePool := (.node gPool3p78_pool78Part0293
    gPool3p78_pool78Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0296 : BasePool := (.leaf ⟨((6655, 1538, -2834), (590,
    5809,
    4538), (3170, -4310, 5105)), 3, 6, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0297 : BasePool := (.leaf ⟨((4321,
    -5522, 2350), (-4930, -1615, 5270), (-3422, -4646, -4625)), 1, 1, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0298 : BasePool := (.node gPool3p78_pool78Part0296
    gPool3p78_pool78Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0299 : BasePool := (.node gPool3p78_pool78Part0295
    gPool3p78_pool78Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0300 : BasePool := (.node gPool3p78_pool78Part0292
    gPool3p78_pool78Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0301 : BasePool := (.leaf ⟨((4369, 2410, -5458), (5542,
    -4145, 2606), (-2210, -5630, -4255)), 2, 2, 17,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0302 : BasePool := (.leaf ⟨((-3857, 5510, -3074), (-5590,
    -4655, -1330), (-2926, 1630, 6593)), 3, 3, 11,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0303 : BasePool := (.node gPool3p78_pool78Part0301
    gPool3p78_pool78Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0304 : BasePool := (.leaf ⟨((-145, -7366, 638), (7030,
    -335,
    -2270), (2290, 562, 7009)), 1, 6, 10,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0305 : BasePool := (.leaf ⟨((-3647, -5950, 2446), (5230,
    -1105, 5110), (-3746, 4250, 4753)), 3, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0306 : BasePool := (.node gPool3p78_pool78Part0304
    gPool3p78_pool78Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0307 : BasePool := (.node gPool3p78_pool78Part0303
    gPool3p78_pool78Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0308 : BasePool := (.leaf ⟨((-3745, 6370, -290), (2414,
    1105, -6902), (-5902, -3590, -2639)), 4, 3,
    12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0309 : BasePool := (.leaf ⟨((3905, -3890, 4930), (-4510,
    -5777, -986), (4370, -2486, -5423)), 4, 5, 1,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0310 : BasePool := (.node gPool3p78_pool78Part0308
    gPool3p78_pool78Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0311 : BasePool := (.leaf ⟨((3505, -1406, -6358), (-530,
    7135, -1870), (6490, 1342, 3281)), 2, 5, 1,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0312 : BasePool := (.leaf ⟨((-7327, 170, 986), (-950,
    1105,
    -7250), (-314, -7310, -1073)), 1, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0313 : BasePool := (.node gPool3p78_pool78Part0311
    gPool3p78_pool78Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0314 : BasePool := (.node gPool3p78_pool78Part0310
    gPool3p78_pool78Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0315 : BasePool := (.node gPool3p78_pool78Part0307
    gPool3p78_pool78Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0316 : BasePool := (.node gPool3p78_pool78Part0300
    gPool3p78_pool78Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0317 : BasePool := (.node gPool3p78_pool78Part0285
    gPool3p78_pool78Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0318 : BasePool := (.leaf ⟨((-1615, -5962, -4066),
    (-6970,
    209, 2462), (-1870,
    4370, -5665)), 1, 5, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0319 : BasePool := (.leaf ⟨((-2975, 2974, 6082), (3230,
    -5215, 4130), (5950, 4318,
    799)), 1, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0320 : BasePool := (.node gPool3p78_pool78Part0318
    gPool3p78_pool78Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0321 : BasePool := (.leaf ⟨((-175, 6650, -3230), (7258,
    769,
    1190), (1406, -3142,
    -6545)), 2, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0322 : BasePool := (.leaf ⟨((3247, -4454, -4930), (2746,
    -4097, 5510), (-6050, -4250,
    -145)), 2, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0323 : BasePool := (.node gPool3p78_pool78Part0321
    gPool3p78_pool78Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0324 : BasePool := (.node gPool3p78_pool78Part0320
    gPool3p78_pool78Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0325 : BasePool := (.leaf ⟨((-6001, 4118, -1310), (170,
    2465, 6970), (4318,
    5626, -2095)), 2, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0326 : BasePool := (.leaf ⟨((1121, -1778, -7090), (2030,
    -6815, 2030), (-7022,
    -2254, -545)), 3, 4, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0327 : BasePool := (.node gPool3p78_pool78Part0325
    gPool3p78_pool78Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0328 : BasePool := (.leaf ⟨((2431, -6358, 2890), (-4250,
    -3775, -4730),
    (5542, -106, -4895)), 3, 4, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0329 : BasePool := (.leaf ⟨((-2095, -3746, -6022), (5230,
    3425, -3950),
    (4790, -5378, 1679)), 3, 6, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0330 : BasePool := (.node gPool3p78_pool78Part0328
    gPool3p78_pool78Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0331 : BasePool := (.node gPool3p78_pool78Part0327
    gPool3p78_pool78Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0332 : BasePool := (.node gPool3p78_pool78Part0324
    gPool3p78_pool78Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0333 : BasePool := (.leaf ⟨((-5215, 5062, -1366),
    (-4970, -4159, 3562), (1670, 3430, 6335)), 3, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0334 : BasePool := (.leaf ⟨((2465, 3106, 6242), (4930,
    3905, -3890), (-4930, 5458, -769)), 3, 6, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0335 : BasePool := (.node gPool3p78_pool78Part0333
    gPool3p78_pool78Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0336 : BasePool := (.leaf ⟨((-2639, -5902, 3590),
    (-290, -3745, -6370), (6902, -2414, 1105)), 4, 1, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0337 : BasePool := (.leaf ⟨((4927, 3470, 4286), (-2690,
    -3505, 5930), (4814, -5510, -1073)), 4, 2, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0338 : BasePool := (.node gPool3p78_pool78Part0336
    gPool3p78_pool78Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0339 : BasePool := (.node gPool3p78_pool78Part0335
    gPool3p78_pool78Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0340 : BasePool := (.leaf ⟨((-3023, 4730,
    4814), (-5350, -4895, 1450), (4114, -2890, 5423)), 4, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0341 : BasePool := (.leaf ⟨((-4063, 1330, 6034),
    (-5950, 1105, -4250), (-1666, -7190, 463)), 4, 3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0342 : BasePool := (.node gPool3p78_pool78Part0340
    gPool3p78_pool78Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0343 : BasePool := (.leaf ⟨((4415, -4874,
    3382), (-5930, -3505, 2690), (-170, -4318, -6001)), 4, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0344 : BasePool := (.leaf ⟨((5665, 3214, 3502),
    (-4370, 5665, 1870), (-1870, -3502, 6239)), 1, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0345 : BasePool := (.node gPool3p78_pool78Part0343
    gPool3p78_pool78Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0346 : BasePool := (.node gPool3p78_pool78Part0342
    gPool3p78_pool78Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0347 : BasePool := (.node gPool3p78_pool78Part0339
    gPool3p78_pool78Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0348 : BasePool := (.node gPool3p78_pool78Part0332
    gPool3p78_pool78Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0349 : BasePool := (.leaf ⟨((145, 1450, -7250), (7370,
    -607,
    26), (-590, -7226, -1457)), 1, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0350 : BasePool := (.leaf ⟨((-3263, -1066, -6550), (6634,
    -337, -3250), (170, -7310, 1105)), 4, 4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0351 : BasePool := (.node gPool3p78_pool78Part0349
    gPool3p78_pool78Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0352 : BasePool := (.leaf ⟨((4415, 4874, 3382), (5930,
    -3505, -2690), (-170, 4318, -6001)), 2, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0353 : BasePool := (.leaf ⟨((7295, 670, 1010), (-926,
    -895,
    7282), (782, -7310, -799)), 3, 2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0354 : BasePool := (.node gPool3p78_pool78Part0352
    gPool3p78_pool78Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0355 : BasePool := (.node gPool3p78_pool78Part0351
    gPool3p78_pool78Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0356 : BasePool := (.leaf ⟨((-4913, 5270, 1666), (3430,
    4655, -4610), (-4334, -2290, -5537)), 3, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0357 : BasePool := (.leaf ⟨((5999, -1618, 4010), (-4270,
    -1135, 5930), (-682, -7126, -1855)), 1, 1, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0358 : BasePool := (.node gPool3p78_pool78Part0356
    gPool3p78_pool78Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0359 : BasePool := (.leaf ⟨((4097, 5846, -1930), (6154,
    -3953, 1090), (-170, -2210, -7055)), 1, 1, 17,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0360 : BasePool := (.leaf ⟨((4561, -5390, -2198), (-5698,
    -4705, -286), (-1190, 1870, -7055)), 1, 3, 10,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0361 : BasePool := (.node gPool3p78_pool78Part0359
    gPool3p78_pool78Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0362 : BasePool := (.node gPool3p78_pool78Part0358
    gPool3p78_pool78Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0363 : BasePool := (.node gPool3p78_pool78Part0355
    gPool3p78_pool78Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0364 : BasePool := (.leaf ⟨((-2849, 6790, 682), (-6182,
    -2255, -3374), (-2890, -1870,
    6545)), 1, 3, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0365 : BasePool := (.leaf ⟨((-3841, -5830, 2438), (2438,
    1265, 6866), (-5830, 4370,
    1265)), 1, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0366 : BasePool := (.node gPool3p78_pool78Part0364
    gPool3p78_pool78Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0367 : BasePool := (.leaf ⟨((-5809, 3962, -2290), (-4570,
    -5215, 2570), (-238,
    3434, 6545)), 1, 4, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0368 : BasePool := (.leaf ⟨((1937, -1534, 6970), (2834,
    -6463, -2210), (6550, 3250,
    -1105)), 2, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0369 : BasePool := (.node gPool3p78_pool78Part0367
    gPool3p78_pool78Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0370 : BasePool := (.node gPool3p78_pool78Part0366
    gPool3p78_pool78Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0371 : BasePool := (.leaf ⟨((-2479, 2078, -6650), (-6370,
    -3535, 1270),
    (-2822, 6154, 2975)), 2, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0372 : BasePool := (.leaf ⟨((2737, -6530, -2134), (-5950,
    -1105, -4250),
    (3434, 3290, -5663)), 2, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0373 : BasePool := (.node gPool3p78_pool78Part0371
    gPool3p78_pool78Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0374 : BasePool := (.leaf ⟨((-1327, -6986, 2030), (-4886,
    -673,
    -5510), (5390, -2330, -4495)), 3, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0375 : BasePool := (.leaf ⟨((-2639, 4970, 4798), (1798,
    -4465,
    5614), (6670, 3170, 385)), 3, 2, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0376 : BasePool := (.node gPool3p78_pool78Part0374
    gPool3p78_pool78Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0377 : BasePool := (.node gPool3p78_pool78Part0373
    gPool3p78_pool78Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0378 : BasePool := (.node gPool3p78_pool78Part0370
    gPool3p78_pool78Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0379 : BasePool := (.node gPool3p78_pool78Part0363
    gPool3p78_pool78Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0380 : BasePool := (.node gPool3p78_pool78Part0348
    gPool3p78_pool78Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0381 : BasePool := (.node gPool3p78_pool78Part0317
    gPool3p78_pool78Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0382 : BasePool := (.leaf ⟨((799, 7310, -782), (-3218,
    1055,
    6574), (6610, -370, 3295)), 3, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0383 : BasePool := (.leaf ⟨((-1457, 26, -7250), (-7226,
    -607, 1450), (-590, 7370, 145)), 3, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0384 : BasePool := (.node gPool3p78_pool78Part0382
    gPool3p78_pool78Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0385 : BasePool := (.leaf ⟨((-5759, 3590, -2938), (-3862,
    -6305, -134), (-2570, 1430, 6785)), 4, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0386 : BasePool := (.leaf ⟨((-4097, -6154, 170), (5846,
    -3953, -2210), (1930, -1090, 7055)), 4, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0387 : BasePool := (.node gPool3p78_pool78Part0385
    gPool3p78_pool78Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0388 : BasePool := (.node gPool3p78_pool78Part0384
    gPool3p78_pool78Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0389 : BasePool := (.leaf ⟨((4945, -5110, 2030), (518,
    3151,
    6670), (-5474, -4318, 2465)), 4, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0390 : BasePool := (.leaf ⟨((-6767, -670, -2906), (1010,
    -7295, -670), (-2806, -1010, 6767)), 3, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0391 : BasePool := (.node gPool3p78_pool78Part0389
    gPool3p78_pool78Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0392 : BasePool := (.leaf ⟨((2785, -6830, -530), (-6802,
    -2689, -1090), (814, 898, -7295)), 1, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0393 : BasePool := (.leaf ⟨((5903, 3746, -2410), (-754,
    -3103, -6670), (-4390, 5570, -2095)), 1, 4, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0394 : BasePool := (.node gPool3p78_pool78Part0392
    gPool3p78_pool78Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0395 : BasePool := (.node gPool3p78_pool78Part0391
    gPool3p78_pool78Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0396 : BasePool := (.node gPool3p78_pool78Part0388
    gPool3p78_pool78Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0397 : BasePool := (.leaf ⟨((-1711, 3290, 6398), (6902,
    -1105, 2414), (2030, 6530, -2815)),
    1, 3, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0398 : BasePool := (.leaf ⟨((-2191, -1190, 6962), (1462,
    7055, 1666), (-6910, 1870, -1855)), 3, 2,
    2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0399 : BasePool := (.node gPool3p78_pool78Part0397
    gPool3p78_pool78Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0400 : BasePool := (.leaf ⟨((2737, 6530, 2134), (5950,
    -1105, -4250), (-3434, 3290, -5663)), 3,
    3, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0401 : BasePool := (.leaf ⟨((833, -4994, 5390), (-7106,
    833,
    1870), (-1870, -5390, -4705)), 3, 4, 17,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0402 : BasePool := (.node gPool3p78_pool78Part0400
    gPool3p78_pool78Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0403 : BasePool := (.node gPool3p78_pool78Part0399
    gPool3p78_pool78Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0404 : BasePool := (.leaf ⟨((7009, -1850, 1462), (362,
    5375,
    5066), (-2330, -4730, 5185)), 1,
    2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0405 : BasePool := (.leaf ⟨((961, 3190, -6602), (-5098,
    -4495, -2914), (-5270, 4930, 1615)), 1, 2, 8,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0406 : BasePool := (.node gPool3p78_pool78Part0404
    gPool3p78_pool78Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0407 : BasePool := (.leaf ⟨((-1903, -5150, 4954), (4370,
    -4895, -3410), (5654, 2050, 4303)), 4, 3,
    12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0408 : BasePool := (.leaf ⟨((4145, 3890, 4730), (-6050,
    3487, 2434), (-950, -5234, 5137)), 1, 6, 11,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0409 : BasePool := (.node gPool3p78_pool78Part0407
    gPool3p78_pool78Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0410 : BasePool := (.node gPool3p78_pool78Part0406
    gPool3p78_pool78Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0411 : BasePool := (.node gPool3p78_pool78Part0403
    gPool3p78_pool78Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0412 : BasePool := (.node gPool3p78_pool78Part0396
    gPool3p78_pool78Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0413 : BasePool := (.leaf ⟨((769, 4930, 5458), (-6242,
    -2465, 3106), (3890,
    -4930, 3905)), 1, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0414 : BasePool := (.leaf ⟨((4753, 5110, 2446), (-4250,
    1105, 5950), (3746, -5230,
    3647)), 1, 3, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0415 : BasePool := (.node gPool3p78_pool78Part0413
    gPool3p78_pool78Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0416 : BasePool := (.leaf ⟨((-5185, 4730, 2330), (-2822,
    271, -6830), (-4454,
    -5678, 1615)), 1, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0417 : BasePool := (.leaf ⟨((5105, -5350, 50), (1930,
    1777,
    -6914), (4990, 4786,
    2623)), 1, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0418 : BasePool := (.node gPool3p78_pool78Part0416
    gPool3p78_pool78Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0419 : BasePool := (.node gPool3p78_pool78Part0415
    gPool3p78_pool78Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0420 : BasePool := (.leaf ⟨((2015, -5326, 4718), (6370,
    3535, 1270),
    (-3170, 3718, 5551)), 1, 6, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0421 : BasePool := (.leaf ⟨((-6335, 3430, -1670), (-3562,
    -4159, 4970),
    (1366, 5062, 5215)), 1, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0422 : BasePool := (.node gPool3p78_pool78Part0420
    gPool3p78_pool78Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0423 : BasePool := (.leaf ⟨((3247, 6250, 2254), (5270,
    -895,
    -5110),
    (-4046, 3850, -4847)), 1, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0424 : BasePool := (.leaf ⟨((4895, 1450, -5350), (5350,
    -3103, 4054),
    (-1450, -6554, -3103)), 3, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0425 : BasePool := (.node gPool3p78_pool78Part0423
    gPool3p78_pool78Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0426 : BasePool := (.node gPool3p78_pool78Part0422
    gPool3p78_pool78Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0427 : BasePool := (.node gPool3p78_pool78Part0419
    gPool3p78_pool78Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0428 : BasePool := (.leaf ⟨((2305, -6442, 2806),
    (4010, 3631, 5042), (-5770, -50, 4625)), 3, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0429 : BasePool := (.leaf ⟨((-4255, 5146, -3178), (5930,
    2785, -3430), (-1190, -4522, -5729)), 3, 6, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0430 : BasePool := (.node gPool3p78_pool78Part0428
    gPool3p78_pool78Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0431 : BasePool := (.leaf ⟨((-4751, 3670, 4318),
    (2182, 6385, -3026), (-5230, -670, -5185)), 1, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0432 : BasePool := (.leaf ⟨((-5185, -1870, -4930),
    (-4702, -1489, 5510), (-2386, 6998, -145)), 1, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0433 : BasePool := (.node gPool3p78_pool78Part0431
    gPool3p78_pool78Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0434 : BasePool := (.node gPool3p78_pool78Part0430
    gPool3p78_pool78Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0435 : BasePool := (.leaf ⟨((4655,
    5590, -1330), (-5510, 3857, -3074), (-1630, 2926, 6593)), 3, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0436 : BasePool := (.leaf ⟨((4031, 2842,
    5510), (-5510, 4655, 1630), (-2842, -4994, 4655)), 3, 4, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0437 : BasePool := (.node gPool3p78_pool78Part0435
    gPool3p78_pool78Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0438 : BasePool := (.leaf ⟨((527, -6914,
    2570), (2414, -2273, -6610), (6970, 1310, 2095)), 3, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0439 : BasePool := (.leaf ⟨((-4321, 4930, 3422),
    (-2078, -5185, 4846), (5630, 1870, 4415)), 3, 2, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0440 : BasePool := (.node gPool3p78_pool78Part0438
    gPool3p78_pool78Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0441 : BasePool := (.node gPool3p78_pool78Part0437
    gPool3p78_pool78Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0442 : BasePool := (.node gPool3p78_pool78Part0434
    gPool3p78_pool78Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0443 : BasePool := (.node gPool3p78_pool78Part0427
    gPool3p78_pool78Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0444 : BasePool := (.node gPool3p78_pool78Part0412
    gPool3p78_pool78Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0445 : BasePool := (.leaf ⟨((7057, 2210, -26), (-2210,
    7055,
    -170), (-26, 170, 7393)), 3, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0446 : BasePool := (.leaf ⟨((-401, 7190, -1682), (-4682,
    1055, 5626), (5710, 1370, 4495)), 3, 3, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0447 : BasePool := (.node gPool3p78_pool78Part0445
    gPool3p78_pool78Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0448 : BasePool := (.leaf ⟨((1135, 5570, -4730), (-6974,
    2255, 982), (2182, 4310, 5599)), 3, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0449 : BasePool := (.leaf ⟨((-929, -4990, -5378), (622,
    -5455, 4954), (-7310, 170, 1105)), 3, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0450 : BasePool := (.node gPool3p78_pool78Part0448
    gPool3p78_pool78Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0451 : BasePool := (.node gPool3p78_pool78Part0447
    gPool3p78_pool78Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0452 : BasePool := (.leaf ⟨((-3535, -4334, 4838), (2030,
    4495, 5510), (-6170, 3962, -959)), 3, 5, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0453 : BasePool := (.leaf ⟨((2095, 4318, 5626), (-1310,
    6001, -4118), (-6970, 170, 2465)), 1, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0454 : BasePool := (.node gPool3p78_pool78Part0452
    gPool3p78_pool78Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0455 : BasePool := (.leaf ⟨((-385, -5614, -4798), (3170,
    -4465, 4970), (-6670, -1798, 2639)), 1, 6, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0456 : BasePool := (.leaf ⟨((-3295, 6242, -2206), (-1090,
    1919, 7058), (6530, 3470, 65)), 1, 6, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0457 : BasePool := (.node gPool3p78_pool78Part0455
    gPool3p78_pool78Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0458 : BasePool := (.node gPool3p78_pool78Part0454
    gPool3p78_pool78Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0459 : BasePool := (.node gPool3p78_pool78Part0451
    gPool3p78_pool78Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0460 : BasePool := (.leaf ⟨((769, -4930, -5458), (6242,
    -2465, 3106), (-3890, -4930, 3905)),
    4, 2, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0461 : BasePool := (.leaf ⟨((5633, -4394, 1910), (-106,
    2833, 6830), (-4790, -5230, 2095)), 3, 4, 9,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0462 : BasePool := (.node gPool3p78_pool78Part0460
    gPool3p78_pool78Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0463 : BasePool := (.leaf ⟨((-3409, -6230, -2062),
    (-4262,
    335, 6034), (-4990, 3970, -3745)), 3, 2,
    13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0464 : BasePool := (.leaf ⟨((5633, -4790, -106), (-1910,
    -2095, -6830), (4394, 5230, -2833)), 3, 2, 6,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0465 : BasePool := (.node gPool3p78_pool78Part0463
    gPool3p78_pool78Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0466 : BasePool := (.node gPool3p78_pool78Part0462
    gPool3p78_pool78Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0467 : BasePool := (.leaf ⟨((1679, -6490, 3122), (-7078,
    -895, 1946), (-1330, -3430,
    -6415)), 1, 2, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0468 : BasePool := (.leaf ⟨((-7295, -1190, -230), (1078,
    -5729, -4550), (554, -4522,
    5825)), 1, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0469 : BasePool := (.node gPool3p78_pool78Part0467
    gPool3p78_pool78Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0470 : BasePool := (.leaf ⟨((-5185, -5158, 1094), (5270,
    -5119, 842), (170, 1370,
    7265)), 1, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0471 : BasePool := (.leaf ⟨((145, 4930, 5510), (7106,
    -1615,
    1258), (2042, 5270, -4769)),
    2, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0472 : BasePool := (.node gPool3p78_pool78Part0470
    gPool3p78_pool78Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0473 : BasePool := (.node gPool3p78_pool78Part0469
    gPool3p78_pool78Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0474 : BasePool := (.node gPool3p78_pool78Part0466
    gPool3p78_pool78Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0475 : BasePool := (.node gPool3p78_pool78Part0459
    gPool3p78_pool78Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0476 : BasePool := (.leaf ⟨((-4031, -2570, 5642), (2842,
    5215,
    4406), (-5510, 4570, -1855)), 2, 2, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0477 : BasePool := (.leaf ⟨((-4255, -5930, 1190), (5146,
    -2785,
    4522), (-3178, 3430, 5729)), 3, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0478 : BasePool := (.node gPool3p78_pool78Part0476
    gPool3p78_pool78Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0479 : BasePool := (.leaf ⟨((6785, 2914, 398), (2270,
    -5825,
    3950), (1870, -3502, -6239)), 3, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0480 : BasePool := (.leaf ⟨((5137, 5234, 950), (2434,
    -3487,
    6050),
    (4730, -3890, -4145)), 4, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0481 : BasePool := (.node gPool3p78_pool78Part0479
    gPool3p78_pool78Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0482 : BasePool := (.node gPool3p78_pool78Part0478
    gPool3p78_pool78Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0483 : BasePool := (.leaf ⟨((785, -5630, -4730), (-7138,
    559, -1850), (1766, 4762, -5375)), 4, 4, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0484 : BasePool := (.leaf ⟨((2465, -6902, -986), (6070,
    2639,
    -3298), (3430, 290, 6545)), 4, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0485 : BasePool := (.node gPool3p78_pool78Part0483
    gPool3p78_pool78Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0486 : BasePool := (.leaf ⟨((-1105, 5746, 4522), (-1330,
    -4655,
    5590), (7190, 22, 1729)), 4, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0487 : BasePool := (.leaf ⟨((-4193, -1190, 5974), (-890,
    -7055, -2030),
    (6026, -1870, 3857)), 1, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0488 : BasePool := (.node gPool3p78_pool78Part0486
    gPool3p78_pool78Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0489 : BasePool := (.node gPool3p78_pool78Part0485
    gPool3p78_pool78Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0490 : BasePool := (.node gPool3p78_pool78Part0482
    gPool3p78_pool78Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0491 : BasePool := (.leaf ⟨((-3535, 4334, -4838),
    (-2030, 4495, 5510), (6170, 3962, -959)), 2, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0492 : BasePool := (.leaf ⟨((-7105, -1190, -1670),
    (1450, 1343, -7126), (1450, -7174, -1057)), 4, 5, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0493 : BasePool := (.node gPool3p78_pool78Part0491
    gPool3p78_pool78Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0494 : BasePool := (.leaf ⟨((-7327, -314, 950),
    (-986, 1073, -7250), (170, -7310, -1105)), 3, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0495 : BasePool := (.leaf ⟨((-959, -4838, -5510), (6170,
    -3535, 2030), (-3962, -4334, 4495)), 1, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0496 : BasePool := (.node gPool3p78_pool78Part0494
    gPool3p78_pool78Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0497 : BasePool := (.node gPool3p78_pool78Part0493
    gPool3p78_pool78Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0498 : BasePool := (.leaf ⟨((6655, 2374,
    2182), (-470, 5665, -4730), (-3190, 4118, 5249)), 1, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0499 : BasePool := (.leaf ⟨((527, 2570, -6914),
    (6970, 2095, 1310), (2414, -6610, -2273)), 2, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0500 : BasePool := (.node gPool3p78_pool78Part0498
    gPool3p78_pool78Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0501 : BasePool := (.leaf ⟨((5713, -2234,
    4130), (-4234, -5263, 3010), (2030, -4690, -5345)), 2, 4, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0502 : BasePool := (.leaf ⟨((4769, 1258,
    -5510), (5270, 1615, 4930), (2042, -7106, 145)), 4, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0503 : BasePool := (.node gPool3p78_pool78Part0501
    gPool3p78_pool78Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0504 : BasePool := (.node gPool3p78_pool78Part0500
    gPool3p78_pool78Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0505 : BasePool := (.node gPool3p78_pool78Part0497
    gPool3p78_pool78Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0506 : BasePool := (.node gPool3p78_pool78Part0490
    gPool3p78_pool78Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0507 : BasePool := (.node gPool3p78_pool78Part0475
    gPool3p78_pool78Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0508 : BasePool := (.node gPool3p78_pool78Part0444
    gPool3p78_pool78Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0509 : BasePool := (.node gPool3p78_pool78Part0381
    gPool3p78_pool78Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p78_pool78Part0510 : BasePool := (.node gPool3p78_pool78Part0254
    gPool3p78_pool78Part0509)

/-- Generated certificate root. -/
noncomputable def pool78 : BasePool := gPool3p78_pool78Part0510

theorem pool78_ok : poolValid 17 29 dirs17 dirs29 pool78 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
