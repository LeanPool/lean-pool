/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p14 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool14` for the quad geo pool3p14 case. -/
noncomputable abbrev gPool3p14_pool14Part0000 : BasePool := (.leaf ⟨((5087, -3950, -3634), (3950,
    6145, -1150), (3634, -1150, 6337)), 3, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0001 : BasePool := (.leaf ⟨((-6001, -4250, 782), (-1882,
    3775,
    6074), (-3890, 4730, -4145)), 3, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0002 : BasePool := (.node gPool3p14_pool14Part0000
    gPool3p14_pool14Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0003 : BasePool := (.leaf ⟨((-5215, 5230, -370), (-2114,
    -2575, -6602), (-4798, -4550, 3311)), 3, 2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0004 : BasePool := (.leaf ⟨((6257, -350, 3926), (3730,
    -1855, -6110), (1274, 7150, -1393)), 3, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0005 : BasePool := (.node gPool3p14_pool14Part0003
    gPool3p14_pool14Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0006 : BasePool := (.node gPool3p14_pool14Part0002
    gPool3p14_pool14Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0007 : BasePool := (.leaf ⟨((3887, -3170,
    -5434), (3730, 6305, -1010), (5066, -2210, 4913)), 3, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0008 : BasePool := (.leaf ⟨((5423, 1450, 4814),
    (4250, -5105, -3250), (2686, 5150, -4577)), 3, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0009 : BasePool := (.node gPool3p14_pool14Part0007
    gPool3p14_pool14Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0010 : BasePool := (.leaf ⟨((-4097, -4030,
    4654), (2210, 4255, 5630), (-5746, 4510, -1153)), 3, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0011 : BasePool := (.leaf ⟨((6913, 2030, 1666),
    (-2590, 4495, 5270), (434, -5510, 4913)), 3, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0012 : BasePool := (.node gPool3p14_pool14Part0010
    gPool3p14_pool14Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0013 : BasePool := (.node gPool3p14_pool14Part0009
    gPool3p14_pool14Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0014 : BasePool := (.node gPool3p14_pool14Part0006
    gPool3p14_pool14Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0015 : BasePool := (.leaf ⟨((5809,
    -4570, 238), (3962, 5215, 3434), (-2290, -2570, 6545)), 3, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0016 : BasePool := (.leaf ⟨((-2015, 1430,
    6970), (-3194, -6655, 442), (6358, -2890, 2431)), 3, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0017 : BasePool := (.node gPool3p14_pool14Part0015
    gPool3p14_pool14Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0018 : BasePool := (.leaf ⟨((-4097, 4250,
    -4454), (-5510, -145, 4930), (2746, 6050, 3247)), 3, 3, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0019 : BasePool := (.leaf ⟨((2641, -4930, -4838),
    (-6862, -2465, -1234), (-790, 4930, -5455)), 3, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0020 : BasePool := (.node gPool3p14_pool14Part0018
    gPool3p14_pool14Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0021 : BasePool := (.node gPool3p14_pool14Part0017
    gPool3p14_pool14Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0022 : BasePool := (.leaf ⟨((769, 1190,
    7258), (-3142, -6545, 1406), (6650, -3230, -175)), 3, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0023 : BasePool := (.leaf ⟨((-4097, 2210, 5746),
    (-4030, 4255, -4510), (-4654, -5630, -1153)), 3, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0024 : BasePool := (.node gPool3p14_pool14Part0022
    gPool3p14_pool14Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0025 : BasePool := (.leaf ⟨((-3535, 6370,
    -1270), (-5326, -2015, 4718), (3718, 3170, 5551)), 3, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0026 : BasePool := (.leaf ⟨((-6719, -1210,
    2842), (-1142, 7295, 406), (-2870, -70, -6815)), 3, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0027 : BasePool := (.node gPool3p14_pool14Part0025
    gPool3p14_pool14Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0028 : BasePool := (.node gPool3p14_pool14Part0024
    gPool3p14_pool14Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0029 : BasePool := (.node gPool3p14_pool14Part0021
    gPool3p14_pool14Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0030 : BasePool := (.node gPool3p14_pool14Part0014
    gPool3p14_pool14Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0031 : BasePool := (.leaf ⟨((2527, -6490, -2486), (-3850,
    895, -6250), (5786, 3430, -3073)), 3, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0032 : BasePool := (.leaf ⟨((2575, -5230, -4550), (-5746,
    1105, -4522), (3878, 5110, -3679)), 3, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0033 : BasePool := (.node gPool3p14_pool14Part0031
    gPool3p14_pool14Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0034 : BasePool := (.leaf ⟨((7105, 2030, -290), (526,
    -2815,
    -6818), (-1982, 6530, -2849)), 3, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0035 : BasePool := (.leaf ⟨((5729, -1190, -4522), (-1078,
    -7295, 554), (-4550, 230, -5825)), 3, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0036 : BasePool := (.node gPool3p14_pool14Part0034
    gPool3p14_pool14Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0037 : BasePool := (.node gPool3p14_pool14Part0033
    gPool3p14_pool14Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0038 : BasePool := (.leaf ⟨((-5615, -2470, -4130), (-314,
    -6145, 4102), (-4802, 3290, 4561)), 3, 3, 11,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0039 : BasePool := (.leaf ⟨((-6847, -2690, -754), (-1150,
    895, 7250), (-2546, 6830, -1247)), 3, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0040 : BasePool := (.node gPool3p14_pool14Part0038
    gPool3p14_pool14Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0041 : BasePool := (.leaf ⟨((2833, -5230, -4394), (6830,
    2095, 1910), (-106, -4790, 5633)), 3, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0042 : BasePool := (.leaf ⟨((4879, 5510, -722), (4522,
    -4495, -3746), (-3230, 2030, -6335)), 3, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0043 : BasePool := (.node gPool3p14_pool14Part0041
    gPool3p14_pool14Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0044 : BasePool := (.node gPool3p14_pool14Part0040
    gPool3p14_pool14Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0045 : BasePool := (.node gPool3p14_pool14Part0037
    gPool3p14_pool14Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0046 : BasePool := (.leaf ⟨((-1615, 4930, 5270), (7106,
    145,
    2042), (1258, 5510, -4769)), 3,
    3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0047 : BasePool := (.leaf ⟨((5185, 4730, -2330), (5066,
    -5375, 362), (-1462, -1850, -7009)), 3, 3, 18,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0048 : BasePool := (.node gPool3p14_pool14Part0046
    gPool3p14_pool14Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0049 : BasePool := (.leaf ⟨((-1105, 1330, 7190), (5746,
    4655, 22), (-4522, 5590, -1729)), 3, 3, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0050 : BasePool := (.leaf ⟨((-2431, 6970, -442), (-6358,
    -2015, 3194), (2890, 1430, 6655)), 3, 3, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0051 : BasePool := (.node gPool3p14_pool14Part0049
    gPool3p14_pool14Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0052 : BasePool := (.node gPool3p14_pool14Part0048
    gPool3p14_pool14Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0053 : BasePool := (.leaf ⟨((2737, 230, -6866), (1190,
    -7295, 230), (-6766, -1190, -2737)), 3, 3,
    18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0054 : BasePool := (.leaf ⟨((5185, -3298, 4114), (3970,
    6239, -2), (-3470, 2210, 6145)), 3, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0055 : BasePool := (.node gPool3p14_pool14Part0053
    gPool3p14_pool14Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0056 : BasePool := (.leaf ⟨((-7055, 170, -2210), (-1930,
    -4097, 5846), (-1090, 6154, 3953)), 3, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0057 : BasePool := (.leaf ⟨((5825, 4522, 554), (-4550,
    5729,
    1078), (230, -1190, 7295)), 3, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0058 : BasePool := (.node gPool3p14_pool14Part0056
    gPool3p14_pool14Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0059 : BasePool := (.node gPool3p14_pool14Part0055
    gPool3p14_pool14Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0060 : BasePool := (.node gPool3p14_pool14Part0052
    gPool3p14_pool14Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0061 : BasePool := (.node gPool3p14_pool14Part0045
    gPool3p14_pool14Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0062 : BasePool := (.node gPool3p14_pool14Part0030
    gPool3p14_pool14Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0063 : BasePool := (.leaf ⟨((2785, -2686, -6302), (6830,
    1615, 2330), (530, -6698,
    3089)), 3, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0064 : BasePool := (.leaf ⟨((2015, -3194, -6358), (-1430,
    -6655, 2890), (-6970, 442,
    -2431)), 3, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0065 : BasePool := (.node gPool3p14_pool14Part0063
    gPool3p14_pool14Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0066 : BasePool := (.leaf ⟨((5665, -3214, 3502), (4370,
    5665, -1870), (-1870, 3502,
    6239)), 3, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0067 : BasePool := (.leaf ⟨((-3745, -3590, 5270), (-6170,
    497, -4046), (1610, -6446,
    -3247)), 3, 6, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0068 : BasePool := (.node gPool3p14_pool14Part0066
    gPool3p14_pool14Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0069 : BasePool := (.node gPool3p14_pool14Part0065
    gPool3p14_pool14Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0070 : BasePool := (.leaf ⟨((2465, -6902, 986), (3430,
    2111,
    6202),
    (-6070, -1610, 3905)), 3, 6, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0071 : BasePool := (.leaf ⟨((4145, -6050, 950), (3890,
    3487,
    5234), (-4730,
    -2434, 5137)), 3, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0072 : BasePool := (.node gPool3p14_pool14Part0070
    gPool3p14_pool14Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0073 : BasePool := (.leaf ⟨((5825, 4186, -1798), (-230,
    3185, 6670), (4550,
    -5198, 2639)), 3, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0074 : BasePool := (.leaf ⟨((7055, 1870, 1190), (-2030,
    3857, 5974), (890, -6026,
    4193)), 3, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0075 : BasePool := (.node gPool3p14_pool14Part0073
    gPool3p14_pool14Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0076 : BasePool := (.node gPool3p14_pool14Part0072
    gPool3p14_pool14Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0077 : BasePool := (.node gPool3p14_pool14Part0069
    gPool3p14_pool14Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0078 : BasePool := (.leaf ⟨((-4975, 5038, -2134), (-2750,
    191,
    6862), (4730, 5410, 1745)), 3, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0079 : BasePool := (.leaf ⟨((7105, 50, 2050), (-290,
    7343,
    826),
    (-2030, -874, 7057)), 3, 6, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0080 : BasePool := (.node gPool3p14_pool14Part0078
    gPool3p14_pool14Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0081 : BasePool := (.leaf ⟨((7055, 1462, -1666), (-890,
    6959, 2338),
    (2030, -2030, 6815)), 3, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0082 : BasePool := (.leaf ⟨((-145, 1450, 7250), (-7030,
    -2273, 314), (2290,
    -6886, 1423)), 3, 6, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0083 : BasePool := (.node gPool3p14_pool14Part0081
    gPool3p14_pool14Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0084 : BasePool := (.node gPool3p14_pool14Part0080
    gPool3p14_pool14Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0085 : BasePool := (.leaf ⟨((5105, -5150, -1450), (3170,
    1297,
    6554), (-4310, -5146, 3103)), 3, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0086 : BasePool := (.leaf ⟨((6895, -2650, -350), (1910,
    4207, 5774),
    (-1870, -5474, 4607)), 3, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0087 : BasePool := (.node gPool3p14_pool14Part0085
    gPool3p14_pool14Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0088 : BasePool := (.leaf ⟨((-7135, -530, 1870), (-1682,
    5249,
    -4930), (-974, -5182, -5185)), 4, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0089 : BasePool := (.leaf ⟨((7057, 26, 2210), (26, 7393,
    -170),
    (-2210, 170, 7055)), 4, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0090 : BasePool := (.node gPool3p14_pool14Part0088
    gPool3p14_pool14Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0091 : BasePool := (.node gPool3p14_pool14Part0087
    gPool3p14_pool14Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0092 : BasePool := (.node gPool3p14_pool14Part0084
    gPool3p14_pool14Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0093 : BasePool := (.node gPool3p14_pool14Part0077
    gPool3p14_pool14Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0094 : BasePool := (.leaf ⟨((1057, -7174,
    -1450), (-7126, -1343, 1450), (-1670, 1190, -7105)), 4, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0095 : BasePool := (.leaf ⟨((65, 6970, 2470),
    (-1142, -2431, 6890), (7306, -442, 1055)), 4, 1, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0096 : BasePool := (.node gPool3p14_pool14Part0094
    gPool3p14_pool14Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0097 : BasePool := (.leaf ⟨((-4415, -1870,
    5630), (-4642, -3281, -4730), (3694, -6358, 785)), 4, 1, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0098 : BasePool := (.leaf ⟨((-7391, -238, 50),
    (50, -2975, -6770), (238, -6766, 2975)), 4, 1, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0099 : BasePool := (.node gPool3p14_pool14Part0097
    gPool3p14_pool14Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0100 : BasePool := (.node gPool3p14_pool14Part0096
    gPool3p14_pool14Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0101 : BasePool := (.leaf ⟨((4063, -1666,
    -5950), (-6034, 463, -4250), (1330, 7190, -1105)), 4, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0102 : BasePool := (.leaf ⟨((6895, 1910, -1870),
    (1078, -6721, -2890), (-2446, 2422, -6545)), 4, 1, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0103 : BasePool := (.node gPool3p14_pool14Part0101
    gPool3p14_pool14Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0104 : BasePool := (.leaf ⟨((-3199, 6118,
    2650), (-4390, -4145, 4270), (5018, 274, 5425)), 4, 1, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0105 : BasePool := (.leaf ⟨((-5903, -754, -4390),
    (3746, 3103, -5570), (2410, -6670, -2095)), 4, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0106 : BasePool := (.node gPool3p14_pool14Part0104
    gPool3p14_pool14Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0107 : BasePool := (.node gPool3p14_pool14Part0103
    gPool3p14_pool14Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0108 : BasePool := (.node gPool3p14_pool14Part0100
    gPool3p14_pool14Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0109 : BasePool := (.leaf ⟨((-5455, -3890, 3130), (4418,
    -1601, 5710), (-2326, 6082, 3505)), 4, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0110 : BasePool := (.leaf ⟨((5615, -2630, 4030), (502,
    -5839, -4510), (4786, 3698, -4255)), 4, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0111 : BasePool := (.node gPool3p14_pool14Part0109
    gPool3p14_pool14Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0112 : BasePool := (.leaf ⟨((5615, 2470, -4130), (-4522,
    4879, -3230), (1646, 4978, 5215)), 4, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0113 : BasePool := (.leaf ⟨((-5825, 4550, 230), (1798,
    2639,
    -6670), (-4186, -5198, -3185)), 4, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0114 : BasePool := (.node gPool3p14_pool14Part0112
    gPool3p14_pool14Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0115 : BasePool := (.node gPool3p14_pool14Part0111
    gPool3p14_pool14Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0116 : BasePool := (.leaf ⟨((-6337, 3634, 1150), (3634,
    5087, 3950), (1150, 3950, -6145)), 4, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0117 : BasePool := (.leaf ⟨((1423, -6886, -2290), (-314,
    2273, -7030), (7250, 1450, 145)), 4, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0118 : BasePool := (.node gPool3p14_pool14Part0116
    gPool3p14_pool14Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0119 : BasePool := (.leaf ⟨((-6287, -166, 3890), (-1766,
    -6463, -3130), (3470, -3590, 5455)), 4, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0120 : BasePool := (.leaf ⟨((-6785, 2570, 1430), (-2938,
    -5759, -3590), (-134, -3862, 6305)), 4, 1, 16,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0121 : BasePool := (.node gPool3p14_pool14Part0119
    gPool3p14_pool14Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0122 : BasePool := (.node gPool3p14_pool14Part0118
    gPool3p14_pool14Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0123 : BasePool := (.node gPool3p14_pool14Part0115
    gPool3p14_pool14Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0124 : BasePool := (.node gPool3p14_pool14Part0108
    gPool3p14_pool14Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0125 : BasePool := (.node gPool3p14_pool14Part0093
    gPool3p14_pool14Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0126 : BasePool := (.node gPool3p14_pool14Part0062
    gPool3p14_pool14Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0127 : BasePool := (.leaf ⟨((6511, 170, -3502), (-2602,
    5185, -4586), (2350, 5270, 4625)), 4, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0128 : BasePool := (.leaf ⟨((4495, -4930, -3190), (2914,
    -1615,
    6602), (-5098, -5270, 961)), 4, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0129 : BasePool := (.node gPool3p14_pool14Part0127
    gPool3p14_pool14Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0130 : BasePool := (.leaf ⟨((-799, 5950, 4318), (6082,
    2975,
    -2974), (-4130, 3230, -5215)), 4, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0131 : BasePool := (.leaf ⟨((-5423, -4930, 986), (-370,
    -1055,
    -7310), (5014, -5410, 527)), 4, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0132 : BasePool := (.node gPool3p14_pool14Part0130
    gPool3p14_pool14Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0133 : BasePool := (.node gPool3p14_pool14Part0129
    gPool3p14_pool14Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0134 : BasePool := (.leaf ⟨((-7295, 230, 1190), (554,
    -5825, 4522), (1078, 4550, 5729)), 4, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0135 : BasePool := (.leaf ⟨((-2849, 290, 6818), (-1982,
    -7105,
    -526), (6530, -2030, 2815)), 4, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0136 : BasePool := (.node gPool3p14_pool14Part0134
    gPool3p14_pool14Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0137 : BasePool := (.leaf ⟨((-3793, 5710, -2774), (530,
    3505,
    6490), (6326, 3130, -2207)), 4, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0138 : BasePool := (.leaf ⟨((-6319, 2470, -2942), (-3142,
    -65, 6694),
    (2210, 6970, 1105)), 4, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0139 : BasePool := (.node gPool3p14_pool14Part0137
    gPool3p14_pool14Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0140 : BasePool := (.node gPool3p14_pool14Part0136
    gPool3p14_pool14Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0141 : BasePool := (.node gPool3p14_pool14Part0133
    gPool3p14_pool14Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0142 : BasePool := (.leaf ⟨((-6049, -3590, -2282),
    (182, 3745, -6374), (4250, -5270, -2975)), 4, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0143 : BasePool := (.leaf ⟨((5215, 1670, 4970), (-1366,
    -6335, 3562), (5062, -3430, -4159)), 4, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0144 : BasePool := (.node gPool3p14_pool14Part0142
    gPool3p14_pool14Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0145 : BasePool := (.leaf ⟨((-2927, 4790, 4814),
    (3670, -3295, 5510), (5714, 4570, -1073)), 4, 2, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0146 : BasePool := (.leaf ⟨((-5887, -290, -4466),
    (-3970, 3745, 4990), (2066, 6370, -3137)), 4, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0147 : BasePool := (.node gPool3p14_pool14Part0145
    gPool3p14_pool14Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0148 : BasePool := (.node gPool3p14_pool14Part0144
    gPool3p14_pool14Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0149 : BasePool := (.leaf ⟨((-2639,
    290, 6902), (5902, -3745, 2414), (3590, 6370, 1105)), 4, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0150 : BasePool := (.leaf ⟨((-3103, 6670,
    754), (-5570, -2095, -4390), (-3746, -2410, 5903)), 4, 3, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0151 : BasePool := (.node gPool3p14_pool14Part0149
    gPool3p14_pool14Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0152 : BasePool := (.leaf ⟨((5423,
    -4250, 2686), (-1450, -5105, -5150), (4814, 3250, -4577)), 4, 3, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0153 : BasePool := (.leaf ⟨((4705,
    4730, -3190), (-5434, 4975, -638), (1738, 2750, 6641)), 4, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0154 : BasePool := (.node gPool3p14_pool14Part0152
    gPool3p14_pool14Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0155 : BasePool := (.node gPool3p14_pool14Part0151
    gPool3p14_pool14Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0156 : BasePool := (.node gPool3p14_pool14Part0148
    gPool3p14_pool14Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0157 : BasePool := (.node gPool3p14_pool14Part0141
    gPool3p14_pool14Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0158 : BasePool := (.leaf ⟨((-5713, -2030, 4234), (4130,
    -5345, 3010), (2234, 4690, 5263)), 4, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0159 : BasePool := (.leaf ⟨((-2273, 1310, 6914), (-6610,
    2095, -2570), (-2414, -6970, 527)), 4, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0160 : BasePool := (.node gPool3p14_pool14Part0158
    gPool3p14_pool14Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0161 : BasePool := (.leaf ⟨((6655, 1430, -2890), (470,
    6127,
    4114), (3190, -3886, 5423)), 4, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0162 : BasePool := (.leaf ⟨((6655, 3194, -442), (-1430,
    2015, -6970), (-2890, 6358, 2431)), 4, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0163 : BasePool := (.node gPool3p14_pool14Part0161
    gPool3p14_pool14Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0164 : BasePool := (.node gPool3p14_pool14Part0160
    gPool3p14_pool14Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0165 : BasePool := (.leaf ⟨((5185, -4114, -3298), (3470,
    6145, -2210), (3970, 2, 6239)), 4, 6, 4,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0166 : BasePool := (.leaf ⟨((-1745, 6518, 3026), (5990,
    -401, 4318), (3970, 3470, -5185)), 4, 6, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0167 : BasePool := (.node gPool3p14_pool14Part0165
    gPool3p14_pool14Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0168 : BasePool := (.leaf ⟨((-6815, -2338, -1666), (2030,
    -6959, 1462), (-2030, 890, 7055)), 4, 6, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0169 : BasePool := (.leaf ⟨((2465, -986, -6902), (-3130,
    6385, -2030), (6230, 3598, 1711)), 4, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0170 : BasePool := (.node gPool3p14_pool14Part0168
    gPool3p14_pool14Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0171 : BasePool := (.node gPool3p14_pool14Part0167
    gPool3p14_pool14Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0172 : BasePool := (.node gPool3p14_pool14Part0164
    gPool3p14_pool14Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0173 : BasePool := (.leaf ⟨((6385, 2534, 2738), (-70,
    -5345,
    5110), (3730, -4438, -4591)),
    4, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0174 : BasePool := (.leaf ⟨((-3745, 3970, 4990), (290,
    5887,
    -4466), (-6370, -2066, -3137)), 4, 6,
    8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0175 : BasePool := (.node gPool3p14_pool14Part0173
    gPool3p14_pool14Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0176 : BasePool := (.leaf ⟨((-895, -1946, 7078), (3430,
    -6415, -1330), (6490, 3122, 1679)), 4, 6,
    9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0177 : BasePool := (.leaf ⟨((-4895, 3410, 4370), (-2050,
    4303, -5654), (-5150, -4954, -1903)), 4, 6, 9,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0178 : BasePool := (.node gPool3p14_pool14Part0176
    gPool3p14_pool14Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0179 : BasePool := (.node gPool3p14_pool14Part0175
    gPool3p14_pool14Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0180 : BasePool := (.leaf ⟨((2735, -2378, -6446), (5930,
    4321, 922), (3470, -5510, 3505)),
    4, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0181 : BasePool := (.leaf ⟨((2255, -6182, -3374), (6790,
    2849, -682), (1870, -2890, 6545)), 4, 6,
    14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0182 : BasePool := (.node gPool3p14_pool14Part0180
    gPool3p14_pool14Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0183 : BasePool := (.leaf ⟨((-4495, 5770, 1090), (3190,
    1247, 6554), (4930, 4454, -3247)), 4, 6,
    14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0184 : BasePool := (.leaf ⟨((-3745, -290, 6370), (3970,
    -5887, 2066), (4990, 4466, 3137)), 4, 6, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0185 : BasePool := (.node gPool3p14_pool14Part0183
    gPool3p14_pool14Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0186 : BasePool := (.node gPool3p14_pool14Part0182
    gPool3p14_pool14Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0187 : BasePool := (.node gPool3p14_pool14Part0179
    gPool3p14_pool14Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0188 : BasePool := (.node gPool3p14_pool14Part0172
    gPool3p14_pool14Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0189 : BasePool := (.node gPool3p14_pool14Part0157
    gPool3p14_pool14Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0190 : BasePool := (.leaf ⟨((-7135, -1682, -974), (-530,
    5249,
    -5182), (1870, -4930, -5185)), 4, 6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0191 : BasePool := (.leaf ⟨((6545, 2446, 2422), (1870,
    -6895, 1910),
    (2890, -1078, -6721)), 4, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0192 : BasePool := (.node gPool3p14_pool14Part0190
    gPool3p14_pool14Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0193 : BasePool := (.leaf ⟨((6545, 2290, -2570), (-3230,
    2177,
    -6286), (-1190, 6686, 2927)), 4, 6, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0194 : BasePool := (.leaf ⟨((-3915, -5220, -3480),
    (-5220,
    435,
    5220), (-3480, 5220, -3915)), 0, 0, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0195 : BasePool := (.node gPool3p14_pool14Part0193
    gPool3p14_pool14Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0196 : BasePool := (.node gPool3p14_pool14Part0192
    gPool3p14_pool14Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0197 : BasePool := (.leaf ⟨((5355, 0, -5100), (0,
    -7395, 0), (-5100, 0, -5355)), 0, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0198 : BasePool := (.leaf ⟨((765, 4080, 6120), (4080,
    -5355,
    3060),
    (6120, 3060, -2805)), 0, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0199 : BasePool := (.node gPool3p14_pool14Part0197
    gPool3p14_pool14Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0200 : BasePool := (.leaf ⟨((-4495, -4930, 3190), (2030,
    2465, 6670),
    (-5510, 4930, -145)), 2, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0201 : BasePool := (.leaf ⟨((-4495, -3190, 4930), (5510,
    -145, 4930), (-2030,
    6670, 2465)), 2, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0202 : BasePool := (.node gPool3p14_pool14Part0200
    gPool3p14_pool14Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0203 : BasePool := (.node gPool3p14_pool14Part0199
    gPool3p14_pool14Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0204 : BasePool := (.node gPool3p14_pool14Part0196
    gPool3p14_pool14Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0205 : BasePool := (.leaf ⟨((6815, 2030, -2030), (-2030,
    7105,
    290), (2030, 290, 7105)), 2, 0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0206 : BasePool := (.leaf ⟨((-6525, 0, 3480), (-2784,
    -4437,
    -5220),
    (2088, -5916, 3915)), 0, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0207 : BasePool := (.node gPool3p14_pool14Part0205
    gPool3p14_pool14Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0208 : BasePool := (.leaf ⟨((6545, -3230, -1190), (2890,
    6545, -1870),
    (1870, 1190, 7055)), 4, 0, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0209 : BasePool := (.leaf ⟨((7055, 1870, 1190), (-1190,
    6545, -3230), (-1870,
    2890, 6545)), 3, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0210 : BasePool := (.node gPool3p14_pool14Part0208
    gPool3p14_pool14Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0211 : BasePool := (.node gPool3p14_pool14Part0207
    gPool3p14_pool14Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0212 : BasePool := (.leaf ⟨((6545, -3230, 1190), (2890,
    6545, 1870),
    (-1870, -1190, 7055)), 3, 0, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0213 : BasePool := (.leaf ⟨((6545, -1870, 2890), (1190,
    7055, 1870), (-3230,
    -1190, 6545)), 2, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0214 : BasePool := (.node gPool3p14_pool14Part0212
    gPool3p14_pool14Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0215 : BasePool := (.leaf ⟨((1105, 5950, 4250), (-4250,
    -2975, 5270), (5950,
    -3230, 2975)), 2, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0216 : BasePool := (.leaf ⟨((3213, -4284, 5100), (5916,
    4437, 0), (-3060, 4080,
    5355)), 0, 4, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0217 : BasePool := (.node gPool3p14_pool14Part0215
    gPool3p14_pool14Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0218 : BasePool := (.node gPool3p14_pool14Part0214
    gPool3p14_pool14Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0219 : BasePool := (.node gPool3p14_pool14Part0211
    gPool3p14_pool14Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0220 : BasePool := (.node gPool3p14_pool14Part0204
    gPool3p14_pool14Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0221 : BasePool := (.leaf ⟨((-4437, -4284, -4080), (5916,
    -3213, -3060), (0, -5100, 5355)), 0, 4, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0222 : BasePool := (.leaf ⟨((-2805, 3060, -6120), (-6732,
    -51,
    3060), (1224, 6732, 2805)), 0, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0223 : BasePool := (.node gPool3p14_pool14Part0221
    gPool3p14_pool14Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0224 : BasePool := (.leaf ⟨((2805, 1224, 6732), (-6120,
    -2805,
    3060), (3060, -6732, -51)), 0, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0225 : BasePool := (.leaf ⟨((-5355, 3060, 4080), (-5100,
    -3213, -4284),
    (0, -5916, 4437)), 0, 5, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0226 : BasePool := (.node gPool3p14_pool14Part0224
    gPool3p14_pool14Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0227 : BasePool := (.node gPool3p14_pool14Part0223
    gPool3p14_pool14Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0228 : BasePool := (.leaf ⟨((6699, 0, -3132), (0, 7395,
    0),
    (3132, 0, 6699)), 0, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0229 : BasePool := (.leaf ⟨((-4437, -4080, 4284), (0,
    5355,
    5100), (-5916, 3060,
    -3213)), 0, 2, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0230 : BasePool := (.node gPool3p14_pool14Part0228
    gPool3p14_pool14Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0231 : BasePool := (.leaf ⟨((5355, -1428, 4896), (-3060,
    -6579, 1428), (4080,
    -3060, -5355)), 0, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0232 : BasePool := (.leaf ⟨((-6477, -1836, 3060), (-1836,
    -3723, -6120), (3060,
    -6120, 2805)), 0, 1, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0233 : BasePool := (.node gPool3p14_pool14Part0231
    gPool3p14_pool14Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0234 : BasePool := (.node gPool3p14_pool14Part0230
    gPool3p14_pool14Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0235 : BasePool := (.node gPool3p14_pool14Part0227
    gPool3p14_pool14Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0236 : BasePool := (.leaf ⟨((-765, -408, -7344), (6120,
    -4131, -408), (-4080, -6120, 765)), 0, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0237 : BasePool := (.leaf ⟨((-5249, 4930, -1682), (-4118,
    -2465, 5626), (3190, 4930, 4495)), 1, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0238 : BasePool := (.node gPool3p14_pool14Part0236
    gPool3p14_pool14Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0239 : BasePool := (.leaf ⟨((5713, -2030, 4234), (-1450,
    -7105, -1450), (4466, 290, -5887)), 1, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0240 : BasePool := (.leaf ⟨((-2465, -986, -6902), (-2030,
    7105,
    -290), (6670, 1798, -2639)), 1, 6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0241 : BasePool := (.node gPool3p14_pool14Part0239
    gPool3p14_pool14Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0242 : BasePool := (.node gPool3p14_pool14Part0238
    gPool3p14_pool14Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0243 : BasePool := (.leaf ⟨((-1073, -4814, -5510),
    (986, 5423, -4930), (7250, -1450, -145)), 1, 1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0244 : BasePool := (.leaf ⟨((-5423, 1450, 4814), (-4930,
    -145, -5510), (-986, -7250, 1073)), 2, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0245 : BasePool := (.node gPool3p14_pool14Part0243
    gPool3p14_pool14Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0246 : BasePool := (.leaf ⟨((-145, 3190, 6670), (638,
    -6641, 3190), (7366, 638, -145)), 4, 1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0247 : BasePool := (.leaf ⟨((5887, -4234, -1450), (-4466,
    -5713,
    -1450), (-290, 2030, -7105)), 4, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0248 : BasePool := (.node gPool3p14_pool14Part0246
    gPool3p14_pool14Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0249 : BasePool := (.node gPool3p14_pool14Part0245
    gPool3p14_pool14Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0250 : BasePool := (.node gPool3p14_pool14Part0242
    gPool3p14_pool14Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0251 : BasePool := (.node gPool3p14_pool14Part0235
    gPool3p14_pool14Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0252 : BasePool := (.node gPool3p14_pool14Part0220
    gPool3p14_pool14Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0253 : BasePool := (.node gPool3p14_pool14Part0189
    gPool3p14_pool14Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0254 : BasePool := (.node gPool3p14_pool14Part0126
    gPool3p14_pool14Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0255 : BasePool := (.leaf ⟨((5887, 4466, 290), (-4234,
    5713,
    -2030), (-1450, 1450, 7105)), 4, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0256 : BasePool := (.leaf ⟨((4495, 4930, 3190), (3190,
    -5423, 3886), (4930, -986, -5423)), 1, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0257 : BasePool := (.node gPool3p14_pool14Part0255
    gPool3p14_pool14Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0258 : BasePool := (.leaf ⟨((-6815, 2842, 406), (2030,
    4031,
    5858), (2030, 5510, -4495)), 1, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0259 : BasePool := (.leaf ⟨((-7105, -1450, 1450), (-2030,
    5713, -4234), (-290, -4466, -5887)), 2, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0260 : BasePool := (.node gPool3p14_pool14Part0258
    gPool3p14_pool14Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0261 : BasePool := (.node gPool3p14_pool14Part0257
    gPool3p14_pool14Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0262 : BasePool := (.leaf ⟨((145, 1450, 7250), (6670,
    3103,
    -754), (-3190, 6554, -1247)), 2, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0263 : BasePool := (.leaf ⟨((5423, 3190, -3886), (4930,
    -4495, 3190), (-986, -4930, -5423)), 3, 2, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0264 : BasePool := (.node gPool3p14_pool14Part0262
    gPool3p14_pool14Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0265 : BasePool := (.leaf ⟨((-3857, -5974, 2030), (-3074,
    3857, 5510), (-5510, 2030, -4495)), 4, 4, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0266 : BasePool := (.leaf ⟨((-6641, 638, -3190), (3190,
    -145, -6670), (-638, -7366, -145)), 4, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0267 : BasePool := (.node gPool3p14_pool14Part0265
    gPool3p14_pool14Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0268 : BasePool := (.node gPool3p14_pool14Part0264
    gPool3p14_pool14Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0269 : BasePool := (.node gPool3p14_pool14Part0261
    gPool3p14_pool14Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0270 : BasePool := (.leaf ⟨((-4031, -2842, 5510), (-2030,
    6815, 2030), (-5858, -406,
    -4495)), 4, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0271 : BasePool := (.leaf ⟨((-4495, 3190, -4930), (1682,
    -5249, -4930), (-5626, -4118,
    2465)), 3, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0272 : BasePool := (.node gPool3p14_pool14Part0270
    gPool3p14_pool14Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0273 : BasePool := (.leaf ⟨((2465, 6670, 2030), (-6902,
    2639, -290), (-986, -1798,
    7105)), 3, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0274 : BasePool := (.leaf ⟨((4365, 4620, -3780), (-3780,
    -1485, -6180), (-4620, 5580,
    1485)), 0, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0275 : BasePool := (.node gPool3p14_pool14Part0273
    gPool3p14_pool14Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0276 : BasePool := (.node gPool3p14_pool14Part0272
    gPool3p14_pool14Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0277 : BasePool := (.leaf ⟨((-1395, -7260, -180), (-7020,
    1395, -1860),
    (1860, -180, -7155)), 0, 0, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0278 : BasePool := (.leaf ⟨((3915, 5220, -3480), (-6180,
    3915, -1080),
    (1080, 3480, 6435)), 0, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0279 : BasePool := (.node gPool3p14_pool14Part0277
    gPool3p14_pool14Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0280 : BasePool := (.leaf ⟨((2595, 6840, 1080), (6120,
    -2805, 3060),
    (3240, -180, -6645)), 0, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0281 : BasePool := (.leaf ⟨((-6645, 1800, 2700), (-1800,
    3075, -6480),
    (-2700, -6480, -2325)), 0, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0282 : BasePool := (.node gPool3p14_pool14Part0280
    gPool3p14_pool14Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0283 : BasePool := (.node gPool3p14_pool14Part0279
    gPool3p14_pool14Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0284 : BasePool := (.node gPool3p14_pool14Part0276
    gPool3p14_pool14Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0285 : BasePool := (.node gPool3p14_pool14Part0269
    gPool3p14_pool14Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0286 : BasePool := (.leaf ⟨((4495, -3190,
    4930), (-4930, -5423, 986), (3190, -3886, -5423)), 3, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0287 : BasePool := (.leaf ⟨((7105, -290, 2030),
    (-1450, -5887, 4234), (1450, -4466, -5713)), 2, 5, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0288 : BasePool := (.node gPool3p14_pool14Part0286
    gPool3p14_pool14Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0289 : BasePool := (.leaf ⟨((-1395, -180,
    -7260), (1860, -7155, -180), (-7020, -1860, 1395)), 0, 0, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0290 : BasePool := (.leaf ⟨((6525, 2520,
    -2400), (-3480, 4725, -4500), (0, 5100, 5355)), 0, 0, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0291 : BasePool := (.node gPool3p14_pool14Part0289
    gPool3p14_pool14Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0292 : BasePool := (.node gPool3p14_pool14Part0288
    gPool3p14_pool14Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0293 : BasePool := (.leaf ⟨((7155,
    -1380, 1260), (1260, 7245, 780), (-1380, -540, 7245)), 0, 0, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0294 : BasePool := (.leaf ⟨((6915, 2520,
    -720), (-2520, 5835, -3780), (-720, 3780, 6315)), 0, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0295 : BasePool := (.node gPool3p14_pool14Part0293
    gPool3p14_pool14Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0296 : BasePool := (.leaf ⟨((2595, 6840,
    -1080), (6120, -2805, -3060), (-3240, 180, -6645)), 0, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0297 : BasePool := (.leaf ⟨((4725, 4500,
    -3480), (-5100, 5355, 0), (2520, 2400, 6525)), 0, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0298 : BasePool := (.node gPool3p14_pool14Part0296
    gPool3p14_pool14Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0299 : BasePool := (.node gPool3p14_pool14Part0295
    gPool3p14_pool14Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0300 : BasePool := (.node gPool3p14_pool14Part0292
    gPool3p14_pool14Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0301 : BasePool := (.leaf ⟨((-7055, -2074, 782), (1190,
    -1343, 7174), (-1870, 6970, 1615)), 4, 6, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0302 : BasePool := (.leaf ⟨((-2465, -986, -6902), (-6970,
    527, 2414), (170, 7310, -1105)), 1, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0303 : BasePool := (.node gPool3p14_pool14Part0301
    gPool3p14_pool14Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0304 : BasePool := (.leaf ⟨((-6525, -3480, 0), (2520,
    -4725,
    5100), (-2400, 4500, 5355)), 0, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0305 : BasePool := (.leaf ⟨((-6525,
    0, 3480), (-2400, -5355, -4500), (2520, -5100, 4725)), 0, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0306 : BasePool := (.node gPool3p14_pool14Part0304
    gPool3p14_pool14Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0307 : BasePool := (.node gPool3p14_pool14Part0303
    gPool3p14_pool14Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0308 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4318,
    5185, -3026), (5474, 1870, -4607)), 4, 3, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0309 : BasePool := (.leaf ⟨((-7055, -170, -2210), (-1190,
    6511, 3298), (1870, 3502, -6239)), 1, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0310 : BasePool := (.node gPool3p14_pool14Part0308
    gPool3p14_pool14Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0311 : BasePool := (.leaf ⟨((-1105, 2210, -6970), (5950,
    4369, 442), (4250, -5542, -2431)), 1, 5, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0312 : BasePool := (.leaf ⟨((7055, -1666, -1462), (-2210,
    -4913, -5066), (170, 5270, -5185)), 1, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0313 : BasePool := (.node gPool3p14_pool14Part0311
    gPool3p14_pool14Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0314 : BasePool := (.node gPool3p14_pool14Part0310
    gPool3p14_pool14Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0315 : BasePool := (.node gPool3p14_pool14Part0307
    gPool3p14_pool14Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0316 : BasePool := (.node gPool3p14_pool14Part0300
    gPool3p14_pool14Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0317 : BasePool := (.node gPool3p14_pool14Part0285
    gPool3p14_pool14Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0318 : BasePool := (.leaf ⟨((4913, 5066, -2210), (5270,
    -5185, -170), (-1666, -1462,
    -7055)), 2, 4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0319 : BasePool := (.leaf ⟨((7055, -2210, 170), (-1666,
    -4913, 5270), (-1462, -5066,
    -5185)), 3, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0320 : BasePool := (.node gPool3p14_pool14Part0318
    gPool3p14_pool14Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0321 : BasePool := (.leaf ⟨((4879, 3230, -4522), (3230,
    -6545, -1190), (-4522,
    -1190, -5729)), 4, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0322 : BasePool := (.leaf ⟨((-5185, -5270, -170), (-5066,
    4913, 2210), (-1462,
    1666, -7055)), 4, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0323 : BasePool := (.node gPool3p14_pool14Part0321
    gPool3p14_pool14Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0324 : BasePool := (.node gPool3p14_pool14Part0320
    gPool3p14_pool14Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0325 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4046,
    -3247,
    5270), (-5678, 4454, -1615)), 4, 4, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0326 : BasePool := (.leaf ⟨((-2805, -6120, 3060), (3960,
    1245, 6120),
    (-5580, 3960, 2805)), 0, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0327 : BasePool := (.node gPool3p14_pool14Part0325
    gPool3p14_pool14Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0328 : BasePool := (.leaf ⟨((-6525, 0, -3480), (-2400,
    -5355, 4500),
    (-2520, 5100, 4725)), 0, 0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0329 : BasePool := (.leaf ⟨((-5355, -3060, 4080), (780,
    5355, 5040), (-5040,
    4080, -3555)), 0, 0, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0330 : BasePool := (.node gPool3p14_pool14Part0328
    gPool3p14_pool14Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0331 : BasePool := (.node gPool3p14_pool14Part0327
    gPool3p14_pool14Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0332 : BasePool := (.node gPool3p14_pool14Part0324
    gPool3p14_pool14Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0333 : BasePool := (.leaf ⟨((4369, 5950, 442), (2210,
    -1105,
    -6970), (-5542, 4250, -2431)), 1, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0334 : BasePool := (.leaf ⟨((1105, -170, 7310), (-6902,
    -2465, 986),
    (2414, -6970, -527)), 2, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0335 : BasePool := (.node gPool3p14_pool14Part0333
    gPool3p14_pool14Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0336 : BasePool := (.leaf ⟨((6511, -1190, -3298), (-170,
    -7055,
    2210), (-3502, -1870, -6239)), 2, 3, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0337 : BasePool := (.leaf ⟨((-5185, -1870, 4930), (-3026,
    -4607,
    -4930), (4318, -5474, 2465)), 2, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0338 : BasePool := (.node gPool3p14_pool14Part0336
    gPool3p14_pool14Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0339 : BasePool := (.node gPool3p14_pool14Part0335
    gPool3p14_pool14Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0340 : BasePool := (.leaf ⟨((-6165, 180, 4080),
    (-4020, 1035, -6120), (-720, -7320, -765)), 0, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0341 : BasePool := (.leaf ⟨((3915, -1080, 6180), (3480,
    6435, -1080), (-5220, 3480, 3915)), 0, 0, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0342 : BasePool := (.node gPool3p14_pool14Part0340
    gPool3p14_pool14Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0343 : BasePool := (.leaf ⟨((5185, 1870, 4930), (3298,
    -6545, -986), (4114, 2890, -5423)), 1, 2, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0344 : BasePool := (.leaf ⟨((-2465, -6902, -986), (-6970,
    2465,
    170), (170, 986, -7327)), 1, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0345 : BasePool := (.node gPool3p14_pool14Part0343
    gPool3p14_pool14Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0346 : BasePool := (.node gPool3p14_pool14Part0342
    gPool3p14_pool14Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0347 : BasePool := (.node gPool3p14_pool14Part0339
    gPool3p14_pool14Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0348 : BasePool := (.node gPool3p14_pool14Part0332
    gPool3p14_pool14Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0349 : BasePool := (.leaf ⟨((-6545, -3434,
    238), (-1190, 2737, 6766), (-3230, 5950, -2975)), 1, 5, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0350 : BasePool := (.leaf ⟨((3281, -1870, 6358),
    (-1870, 6545, 2890), (-6358, -2890, 2431)), 2, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0351 : BasePool := (.node gPool3p14_pool14Part0349
    gPool3p14_pool14Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0352 : BasePool := (.leaf ⟨((1343, 1190, 7174),
    (-2074, 7055, -782), (-6970, -1870, 1615)), 2, 2, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0353 : BasePool := (.leaf ⟨((-6001, 4250, -782), (170,
    -1105, -7310), (-4318, -5950, 799)), 2, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0354 : BasePool := (.node gPool3p14_pool14Part0352
    gPool3p14_pool14Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0355 : BasePool := (.node gPool3p14_pool14Part0351
    gPool3p14_pool14Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0356 : BasePool := (.leaf ⟨((-5185, 170,
    -5270), (-1462, 7055, 1666), (5066, 2210, -4913)), 2, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0357 : BasePool := (.leaf ⟨((7055, -1870,
    -1190), (-2210, -6239, -3298), (-170, 3502, -6511)), 2, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0358 : BasePool := (.node gPool3p14_pool14Part0356
    gPool3p14_pool14Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0359 : BasePool := (.leaf ⟨((-2465,
    -6970, -170), (-986, 527, -7310), (6902, -2414, -1105)), 3, 1, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0360 : BasePool := (.leaf ⟨((-6545, 986,
    3298), (-2890, -5423, -4114), (1870, -4930, 5185)), 3, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0361 : BasePool := (.node gPool3p14_pool14Part0359
    gPool3p14_pool14Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0362 : BasePool := (.node gPool3p14_pool14Part0358
    gPool3p14_pool14Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0363 : BasePool := (.node gPool3p14_pool14Part0355
    gPool3p14_pool14Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0364 : BasePool := (.leaf ⟨((5185, -1462, -5066), (170,
    -7055, 2210), (-5270, -1666, -4913)), 3, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0365 : BasePool := (.leaf ⟨((-799, 4318, 5950), (-782,
    -6001, 4250), (7310, -170, 1105)), 4, 1, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0366 : BasePool := (.node gPool3p14_pool14Part0364
    gPool3p14_pool14Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0367 : BasePool := (.leaf ⟨((2975, 5950, -3230), (-6766,
    2737, -1190), (238, 3434, 6545)), 4, 1, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0368 : BasePool := (.leaf ⟨((7055, -170, -2210), (1462,
    -5185, 5066), (-1666, -5270, -4913)), 4, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0369 : BasePool := (.node gPool3p14_pool14Part0367
    gPool3p14_pool14Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0370 : BasePool := (.node gPool3p14_pool14Part0366
    gPool3p14_pool14Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0371 : BasePool := (.leaf ⟨((-6001, 4318, -170), (782,
    799,
    -7310), (-4250, -5950, -1105)), 4, 4, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0372 : BasePool := (.leaf ⟨((-5355, -4080, 3060), (5040,
    -3555, 4080), (-780, 5040, 5355)), 0, 0, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0373 : BasePool := (.node gPool3p14_pool14Part0371
    gPool3p14_pool14Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0374 : BasePool := (.leaf ⟨((5185, 4930, -1870), (-4114,
    5423, 2890), (3298, -986, 6545)), 2, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0375 : BasePool := (.leaf ⟨((-4097, -2210, -5746), (5746,
    1105, -4522), (2210, -6970, 1105)), 2, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0376 : BasePool := (.node gPool3p14_pool14Part0374
    gPool3p14_pool14Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0377 : BasePool := (.node gPool3p14_pool14Part0373
    gPool3p14_pool14Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0378 : BasePool := (.node gPool3p14_pool14Part0370
    gPool3p14_pool14Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0379 : BasePool := (.node gPool3p14_pool14Part0363
    gPool3p14_pool14Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0380 : BasePool := (.node gPool3p14_pool14Part0348
    gPool3p14_pool14Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0381 : BasePool := (.node gPool3p14_pool14Part0317
    gPool3p14_pool14Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0382 : BasePool := (.leaf ⟨((-2975, -6698, 986), (5270,
    -1615, 4930), (-4250,
    2686, 5423)), 2, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0383 : BasePool := (.leaf ⟨((-7055, -170, 2210), (-1190,
    6511, -3298), (-1870, -3502,
    -6239)), 2, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0384 : BasePool := (.node gPool3p14_pool14Part0382
    gPool3p14_pool14Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0385 : BasePool := (.leaf ⟨((-2465, -5474, -4318), (4930,
    -4607, 3026), (-4930,
    -1870, 5185)), 2, 6, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0386 : BasePool := (.leaf ⟨((-3915, -6120, 1380), (3480,
    -765, 6480), (-5220, 4080,
    3285)), 0, 0, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0387 : BasePool := (.node gPool3p14_pool14Part0385
    gPool3p14_pool14Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0388 : BasePool := (.node gPool3p14_pool14Part0384
    gPool3p14_pool14Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0389 : BasePool := (.leaf ⟨((6545, -1870, -2890), (470,
    -5665, 4730),
    (-3410, -4370, -4895)), 1, 0, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0390 : BasePool := (.leaf ⟨((-5105, -4310, -3170),
    (-4990,
    2255, 4970),
    (-1930, 5570, -4465)), 1, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0391 : BasePool := (.node gPool3p14_pool14Part0389
    gPool3p14_pool14Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0392 : BasePool := (.leaf ⟨((-7265, 1330, 370), (170,
    -1105,
    7310),
    (1370, 7190, 1055)), 1, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0393 : BasePool := (.leaf ⟨((-545, -6890, -2630), (6110,
    1055, -4030), (4130,
    -2470, 5615)), 1, 0, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0394 : BasePool := (.node gPool3p14_pool14Part0392
    gPool3p14_pool14Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0395 : BasePool := (.node gPool3p14_pool14Part0391
    gPool3p14_pool14Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0396 : BasePool := (.node gPool3p14_pool14Part0388
    gPool3p14_pool14Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0397 : BasePool := (.leaf ⟨((5615, -2470, 4130), (4030,
    -1055, -6110), (2630, 6890, 545)), 1, 0, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0398 : BasePool := (.leaf ⟨((-4145, -5630, 2410), (-2870,
    -785,
    -6770), (5410, -4730, -1745)), 1, 0, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0399 : BasePool := (.node gPool3p14_pool14Part0397
    gPool3p14_pool14Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0400 : BasePool := (.leaf ⟨((-7105, 2030, 290), (1270,
    3535, 6370), (1610, 6170, -3745)), 1, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0401 : BasePool := (.leaf ⟨((6305, 1010, 3730), (1210,
    -7295,
    -70), (3670, 670, -6385)), 2, 0, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0402 : BasePool := (.node gPool3p14_pool14Part0400
    gPool3p14_pool14Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0403 : BasePool := (.node gPool3p14_pool14Part0399
    gPool3p14_pool14Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0404 : BasePool := (.leaf ⟨((-3695, -6230, 1490),
    (-2270, -335, -7030), (5990, -3970, -1745)), 2, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0405 : BasePool := (.leaf ⟨((1265, 4030, 6070),
    (5830, -4255, 1610), (4370, 4510, -3905)), 4, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0406 : BasePool := (.node gPool3p14_pool14Part0404
    gPool3p14_pool14Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0407 : BasePool := (.leaf ⟨((7105, 50, -2050),
    (-1450, -5105, -5150), (-1450, 5350, -4895)), 4, 0, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0408 : BasePool := (.leaf ⟨((-6545, -3430, 290),
    (3230, -6335, -2030), (1190, -1670, 7105)), 4, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0409 : BasePool := (.node gPool3p14_pool14Part0407
    gPool3p14_pool14Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0410 : BasePool := (.node gPool3p14_pool14Part0406
    gPool3p14_pool14Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0411 : BasePool := (.node gPool3p14_pool14Part0403
    gPool3p14_pool14Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0412 : BasePool := (.node gPool3p14_pool14Part0396
    gPool3p14_pool14Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0413 : BasePool := (.leaf ⟨((-2305, 890, -6970), (2210,
    7055, 170), (6670, -2030, -2465)), 1, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0414 : BasePool := (.leaf ⟨((4625, -2350, 5270), (-5770,
    -1825, 4250), (-50, -6770, -2975)), 1, 0, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0415 : BasePool := (.node gPool3p14_pool14Part0413
    gPool3p14_pool14Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0416 : BasePool := (.leaf ⟨((5105, -3250, 4250), (-4250,
    1105, 5950), (-3250, -6550, -1105)), 1, 0, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0417 : BasePool := (.leaf ⟨((-6145, 3470, 2210), (2470,
    -65,
    6970), (3290, 6530, -1105)), 1, 0, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0418 : BasePool := (.node gPool3p14_pool14Part0416
    gPool3p14_pool14Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0419 : BasePool := (.node gPool3p14_pool14Part0415
    gPool3p14_pool14Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0420 : BasePool := (.leaf ⟨((-145, -6670, -3190), (230,
    3185, -6670), (7390, -230, 145)), 1, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0421 : BasePool := (.leaf ⟨((-1855, 350, -7150), (2650,
    6895, -350), (6650, -2650, -1855)), 1, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0422 : BasePool := (.node gPool3p14_pool14Part0420
    gPool3p14_pool14Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0423 : BasePool := (.leaf ⟨((3905, -790, 6230), (3890,
    -5455, -3130), (4930, 4930, -2465)), 1, 0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0424 : BasePool := (.leaf ⟨((-1745, 2410, -6770), (5410,
    -4145, -2870), (-4730, -5630, -785)), 1, 0, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0425 : BasePool := (.node gPool3p14_pool14Part0423
    gPool3p14_pool14Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0426 : BasePool := (.node gPool3p14_pool14Part0422
    gPool3p14_pool14Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0427 : BasePool := (.node gPool3p14_pool14Part0419
    gPool3p14_pool14Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0428 : BasePool := (.leaf ⟨((3535, 6370, 1270), (6170,
    -3745, 1610), (2030, 290, -7105)), 1, 0, 8,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0429 : BasePool := (.leaf ⟨((6895, 2650, -350), (350,
    -1855,
    -7150), (-2650, 6650, -1855)), 1, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0430 : BasePool := (.node gPool3p14_pool14Part0428
    gPool3p14_pool14Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0431 : BasePool := (.leaf ⟨((3505, 6490, -530), (-2690,
    895,
    -6830), (-5930, 3430, 2785)), 1, 0, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0432 : BasePool := (.leaf ⟨((-4255, 1610, -5830), (4510,
    -3905, -4370), (-4030, -6070, 1265)), 1, 0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0433 : BasePool := (.node gPool3p14_pool14Part0431
    gPool3p14_pool14Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0434 : BasePool := (.node gPool3p14_pool14Part0430
    gPool3p14_pool14Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0435 : BasePool := (.leaf ⟨((5215, 370, 5230), (4570,
    3295,
    -4790), (-2570, 6610, 2095)), 1, 0, 11,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0436 : BasePool := (.leaf ⟨((385, -470, -7370), (-3170,
    6655, -590), (6670, 3190, 145)), 1, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0437 : BasePool := (.node gPool3p14_pool14Part0435
    gPool3p14_pool14Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0438 : BasePool := (.leaf ⟨((1055, 7190, 1370), (-7310,
    1105, -170), (-370, -1330, 7265)), 1, 0, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0439 : BasePool := (.leaf ⟨((6385, 3730, 70), (3670,
    -6305,
    1210), (670, -1010, -7295)), 1, 0, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0440 : BasePool := (.node gPool3p14_pool14Part0438
    gPool3p14_pool14Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0441 : BasePool := (.node gPool3p14_pool14Part0437
    gPool3p14_pool14Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0442 : BasePool := (.node gPool3p14_pool14Part0434
    gPool3p14_pool14Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0443 : BasePool := (.node gPool3p14_pool14Part0427
    gPool3p14_pool14Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0444 : BasePool := (.node gPool3p14_pool14Part0412
    gPool3p14_pool14Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0445 : BasePool := (.leaf ⟨((-785, -4730, -5630), (-6770,
    -1745, 2410),
    (-2870, 5410, -4145)), 1, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0446 : BasePool := (.leaf ⟨((-2305, -6970, -890), (6670,
    -2465, 2030),
    (-2210, -170, 7055)), 2, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0447 : BasePool := (.node gPool3p14_pool14Part0445
    gPool3p14_pool14Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0448 : BasePool := (.leaf ⟨((-1825, -2350, -6770), (5770,
    -4625, 50),
    (-4250, -5270, 2975)), 2, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0449 : BasePool := (.leaf ⟨((7135, -230, -1930), (-530,
    -7295, -1090),
    (-1870, 1190, -7055)), 2, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0450 : BasePool := (.node gPool3p14_pool14Part0448
    gPool3p14_pool14Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0451 : BasePool := (.node gPool3p14_pool14Part0447
    gPool3p14_pool14Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0452 : BasePool := (.leaf ⟨((-5455, 3590, -3470), (4990,
    3745, -3970), (-170, -5270, -5185)), 2, 0, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0453 : BasePool := (.leaf ⟨((-4625, -50, -5770), (-5270,
    -2975, 4250), (-2350, 6770, 1825)), 2, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0454 : BasePool := (.node gPool3p14_pool14Part0452
    gPool3p14_pool14Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0455 : BasePool := (.leaf ⟨((-6545, 2290, 2570),
    (2890, 6655, 1430), (-1870, 2270, -6785)), 2, 0, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0456 : BasePool := (.leaf ⟨((-5215, -2570, -4570),
    (-5230, 2095, 4790), (-370, 6610, -3295)), 3, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0457 : BasePool := (.node gPool3p14_pool14Part0455
    gPool3p14_pool14Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0458 : BasePool := (.node gPool3p14_pool14Part0454
    gPool3p14_pool14Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0459 : BasePool := (.node gPool3p14_pool14Part0451
    gPool3p14_pool14Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0460 : BasePool := (.leaf ⟨((-6815, 2030, -2030), (2870,
    4945, -4690), (70, -5110, -5345)), 3, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0461 : BasePool := (.leaf ⟨((3745, -3970, 4990), (-5270,
    -5185, -170), (3590, -3470, -5455)), 3, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0462 : BasePool := (.node gPool3p14_pool14Part0460
    gPool3p14_pool14Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0463 : BasePool := (.leaf ⟨((-5825, 230, -4550), (3950,
    -3425, -5230), (-2270, -6550, 2575)), 3, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0464 : BasePool := (.leaf ⟨((-2785, -6830, 530), (-3430,
    895, -6490), (5930, -2690, -3505)), 3, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0465 : BasePool := (.node gPool3p14_pool14Part0463
    gPool3p14_pool14Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0466 : BasePool := (.node gPool3p14_pool14Part0462
    gPool3p14_pool14Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0467 : BasePool := (.leaf ⟨((7105, -1450, -1450), (-2050,
    -4895, -5150), (50, 5350, -5105)), 4, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0468 : BasePool := (.leaf ⟨((7055, -890, -2030), (2210,
    2305, 6670), (-170, -6970, 2465)), 4, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0469 : BasePool := (.node gPool3p14_pool14Part0467
    gPool3p14_pool14Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0470 : BasePool := (.leaf ⟨((2095, 7090, -170), (2410,
    -545,
    6970), (6670, -2030, -2465)), 1, 0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0471 : BasePool := (.leaf ⟨((7105, -1670, -1190), (-2030,
    -6335, -3230), (-290, 3430, -6545)), 1, 0, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0472 : BasePool := (.node gPool3p14_pool14Part0470
    gPool3p14_pool14Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0473 : BasePool := (.node gPool3p14_pool14Part0469
    gPool3p14_pool14Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0474 : BasePool := (.node gPool3p14_pool14Part0466
    gPool3p14_pool14Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0475 : BasePool := (.node gPool3p14_pool14Part0459
    gPool3p14_pool14Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0476 : BasePool := (.leaf ⟨((5345, -3010, 4130), (1190,
    6545, 3230), (-4970, -1670, 5215)),
    1, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0477 : BasePool := (.leaf ⟨((-6145, -1150, 3950), (3850,
    895, 6250), (-1450, 7250, -145)), 1, 0, 5,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0478 : BasePool := (.node gPool3p14_pool14Part0476
    gPool3p14_pool14Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0479 : BasePool := (.leaf ⟨((4655, -3430, 4610), (-1330,
    -6415, -3430), (5590, 1330, -4655)), 1, 0,
    10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0480 : BasePool := (.leaf ⟨((-6305, 3670, 1210), (3730,
    6385, 70), (-1010, 670, -7295)), 1, 0, 13,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0481 : BasePool := (.node gPool3p14_pool14Part0479
    gPool3p14_pool14Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0482 : BasePool := (.node gPool3p14_pool14Part0478
    gPool3p14_pool14Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0483 : BasePool := (.leaf ⟨((-2735, 3730, -5770), (5930,
    -1855, -4010), (-3470, -6110,
    -2305)), 2, 0, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0484 : BasePool := (.leaf ⟨((-5185, -1870, 4930), (-4570,
    -1855, -5510), (2630, -6910,
    145)), 2, 0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0485 : BasePool := (.node gPool3p14_pool14Part0483
    gPool3p14_pool14Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0486 : BasePool := (.leaf ⟨((3505, 6490, 530), (-2690,
    895,
    6830), (5930, -3430,
    2785)), 2, 0, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0487 : BasePool := (.leaf ⟨((-6145, 3290, 2470), (2210,
    -1105, 6970), (3470, 6530, -65)),
    2, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0488 : BasePool := (.node gPool3p14_pool14Part0486
    gPool3p14_pool14Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0489 : BasePool := (.node gPool3p14_pool14Part0485
    gPool3p14_pool14Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0490 : BasePool := (.node gPool3p14_pool14Part0482
    gPool3p14_pool14Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0491 : BasePool := (.leaf ⟨((-7055, 1090, -1930), (-1190,
    -7295, 230),
    (-1870, 530, 7135)), 2, 0, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0492 : BasePool := (.leaf ⟨((-7295, 1190, -230), (-1090,
    -7055, -1930),
    (-530, -1870, 7135)), 3, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0493 : BasePool := (.node gPool3p14_pool14Part0491
    gPool3p14_pool14Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0494 : BasePool := (.leaf ⟨((2305, 2210, 6670), (-890,
    7055,
    -2030),
    (-6970, -170, 2465)), 3, 0, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0495 : BasePool := (.leaf ⟨((7135, -1870, -530), (-1930,
    -7055, -1090), (-230,
    1190, -7295)), 3, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0496 : BasePool := (.node gPool3p14_pool14Part0494
    gPool3p14_pool14Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0497 : BasePool := (.node gPool3p14_pool14Part0493
    gPool3p14_pool14Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0498 : BasePool := (.leaf ⟨((6305, -3170, 2210), (1430,
    -2015,
    -6970), (3590, 6370, -1105)), 3, 0, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0499 : BasePool := (.leaf ⟨((1105, 7310, -170), (-5110,
    895,
    5270),
    (5230, -670, 5185)), 3, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0500 : BasePool := (.node gPool3p14_pool14Part0498
    gPool3p14_pool14Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0501 : BasePool := (.leaf ⟨((-2305, -890, -6970), (-2210,
    7055, -170),
    (6670, 2030, -2465)), 3, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0502 : BasePool := (.leaf ⟨((3535, -1270, 6370), (-2030,
    -7105, -290), (6170,
    -1610, -3745)), 3, 0, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0503 : BasePool := (.node gPool3p14_pool14Part0501
    gPool3p14_pool14Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0504 : BasePool := (.node gPool3p14_pool14Part0500
    gPool3p14_pool14Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0505 : BasePool := (.node gPool3p14_pool14Part0497
    gPool3p14_pool14Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0506 : BasePool := (.node gPool3p14_pool14Part0490
    gPool3p14_pool14Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0507 : BasePool := (.node gPool3p14_pool14Part0475
    gPool3p14_pool14Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0508 : BasePool := (.node gPool3p14_pool14Part0444
    gPool3p14_pool14Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0509 : BasePool := (.node gPool3p14_pool14Part0381
    gPool3p14_pool14Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14Part0510 : BasePool := (.node gPool3p14_pool14Part0254
    gPool3p14_pool14Part0509)

/-- Generated certificate root. -/
noncomputable def pool14 : BasePool := gPool3p14_pool14Part0510

theorem pool14_ok : poolValid 17 29 dirs17 dirs29 pool14 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
