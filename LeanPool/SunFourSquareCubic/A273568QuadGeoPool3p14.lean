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
noncomputable abbrev gPool3p14_pool14_part_0000 : BasePool := (.leaf ⟨((5087, -3950, -3634), (3950,
    6145, -1150), (3634, -1150, 6337)), 3, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0001 : BasePool := (.leaf ⟨((-6001, -4250, 782), (-1882,
    3775,
    6074), (-3890, 4730, -4145)), 3, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0002 : BasePool := (.node gPool3p14_pool14_part_0000
    gPool3p14_pool14_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0003 : BasePool := (.leaf ⟨((-5215, 5230, -370), (-2114,
    -2575, -6602), (-4798, -4550, 3311)), 3, 2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0004 : BasePool := (.leaf ⟨((6257, -350, 3926), (3730,
    -1855, -6110), (1274, 7150, -1393)), 3, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0005 : BasePool := (.node gPool3p14_pool14_part_0003
    gPool3p14_pool14_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0006 : BasePool := (.node gPool3p14_pool14_part_0002
    gPool3p14_pool14_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0007 : BasePool := (.leaf ⟨((3887, -3170,
    -5434), (3730, 6305, -1010), (5066, -2210, 4913)), 3, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0008 : BasePool := (.leaf ⟨((5423, 1450, 4814),
    (4250, -5105, -3250), (2686, 5150, -4577)), 3, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0009 : BasePool := (.node gPool3p14_pool14_part_0007
    gPool3p14_pool14_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0010 : BasePool := (.leaf ⟨((-4097, -4030,
    4654), (2210, 4255, 5630), (-5746, 4510, -1153)), 3, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0011 : BasePool := (.leaf ⟨((6913, 2030, 1666),
    (-2590, 4495, 5270), (434, -5510, 4913)), 3, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0012 : BasePool := (.node gPool3p14_pool14_part_0010
    gPool3p14_pool14_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0013 : BasePool := (.node gPool3p14_pool14_part_0009
    gPool3p14_pool14_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0014 : BasePool := (.node gPool3p14_pool14_part_0006
    gPool3p14_pool14_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0015 : BasePool := (.leaf ⟨((5809,
    -4570, 238), (3962, 5215, 3434), (-2290, -2570, 6545)), 3, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0016 : BasePool := (.leaf ⟨((-2015, 1430,
    6970), (-3194, -6655, 442), (6358, -2890, 2431)), 3, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0017 : BasePool := (.node gPool3p14_pool14_part_0015
    gPool3p14_pool14_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0018 : BasePool := (.leaf ⟨((-4097, 4250,
    -4454), (-5510, -145, 4930), (2746, 6050, 3247)), 3, 3, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0019 : BasePool := (.leaf ⟨((2641, -4930, -4838),
    (-6862, -2465, -1234), (-790, 4930, -5455)), 3, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0020 : BasePool := (.node gPool3p14_pool14_part_0018
    gPool3p14_pool14_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0021 : BasePool := (.node gPool3p14_pool14_part_0017
    gPool3p14_pool14_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0022 : BasePool := (.leaf ⟨((769, 1190,
    7258), (-3142, -6545, 1406), (6650, -3230, -175)), 3, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0023 : BasePool := (.leaf ⟨((-4097, 2210, 5746),
    (-4030, 4255, -4510), (-4654, -5630, -1153)), 3, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0024 : BasePool := (.node gPool3p14_pool14_part_0022
    gPool3p14_pool14_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0025 : BasePool := (.leaf ⟨((-3535, 6370,
    -1270), (-5326, -2015, 4718), (3718, 3170, 5551)), 3, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0026 : BasePool := (.leaf ⟨((-6719, -1210,
    2842), (-1142, 7295, 406), (-2870, -70, -6815)), 3, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0027 : BasePool := (.node gPool3p14_pool14_part_0025
    gPool3p14_pool14_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0028 : BasePool := (.node gPool3p14_pool14_part_0024
    gPool3p14_pool14_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0029 : BasePool := (.node gPool3p14_pool14_part_0021
    gPool3p14_pool14_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0030 : BasePool := (.node gPool3p14_pool14_part_0014
    gPool3p14_pool14_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0031 : BasePool := (.leaf ⟨((2527, -6490, -2486), (-3850,
    895, -6250), (5786, 3430, -3073)), 3, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0032 : BasePool := (.leaf ⟨((2575, -5230, -4550), (-5746,
    1105, -4522), (3878, 5110, -3679)), 3, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0033 : BasePool := (.node gPool3p14_pool14_part_0031
    gPool3p14_pool14_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0034 : BasePool := (.leaf ⟨((7105, 2030, -290), (526,
    -2815,
    -6818), (-1982, 6530, -2849)), 3, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0035 : BasePool := (.leaf ⟨((5729, -1190, -4522), (-1078,
    -7295, 554), (-4550, 230, -5825)), 3, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0036 : BasePool := (.node gPool3p14_pool14_part_0034
    gPool3p14_pool14_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0037 : BasePool := (.node gPool3p14_pool14_part_0033
    gPool3p14_pool14_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0038 : BasePool := (.leaf ⟨((-5615, -2470, -4130), (-314,
    -6145, 4102), (-4802, 3290, 4561)), 3, 3, 11,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0039 : BasePool := (.leaf ⟨((-6847, -2690, -754), (-1150,
    895, 7250), (-2546, 6830, -1247)), 3, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0040 : BasePool := (.node gPool3p14_pool14_part_0038
    gPool3p14_pool14_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0041 : BasePool := (.leaf ⟨((2833, -5230, -4394), (6830,
    2095, 1910), (-106, -4790, 5633)), 3, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0042 : BasePool := (.leaf ⟨((4879, 5510, -722), (4522,
    -4495, -3746), (-3230, 2030, -6335)), 3, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0043 : BasePool := (.node gPool3p14_pool14_part_0041
    gPool3p14_pool14_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0044 : BasePool := (.node gPool3p14_pool14_part_0040
    gPool3p14_pool14_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0045 : BasePool := (.node gPool3p14_pool14_part_0037
    gPool3p14_pool14_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0046 : BasePool := (.leaf ⟨((-1615, 4930, 5270), (7106,
    145,
    2042), (1258, 5510, -4769)), 3,
    3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0047 : BasePool := (.leaf ⟨((5185, 4730, -2330), (5066,
    -5375, 362), (-1462, -1850, -7009)), 3, 3, 18,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0048 : BasePool := (.node gPool3p14_pool14_part_0046
    gPool3p14_pool14_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0049 : BasePool := (.leaf ⟨((-1105, 1330, 7190), (5746,
    4655, 22), (-4522, 5590, -1729)), 3, 3, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0050 : BasePool := (.leaf ⟨((-2431, 6970, -442), (-6358,
    -2015, 3194), (2890, 1430, 6655)), 3, 3, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0051 : BasePool := (.node gPool3p14_pool14_part_0049
    gPool3p14_pool14_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0052 : BasePool := (.node gPool3p14_pool14_part_0048
    gPool3p14_pool14_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0053 : BasePool := (.leaf ⟨((2737, 230, -6866), (1190,
    -7295, 230), (-6766, -1190, -2737)), 3, 3,
    18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0054 : BasePool := (.leaf ⟨((5185, -3298, 4114), (3970,
    6239, -2), (-3470, 2210, 6145)), 3, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0055 : BasePool := (.node gPool3p14_pool14_part_0053
    gPool3p14_pool14_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0056 : BasePool := (.leaf ⟨((-7055, 170, -2210), (-1930,
    -4097, 5846), (-1090, 6154, 3953)), 3, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0057 : BasePool := (.leaf ⟨((5825, 4522, 554), (-4550,
    5729,
    1078), (230, -1190, 7295)), 3, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0058 : BasePool := (.node gPool3p14_pool14_part_0056
    gPool3p14_pool14_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0059 : BasePool := (.node gPool3p14_pool14_part_0055
    gPool3p14_pool14_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0060 : BasePool := (.node gPool3p14_pool14_part_0052
    gPool3p14_pool14_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0061 : BasePool := (.node gPool3p14_pool14_part_0045
    gPool3p14_pool14_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0062 : BasePool := (.node gPool3p14_pool14_part_0030
    gPool3p14_pool14_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0063 : BasePool := (.leaf ⟨((2785, -2686, -6302), (6830,
    1615, 2330), (530, -6698,
    3089)), 3, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0064 : BasePool := (.leaf ⟨((2015, -3194, -6358), (-1430,
    -6655, 2890), (-6970, 442,
    -2431)), 3, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0065 : BasePool := (.node gPool3p14_pool14_part_0063
    gPool3p14_pool14_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0066 : BasePool := (.leaf ⟨((5665, -3214, 3502), (4370,
    5665, -1870), (-1870, 3502,
    6239)), 3, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0067 : BasePool := (.leaf ⟨((-3745, -3590, 5270), (-6170,
    497, -4046), (1610, -6446,
    -3247)), 3, 6, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0068 : BasePool := (.node gPool3p14_pool14_part_0066
    gPool3p14_pool14_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0069 : BasePool := (.node gPool3p14_pool14_part_0065
    gPool3p14_pool14_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0070 : BasePool := (.leaf ⟨((2465, -6902, 986), (3430,
    2111,
    6202),
    (-6070, -1610, 3905)), 3, 6, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0071 : BasePool := (.leaf ⟨((4145, -6050, 950), (3890,
    3487,
    5234), (-4730,
    -2434, 5137)), 3, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0072 : BasePool := (.node gPool3p14_pool14_part_0070
    gPool3p14_pool14_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0073 : BasePool := (.leaf ⟨((5825, 4186, -1798), (-230,
    3185, 6670), (4550,
    -5198, 2639)), 3, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0074 : BasePool := (.leaf ⟨((7055, 1870, 1190), (-2030,
    3857, 5974), (890, -6026,
    4193)), 3, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0075 : BasePool := (.node gPool3p14_pool14_part_0073
    gPool3p14_pool14_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0076 : BasePool := (.node gPool3p14_pool14_part_0072
    gPool3p14_pool14_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0077 : BasePool := (.node gPool3p14_pool14_part_0069
    gPool3p14_pool14_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0078 : BasePool := (.leaf ⟨((-4975, 5038, -2134), (-2750,
    191,
    6862), (4730, 5410, 1745)), 3, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0079 : BasePool := (.leaf ⟨((7105, 50, 2050), (-290,
    7343,
    826),
    (-2030, -874, 7057)), 3, 6, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0080 : BasePool := (.node gPool3p14_pool14_part_0078
    gPool3p14_pool14_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0081 : BasePool := (.leaf ⟨((7055, 1462, -1666), (-890,
    6959, 2338),
    (2030, -2030, 6815)), 3, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0082 : BasePool := (.leaf ⟨((-145, 1450, 7250), (-7030,
    -2273, 314), (2290,
    -6886, 1423)), 3, 6, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0083 : BasePool := (.node gPool3p14_pool14_part_0081
    gPool3p14_pool14_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0084 : BasePool := (.node gPool3p14_pool14_part_0080
    gPool3p14_pool14_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0085 : BasePool := (.leaf ⟨((5105, -5150, -1450), (3170,
    1297,
    6554), (-4310, -5146, 3103)), 3, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0086 : BasePool := (.leaf ⟨((6895, -2650, -350), (1910,
    4207, 5774),
    (-1870, -5474, 4607)), 3, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0087 : BasePool := (.node gPool3p14_pool14_part_0085
    gPool3p14_pool14_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0088 : BasePool := (.leaf ⟨((-7135, -530, 1870), (-1682,
    5249,
    -4930), (-974, -5182, -5185)), 4, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0089 : BasePool := (.leaf ⟨((7057, 26, 2210), (26, 7393,
    -170),
    (-2210, 170, 7055)), 4, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0090 : BasePool := (.node gPool3p14_pool14_part_0088
    gPool3p14_pool14_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0091 : BasePool := (.node gPool3p14_pool14_part_0087
    gPool3p14_pool14_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0092 : BasePool := (.node gPool3p14_pool14_part_0084
    gPool3p14_pool14_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0093 : BasePool := (.node gPool3p14_pool14_part_0077
    gPool3p14_pool14_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0094 : BasePool := (.leaf ⟨((1057, -7174,
    -1450), (-7126, -1343, 1450), (-1670, 1190, -7105)), 4, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0095 : BasePool := (.leaf ⟨((65, 6970, 2470),
    (-1142, -2431, 6890), (7306, -442, 1055)), 4, 1, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0096 : BasePool := (.node gPool3p14_pool14_part_0094
    gPool3p14_pool14_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0097 : BasePool := (.leaf ⟨((-4415, -1870,
    5630), (-4642, -3281, -4730), (3694, -6358, 785)), 4, 1, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0098 : BasePool := (.leaf ⟨((-7391, -238, 50),
    (50, -2975, -6770), (238, -6766, 2975)), 4, 1, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0099 : BasePool := (.node gPool3p14_pool14_part_0097
    gPool3p14_pool14_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0100 : BasePool := (.node gPool3p14_pool14_part_0096
    gPool3p14_pool14_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0101 : BasePool := (.leaf ⟨((4063, -1666,
    -5950), (-6034, 463, -4250), (1330, 7190, -1105)), 4, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0102 : BasePool := (.leaf ⟨((6895, 1910, -1870),
    (1078, -6721, -2890), (-2446, 2422, -6545)), 4, 1, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0103 : BasePool := (.node gPool3p14_pool14_part_0101
    gPool3p14_pool14_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0104 : BasePool := (.leaf ⟨((-3199, 6118,
    2650), (-4390, -4145, 4270), (5018, 274, 5425)), 4, 1, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0105 : BasePool := (.leaf ⟨((-5903, -754, -4390),
    (3746, 3103, -5570), (2410, -6670, -2095)), 4, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0106 : BasePool := (.node gPool3p14_pool14_part_0104
    gPool3p14_pool14_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0107 : BasePool := (.node gPool3p14_pool14_part_0103
    gPool3p14_pool14_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0108 : BasePool := (.node gPool3p14_pool14_part_0100
    gPool3p14_pool14_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0109 : BasePool := (.leaf ⟨((-5455, -3890, 3130), (4418,
    -1601, 5710), (-2326, 6082, 3505)), 4, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0110 : BasePool := (.leaf ⟨((5615, -2630, 4030), (502,
    -5839, -4510), (4786, 3698, -4255)), 4, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0111 : BasePool := (.node gPool3p14_pool14_part_0109
    gPool3p14_pool14_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0112 : BasePool := (.leaf ⟨((5615, 2470, -4130), (-4522,
    4879, -3230), (1646, 4978, 5215)), 4, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0113 : BasePool := (.leaf ⟨((-5825, 4550, 230), (1798,
    2639,
    -6670), (-4186, -5198, -3185)), 4, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0114 : BasePool := (.node gPool3p14_pool14_part_0112
    gPool3p14_pool14_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0115 : BasePool := (.node gPool3p14_pool14_part_0111
    gPool3p14_pool14_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0116 : BasePool := (.leaf ⟨((-6337, 3634, 1150), (3634,
    5087, 3950), (1150, 3950, -6145)), 4, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0117 : BasePool := (.leaf ⟨((1423, -6886, -2290), (-314,
    2273, -7030), (7250, 1450, 145)), 4, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0118 : BasePool := (.node gPool3p14_pool14_part_0116
    gPool3p14_pool14_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0119 : BasePool := (.leaf ⟨((-6287, -166, 3890), (-1766,
    -6463, -3130), (3470, -3590, 5455)), 4, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0120 : BasePool := (.leaf ⟨((-6785, 2570, 1430), (-2938,
    -5759, -3590), (-134, -3862, 6305)), 4, 1, 16,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0121 : BasePool := (.node gPool3p14_pool14_part_0119
    gPool3p14_pool14_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0122 : BasePool := (.node gPool3p14_pool14_part_0118
    gPool3p14_pool14_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0123 : BasePool := (.node gPool3p14_pool14_part_0115
    gPool3p14_pool14_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0124 : BasePool := (.node gPool3p14_pool14_part_0108
    gPool3p14_pool14_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0125 : BasePool := (.node gPool3p14_pool14_part_0093
    gPool3p14_pool14_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0126 : BasePool := (.node gPool3p14_pool14_part_0062
    gPool3p14_pool14_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0127 : BasePool := (.leaf ⟨((6511, 170, -3502), (-2602,
    5185, -4586), (2350, 5270, 4625)), 4, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0128 : BasePool := (.leaf ⟨((4495, -4930, -3190), (2914,
    -1615,
    6602), (-5098, -5270, 961)), 4, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0129 : BasePool := (.node gPool3p14_pool14_part_0127
    gPool3p14_pool14_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0130 : BasePool := (.leaf ⟨((-799, 5950, 4318), (6082,
    2975,
    -2974), (-4130, 3230, -5215)), 4, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0131 : BasePool := (.leaf ⟨((-5423, -4930, 986), (-370,
    -1055,
    -7310), (5014, -5410, 527)), 4, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0132 : BasePool := (.node gPool3p14_pool14_part_0130
    gPool3p14_pool14_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0133 : BasePool := (.node gPool3p14_pool14_part_0129
    gPool3p14_pool14_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0134 : BasePool := (.leaf ⟨((-7295, 230, 1190), (554,
    -5825, 4522), (1078, 4550, 5729)), 4, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0135 : BasePool := (.leaf ⟨((-2849, 290, 6818), (-1982,
    -7105,
    -526), (6530, -2030, 2815)), 4, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0136 : BasePool := (.node gPool3p14_pool14_part_0134
    gPool3p14_pool14_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0137 : BasePool := (.leaf ⟨((-3793, 5710, -2774), (530,
    3505,
    6490), (6326, 3130, -2207)), 4, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0138 : BasePool := (.leaf ⟨((-6319, 2470, -2942), (-3142,
    -65, 6694),
    (2210, 6970, 1105)), 4, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0139 : BasePool := (.node gPool3p14_pool14_part_0137
    gPool3p14_pool14_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0140 : BasePool := (.node gPool3p14_pool14_part_0136
    gPool3p14_pool14_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0141 : BasePool := (.node gPool3p14_pool14_part_0133
    gPool3p14_pool14_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0142 : BasePool := (.leaf ⟨((-6049, -3590, -2282),
    (182, 3745, -6374), (4250, -5270, -2975)), 4, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0143 : BasePool := (.leaf ⟨((5215, 1670, 4970), (-1366,
    -6335, 3562), (5062, -3430, -4159)), 4, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0144 : BasePool := (.node gPool3p14_pool14_part_0142
    gPool3p14_pool14_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0145 : BasePool := (.leaf ⟨((-2927, 4790, 4814),
    (3670, -3295, 5510), (5714, 4570, -1073)), 4, 2, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0146 : BasePool := (.leaf ⟨((-5887, -290, -4466),
    (-3970, 3745, 4990), (2066, 6370, -3137)), 4, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0147 : BasePool := (.node gPool3p14_pool14_part_0145
    gPool3p14_pool14_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0148 : BasePool := (.node gPool3p14_pool14_part_0144
    gPool3p14_pool14_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0149 : BasePool := (.leaf ⟨((-2639,
    290, 6902), (5902, -3745, 2414), (3590, 6370, 1105)), 4, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0150 : BasePool := (.leaf ⟨((-3103, 6670,
    754), (-5570, -2095, -4390), (-3746, -2410, 5903)), 4, 3, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0151 : BasePool := (.node gPool3p14_pool14_part_0149
    gPool3p14_pool14_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0152 : BasePool := (.leaf ⟨((5423,
    -4250, 2686), (-1450, -5105, -5150), (4814, 3250, -4577)), 4, 3, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0153 : BasePool := (.leaf ⟨((4705,
    4730, -3190), (-5434, 4975, -638), (1738, 2750, 6641)), 4, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0154 : BasePool := (.node gPool3p14_pool14_part_0152
    gPool3p14_pool14_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0155 : BasePool := (.node gPool3p14_pool14_part_0151
    gPool3p14_pool14_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0156 : BasePool := (.node gPool3p14_pool14_part_0148
    gPool3p14_pool14_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0157 : BasePool := (.node gPool3p14_pool14_part_0141
    gPool3p14_pool14_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0158 : BasePool := (.leaf ⟨((-5713, -2030, 4234), (4130,
    -5345, 3010), (2234, 4690, 5263)), 4, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0159 : BasePool := (.leaf ⟨((-2273, 1310, 6914), (-6610,
    2095, -2570), (-2414, -6970, 527)), 4, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0160 : BasePool := (.node gPool3p14_pool14_part_0158
    gPool3p14_pool14_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0161 : BasePool := (.leaf ⟨((6655, 1430, -2890), (470,
    6127,
    4114), (3190, -3886, 5423)), 4, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0162 : BasePool := (.leaf ⟨((6655, 3194, -442), (-1430,
    2015, -6970), (-2890, 6358, 2431)), 4, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0163 : BasePool := (.node gPool3p14_pool14_part_0161
    gPool3p14_pool14_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0164 : BasePool := (.node gPool3p14_pool14_part_0160
    gPool3p14_pool14_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0165 : BasePool := (.leaf ⟨((5185, -4114, -3298), (3470,
    6145, -2210), (3970, 2, 6239)), 4, 6, 4,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0166 : BasePool := (.leaf ⟨((-1745, 6518, 3026), (5990,
    -401, 4318), (3970, 3470, -5185)), 4, 6, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0167 : BasePool := (.node gPool3p14_pool14_part_0165
    gPool3p14_pool14_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0168 : BasePool := (.leaf ⟨((-6815, -2338, -1666), (2030,
    -6959, 1462), (-2030, 890, 7055)), 4, 6, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0169 : BasePool := (.leaf ⟨((2465, -986, -6902), (-3130,
    6385, -2030), (6230, 3598, 1711)), 4, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0170 : BasePool := (.node gPool3p14_pool14_part_0168
    gPool3p14_pool14_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0171 : BasePool := (.node gPool3p14_pool14_part_0167
    gPool3p14_pool14_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0172 : BasePool := (.node gPool3p14_pool14_part_0164
    gPool3p14_pool14_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0173 : BasePool := (.leaf ⟨((6385, 2534, 2738), (-70,
    -5345,
    5110), (3730, -4438, -4591)),
    4, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0174 : BasePool := (.leaf ⟨((-3745, 3970, 4990), (290,
    5887,
    -4466), (-6370, -2066, -3137)), 4, 6,
    8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0175 : BasePool := (.node gPool3p14_pool14_part_0173
    gPool3p14_pool14_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0176 : BasePool := (.leaf ⟨((-895, -1946, 7078), (3430,
    -6415, -1330), (6490, 3122, 1679)), 4, 6,
    9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0177 : BasePool := (.leaf ⟨((-4895, 3410, 4370), (-2050,
    4303, -5654), (-5150, -4954, -1903)), 4, 6, 9,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0178 : BasePool := (.node gPool3p14_pool14_part_0176
    gPool3p14_pool14_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0179 : BasePool := (.node gPool3p14_pool14_part_0175
    gPool3p14_pool14_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0180 : BasePool := (.leaf ⟨((2735, -2378, -6446), (5930,
    4321, 922), (3470, -5510, 3505)),
    4, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0181 : BasePool := (.leaf ⟨((2255, -6182, -3374), (6790,
    2849, -682), (1870, -2890, 6545)), 4, 6,
    14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0182 : BasePool := (.node gPool3p14_pool14_part_0180
    gPool3p14_pool14_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0183 : BasePool := (.leaf ⟨((-4495, 5770, 1090), (3190,
    1247, 6554), (4930, 4454, -3247)), 4, 6,
    14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0184 : BasePool := (.leaf ⟨((-3745, -290, 6370), (3970,
    -5887, 2066), (4990, 4466, 3137)), 4, 6, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0185 : BasePool := (.node gPool3p14_pool14_part_0183
    gPool3p14_pool14_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0186 : BasePool := (.node gPool3p14_pool14_part_0182
    gPool3p14_pool14_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0187 : BasePool := (.node gPool3p14_pool14_part_0179
    gPool3p14_pool14_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0188 : BasePool := (.node gPool3p14_pool14_part_0172
    gPool3p14_pool14_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0189 : BasePool := (.node gPool3p14_pool14_part_0157
    gPool3p14_pool14_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0190 : BasePool := (.leaf ⟨((-7135, -1682, -974), (-530,
    5249,
    -5182), (1870, -4930, -5185)), 4, 6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0191 : BasePool := (.leaf ⟨((6545, 2446, 2422), (1870,
    -6895, 1910),
    (2890, -1078, -6721)), 4, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0192 : BasePool := (.node gPool3p14_pool14_part_0190
    gPool3p14_pool14_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0193 : BasePool := (.leaf ⟨((6545, 2290, -2570), (-3230,
    2177,
    -6286), (-1190, 6686, 2927)), 4, 6, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0194 : BasePool := (.leaf ⟨((-3915, -5220, -3480),
    (-5220,
    435,
    5220), (-3480, 5220, -3915)), 0, 0, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0195 : BasePool := (.node gPool3p14_pool14_part_0193
    gPool3p14_pool14_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0196 : BasePool := (.node gPool3p14_pool14_part_0192
    gPool3p14_pool14_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0197 : BasePool := (.leaf ⟨((5355, 0, -5100), (0,
    -7395, 0), (-5100, 0, -5355)), 0, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0198 : BasePool := (.leaf ⟨((765, 4080, 6120), (4080,
    -5355,
    3060),
    (6120, 3060, -2805)), 0, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0199 : BasePool := (.node gPool3p14_pool14_part_0197
    gPool3p14_pool14_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0200 : BasePool := (.leaf ⟨((-4495, -4930, 3190), (2030,
    2465, 6670),
    (-5510, 4930, -145)), 2, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0201 : BasePool := (.leaf ⟨((-4495, -3190, 4930), (5510,
    -145, 4930), (-2030,
    6670, 2465)), 2, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0202 : BasePool := (.node gPool3p14_pool14_part_0200
    gPool3p14_pool14_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0203 : BasePool := (.node gPool3p14_pool14_part_0199
    gPool3p14_pool14_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0204 : BasePool := (.node gPool3p14_pool14_part_0196
    gPool3p14_pool14_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0205 : BasePool := (.leaf ⟨((6815, 2030, -2030), (-2030,
    7105,
    290), (2030, 290, 7105)), 2, 0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0206 : BasePool := (.leaf ⟨((-6525, 0, 3480), (-2784,
    -4437,
    -5220),
    (2088, -5916, 3915)), 0, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0207 : BasePool := (.node gPool3p14_pool14_part_0205
    gPool3p14_pool14_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0208 : BasePool := (.leaf ⟨((6545, -3230, -1190), (2890,
    6545, -1870),
    (1870, 1190, 7055)), 4, 0, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0209 : BasePool := (.leaf ⟨((7055, 1870, 1190), (-1190,
    6545, -3230), (-1870,
    2890, 6545)), 3, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0210 : BasePool := (.node gPool3p14_pool14_part_0208
    gPool3p14_pool14_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0211 : BasePool := (.node gPool3p14_pool14_part_0207
    gPool3p14_pool14_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0212 : BasePool := (.leaf ⟨((6545, -3230, 1190), (2890,
    6545, 1870),
    (-1870, -1190, 7055)), 3, 0, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0213 : BasePool := (.leaf ⟨((6545, -1870, 2890), (1190,
    7055, 1870), (-3230,
    -1190, 6545)), 2, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0214 : BasePool := (.node gPool3p14_pool14_part_0212
    gPool3p14_pool14_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0215 : BasePool := (.leaf ⟨((1105, 5950, 4250), (-4250,
    -2975, 5270), (5950,
    -3230, 2975)), 2, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0216 : BasePool := (.leaf ⟨((3213, -4284, 5100), (5916,
    4437, 0), (-3060, 4080,
    5355)), 0, 4, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0217 : BasePool := (.node gPool3p14_pool14_part_0215
    gPool3p14_pool14_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0218 : BasePool := (.node gPool3p14_pool14_part_0214
    gPool3p14_pool14_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0219 : BasePool := (.node gPool3p14_pool14_part_0211
    gPool3p14_pool14_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0220 : BasePool := (.node gPool3p14_pool14_part_0204
    gPool3p14_pool14_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0221 : BasePool := (.leaf ⟨((-4437, -4284, -4080), (5916,
    -3213, -3060), (0, -5100, 5355)), 0, 4, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0222 : BasePool := (.leaf ⟨((-2805, 3060, -6120), (-6732,
    -51,
    3060), (1224, 6732, 2805)), 0, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0223 : BasePool := (.node gPool3p14_pool14_part_0221
    gPool3p14_pool14_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0224 : BasePool := (.leaf ⟨((2805, 1224, 6732), (-6120,
    -2805,
    3060), (3060, -6732, -51)), 0, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0225 : BasePool := (.leaf ⟨((-5355, 3060, 4080), (-5100,
    -3213, -4284),
    (0, -5916, 4437)), 0, 5, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0226 : BasePool := (.node gPool3p14_pool14_part_0224
    gPool3p14_pool14_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0227 : BasePool := (.node gPool3p14_pool14_part_0223
    gPool3p14_pool14_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0228 : BasePool := (.leaf ⟨((6699, 0, -3132), (0, 7395,
    0),
    (3132, 0, 6699)), 0, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0229 : BasePool := (.leaf ⟨((-4437, -4080, 4284), (0,
    5355,
    5100), (-5916, 3060,
    -3213)), 0, 2, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0230 : BasePool := (.node gPool3p14_pool14_part_0228
    gPool3p14_pool14_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0231 : BasePool := (.leaf ⟨((5355, -1428, 4896), (-3060,
    -6579, 1428), (4080,
    -3060, -5355)), 0, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0232 : BasePool := (.leaf ⟨((-6477, -1836, 3060), (-1836,
    -3723, -6120), (3060,
    -6120, 2805)), 0, 1, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0233 : BasePool := (.node gPool3p14_pool14_part_0231
    gPool3p14_pool14_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0234 : BasePool := (.node gPool3p14_pool14_part_0230
    gPool3p14_pool14_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0235 : BasePool := (.node gPool3p14_pool14_part_0227
    gPool3p14_pool14_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0236 : BasePool := (.leaf ⟨((-765, -408, -7344), (6120,
    -4131, -408), (-4080, -6120, 765)), 0, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0237 : BasePool := (.leaf ⟨((-5249, 4930, -1682), (-4118,
    -2465, 5626), (3190, 4930, 4495)), 1, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0238 : BasePool := (.node gPool3p14_pool14_part_0236
    gPool3p14_pool14_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0239 : BasePool := (.leaf ⟨((5713, -2030, 4234), (-1450,
    -7105, -1450), (4466, 290, -5887)), 1, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0240 : BasePool := (.leaf ⟨((-2465, -986, -6902), (-2030,
    7105,
    -290), (6670, 1798, -2639)), 1, 6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0241 : BasePool := (.node gPool3p14_pool14_part_0239
    gPool3p14_pool14_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0242 : BasePool := (.node gPool3p14_pool14_part_0238
    gPool3p14_pool14_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0243 : BasePool := (.leaf ⟨((-1073, -4814, -5510),
    (986, 5423, -4930), (7250, -1450, -145)), 1, 1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0244 : BasePool := (.leaf ⟨((-5423, 1450, 4814), (-4930,
    -145, -5510), (-986, -7250, 1073)), 2, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0245 : BasePool := (.node gPool3p14_pool14_part_0243
    gPool3p14_pool14_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0246 : BasePool := (.leaf ⟨((-145, 3190, 6670), (638,
    -6641, 3190), (7366, 638, -145)), 4, 1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0247 : BasePool := (.leaf ⟨((5887, -4234, -1450), (-4466,
    -5713,
    -1450), (-290, 2030, -7105)), 4, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0248 : BasePool := (.node gPool3p14_pool14_part_0246
    gPool3p14_pool14_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0249 : BasePool := (.node gPool3p14_pool14_part_0245
    gPool3p14_pool14_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0250 : BasePool := (.node gPool3p14_pool14_part_0242
    gPool3p14_pool14_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0251 : BasePool := (.node gPool3p14_pool14_part_0235
    gPool3p14_pool14_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0252 : BasePool := (.node gPool3p14_pool14_part_0220
    gPool3p14_pool14_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0253 : BasePool := (.node gPool3p14_pool14_part_0189
    gPool3p14_pool14_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0254 : BasePool := (.node gPool3p14_pool14_part_0126
    gPool3p14_pool14_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0255 : BasePool := (.leaf ⟨((5887, 4466, 290), (-4234,
    5713,
    -2030), (-1450, 1450, 7105)), 4, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0256 : BasePool := (.leaf ⟨((4495, 4930, 3190), (3190,
    -5423, 3886), (4930, -986, -5423)), 1, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0257 : BasePool := (.node gPool3p14_pool14_part_0255
    gPool3p14_pool14_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0258 : BasePool := (.leaf ⟨((-6815, 2842, 406), (2030,
    4031,
    5858), (2030, 5510, -4495)), 1, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0259 : BasePool := (.leaf ⟨((-7105, -1450, 1450), (-2030,
    5713, -4234), (-290, -4466, -5887)), 2, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0260 : BasePool := (.node gPool3p14_pool14_part_0258
    gPool3p14_pool14_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0261 : BasePool := (.node gPool3p14_pool14_part_0257
    gPool3p14_pool14_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0262 : BasePool := (.leaf ⟨((145, 1450, 7250), (6670,
    3103,
    -754), (-3190, 6554, -1247)), 2, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0263 : BasePool := (.leaf ⟨((5423, 3190, -3886), (4930,
    -4495, 3190), (-986, -4930, -5423)), 3, 2, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0264 : BasePool := (.node gPool3p14_pool14_part_0262
    gPool3p14_pool14_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0265 : BasePool := (.leaf ⟨((-3857, -5974, 2030), (-3074,
    3857, 5510), (-5510, 2030, -4495)), 4, 4, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0266 : BasePool := (.leaf ⟨((-6641, 638, -3190), (3190,
    -145, -6670), (-638, -7366, -145)), 4, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0267 : BasePool := (.node gPool3p14_pool14_part_0265
    gPool3p14_pool14_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0268 : BasePool := (.node gPool3p14_pool14_part_0264
    gPool3p14_pool14_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0269 : BasePool := (.node gPool3p14_pool14_part_0261
    gPool3p14_pool14_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0270 : BasePool := (.leaf ⟨((-4031, -2842, 5510), (-2030,
    6815, 2030), (-5858, -406,
    -4495)), 4, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0271 : BasePool := (.leaf ⟨((-4495, 3190, -4930), (1682,
    -5249, -4930), (-5626, -4118,
    2465)), 3, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0272 : BasePool := (.node gPool3p14_pool14_part_0270
    gPool3p14_pool14_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0273 : BasePool := (.leaf ⟨((2465, 6670, 2030), (-6902,
    2639, -290), (-986, -1798,
    7105)), 3, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0274 : BasePool := (.leaf ⟨((4365, 4620, -3780), (-3780,
    -1485, -6180), (-4620, 5580,
    1485)), 0, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0275 : BasePool := (.node gPool3p14_pool14_part_0273
    gPool3p14_pool14_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0276 : BasePool := (.node gPool3p14_pool14_part_0272
    gPool3p14_pool14_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0277 : BasePool := (.leaf ⟨((-1395, -7260, -180), (-7020,
    1395, -1860),
    (1860, -180, -7155)), 0, 0, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0278 : BasePool := (.leaf ⟨((3915, 5220, -3480), (-6180,
    3915, -1080),
    (1080, 3480, 6435)), 0, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0279 : BasePool := (.node gPool3p14_pool14_part_0277
    gPool3p14_pool14_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0280 : BasePool := (.leaf ⟨((2595, 6840, 1080), (6120,
    -2805, 3060),
    (3240, -180, -6645)), 0, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0281 : BasePool := (.leaf ⟨((-6645, 1800, 2700), (-1800,
    3075, -6480),
    (-2700, -6480, -2325)), 0, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0282 : BasePool := (.node gPool3p14_pool14_part_0280
    gPool3p14_pool14_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0283 : BasePool := (.node gPool3p14_pool14_part_0279
    gPool3p14_pool14_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0284 : BasePool := (.node gPool3p14_pool14_part_0276
    gPool3p14_pool14_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0285 : BasePool := (.node gPool3p14_pool14_part_0269
    gPool3p14_pool14_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0286 : BasePool := (.leaf ⟨((4495, -3190,
    4930), (-4930, -5423, 986), (3190, -3886, -5423)), 3, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0287 : BasePool := (.leaf ⟨((7105, -290, 2030),
    (-1450, -5887, 4234), (1450, -4466, -5713)), 2, 5, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0288 : BasePool := (.node gPool3p14_pool14_part_0286
    gPool3p14_pool14_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0289 : BasePool := (.leaf ⟨((-1395, -180,
    -7260), (1860, -7155, -180), (-7020, -1860, 1395)), 0, 0, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0290 : BasePool := (.leaf ⟨((6525, 2520,
    -2400), (-3480, 4725, -4500), (0, 5100, 5355)), 0, 0, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0291 : BasePool := (.node gPool3p14_pool14_part_0289
    gPool3p14_pool14_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0292 : BasePool := (.node gPool3p14_pool14_part_0288
    gPool3p14_pool14_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0293 : BasePool := (.leaf ⟨((7155,
    -1380, 1260), (1260, 7245, 780), (-1380, -540, 7245)), 0, 0, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0294 : BasePool := (.leaf ⟨((6915, 2520,
    -720), (-2520, 5835, -3780), (-720, 3780, 6315)), 0, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0295 : BasePool := (.node gPool3p14_pool14_part_0293
    gPool3p14_pool14_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0296 : BasePool := (.leaf ⟨((2595, 6840,
    -1080), (6120, -2805, -3060), (-3240, 180, -6645)), 0, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0297 : BasePool := (.leaf ⟨((4725, 4500,
    -3480), (-5100, 5355, 0), (2520, 2400, 6525)), 0, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0298 : BasePool := (.node gPool3p14_pool14_part_0296
    gPool3p14_pool14_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0299 : BasePool := (.node gPool3p14_pool14_part_0295
    gPool3p14_pool14_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0300 : BasePool := (.node gPool3p14_pool14_part_0292
    gPool3p14_pool14_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0301 : BasePool := (.leaf ⟨((-7055, -2074, 782), (1190,
    -1343, 7174), (-1870, 6970, 1615)), 4, 6, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0302 : BasePool := (.leaf ⟨((-2465, -986, -6902), (-6970,
    527, 2414), (170, 7310, -1105)), 1, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0303 : BasePool := (.node gPool3p14_pool14_part_0301
    gPool3p14_pool14_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0304 : BasePool := (.leaf ⟨((-6525, -3480, 0), (2520,
    -4725,
    5100), (-2400, 4500, 5355)), 0, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0305 : BasePool := (.leaf ⟨((-6525,
    0, 3480), (-2400, -5355, -4500), (2520, -5100, 4725)), 0, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0306 : BasePool := (.node gPool3p14_pool14_part_0304
    gPool3p14_pool14_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0307 : BasePool := (.node gPool3p14_pool14_part_0303
    gPool3p14_pool14_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0308 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4318,
    5185, -3026), (5474, 1870, -4607)), 4, 3, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0309 : BasePool := (.leaf ⟨((-7055, -170, -2210), (-1190,
    6511, 3298), (1870, 3502, -6239)), 1, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0310 : BasePool := (.node gPool3p14_pool14_part_0308
    gPool3p14_pool14_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0311 : BasePool := (.leaf ⟨((-1105, 2210, -6970), (5950,
    4369, 442), (4250, -5542, -2431)), 1, 5, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0312 : BasePool := (.leaf ⟨((7055, -1666, -1462), (-2210,
    -4913, -5066), (170, 5270, -5185)), 1, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0313 : BasePool := (.node gPool3p14_pool14_part_0311
    gPool3p14_pool14_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0314 : BasePool := (.node gPool3p14_pool14_part_0310
    gPool3p14_pool14_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0315 : BasePool := (.node gPool3p14_pool14_part_0307
    gPool3p14_pool14_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0316 : BasePool := (.node gPool3p14_pool14_part_0300
    gPool3p14_pool14_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0317 : BasePool := (.node gPool3p14_pool14_part_0285
    gPool3p14_pool14_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0318 : BasePool := (.leaf ⟨((4913, 5066, -2210), (5270,
    -5185, -170), (-1666, -1462,
    -7055)), 2, 4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0319 : BasePool := (.leaf ⟨((7055, -2210, 170), (-1666,
    -4913, 5270), (-1462, -5066,
    -5185)), 3, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0320 : BasePool := (.node gPool3p14_pool14_part_0318
    gPool3p14_pool14_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0321 : BasePool := (.leaf ⟨((4879, 3230, -4522), (3230,
    -6545, -1190), (-4522,
    -1190, -5729)), 4, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0322 : BasePool := (.leaf ⟨((-5185, -5270, -170), (-5066,
    4913, 2210), (-1462,
    1666, -7055)), 4, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0323 : BasePool := (.node gPool3p14_pool14_part_0321
    gPool3p14_pool14_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0324 : BasePool := (.node gPool3p14_pool14_part_0320
    gPool3p14_pool14_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0325 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4046,
    -3247,
    5270), (-5678, 4454, -1615)), 4, 4, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0326 : BasePool := (.leaf ⟨((-2805, -6120, 3060), (3960,
    1245, 6120),
    (-5580, 3960, 2805)), 0, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0327 : BasePool := (.node gPool3p14_pool14_part_0325
    gPool3p14_pool14_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0328 : BasePool := (.leaf ⟨((-6525, 0, -3480), (-2400,
    -5355, 4500),
    (-2520, 5100, 4725)), 0, 0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0329 : BasePool := (.leaf ⟨((-5355, -3060, 4080), (780,
    5355, 5040), (-5040,
    4080, -3555)), 0, 0, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0330 : BasePool := (.node gPool3p14_pool14_part_0328
    gPool3p14_pool14_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0331 : BasePool := (.node gPool3p14_pool14_part_0327
    gPool3p14_pool14_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0332 : BasePool := (.node gPool3p14_pool14_part_0324
    gPool3p14_pool14_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0333 : BasePool := (.leaf ⟨((4369, 5950, 442), (2210,
    -1105,
    -6970), (-5542, 4250, -2431)), 1, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0334 : BasePool := (.leaf ⟨((1105, -170, 7310), (-6902,
    -2465, 986),
    (2414, -6970, -527)), 2, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0335 : BasePool := (.node gPool3p14_pool14_part_0333
    gPool3p14_pool14_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0336 : BasePool := (.leaf ⟨((6511, -1190, -3298), (-170,
    -7055,
    2210), (-3502, -1870, -6239)), 2, 3, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0337 : BasePool := (.leaf ⟨((-5185, -1870, 4930), (-3026,
    -4607,
    -4930), (4318, -5474, 2465)), 2, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0338 : BasePool := (.node gPool3p14_pool14_part_0336
    gPool3p14_pool14_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0339 : BasePool := (.node gPool3p14_pool14_part_0335
    gPool3p14_pool14_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0340 : BasePool := (.leaf ⟨((-6165, 180, 4080),
    (-4020, 1035, -6120), (-720, -7320, -765)), 0, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0341 : BasePool := (.leaf ⟨((3915, -1080, 6180), (3480,
    6435, -1080), (-5220, 3480, 3915)), 0, 0, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0342 : BasePool := (.node gPool3p14_pool14_part_0340
    gPool3p14_pool14_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0343 : BasePool := (.leaf ⟨((5185, 1870, 4930), (3298,
    -6545, -986), (4114, 2890, -5423)), 1, 2, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0344 : BasePool := (.leaf ⟨((-2465, -6902, -986), (-6970,
    2465,
    170), (170, 986, -7327)), 1, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0345 : BasePool := (.node gPool3p14_pool14_part_0343
    gPool3p14_pool14_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0346 : BasePool := (.node gPool3p14_pool14_part_0342
    gPool3p14_pool14_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0347 : BasePool := (.node gPool3p14_pool14_part_0339
    gPool3p14_pool14_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0348 : BasePool := (.node gPool3p14_pool14_part_0332
    gPool3p14_pool14_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0349 : BasePool := (.leaf ⟨((-6545, -3434,
    238), (-1190, 2737, 6766), (-3230, 5950, -2975)), 1, 5, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0350 : BasePool := (.leaf ⟨((3281, -1870, 6358),
    (-1870, 6545, 2890), (-6358, -2890, 2431)), 2, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0351 : BasePool := (.node gPool3p14_pool14_part_0349
    gPool3p14_pool14_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0352 : BasePool := (.leaf ⟨((1343, 1190, 7174),
    (-2074, 7055, -782), (-6970, -1870, 1615)), 2, 2, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0353 : BasePool := (.leaf ⟨((-6001, 4250, -782), (170,
    -1105, -7310), (-4318, -5950, 799)), 2, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0354 : BasePool := (.node gPool3p14_pool14_part_0352
    gPool3p14_pool14_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0355 : BasePool := (.node gPool3p14_pool14_part_0351
    gPool3p14_pool14_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0356 : BasePool := (.leaf ⟨((-5185, 170,
    -5270), (-1462, 7055, 1666), (5066, 2210, -4913)), 2, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0357 : BasePool := (.leaf ⟨((7055, -1870,
    -1190), (-2210, -6239, -3298), (-170, 3502, -6511)), 2, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0358 : BasePool := (.node gPool3p14_pool14_part_0356
    gPool3p14_pool14_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0359 : BasePool := (.leaf ⟨((-2465,
    -6970, -170), (-986, 527, -7310), (6902, -2414, -1105)), 3, 1, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0360 : BasePool := (.leaf ⟨((-6545, 986,
    3298), (-2890, -5423, -4114), (1870, -4930, 5185)), 3, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0361 : BasePool := (.node gPool3p14_pool14_part_0359
    gPool3p14_pool14_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0362 : BasePool := (.node gPool3p14_pool14_part_0358
    gPool3p14_pool14_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0363 : BasePool := (.node gPool3p14_pool14_part_0355
    gPool3p14_pool14_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0364 : BasePool := (.leaf ⟨((5185, -1462, -5066), (170,
    -7055, 2210), (-5270, -1666, -4913)), 3, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0365 : BasePool := (.leaf ⟨((-799, 4318, 5950), (-782,
    -6001, 4250), (7310, -170, 1105)), 4, 1, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0366 : BasePool := (.node gPool3p14_pool14_part_0364
    gPool3p14_pool14_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0367 : BasePool := (.leaf ⟨((2975, 5950, -3230), (-6766,
    2737, -1190), (238, 3434, 6545)), 4, 1, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0368 : BasePool := (.leaf ⟨((7055, -170, -2210), (1462,
    -5185, 5066), (-1666, -5270, -4913)), 4, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0369 : BasePool := (.node gPool3p14_pool14_part_0367
    gPool3p14_pool14_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0370 : BasePool := (.node gPool3p14_pool14_part_0366
    gPool3p14_pool14_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0371 : BasePool := (.leaf ⟨((-6001, 4318, -170), (782,
    799,
    -7310), (-4250, -5950, -1105)), 4, 4, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0372 : BasePool := (.leaf ⟨((-5355, -4080, 3060), (5040,
    -3555, 4080), (-780, 5040, 5355)), 0, 0, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0373 : BasePool := (.node gPool3p14_pool14_part_0371
    gPool3p14_pool14_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0374 : BasePool := (.leaf ⟨((5185, 4930, -1870), (-4114,
    5423, 2890), (3298, -986, 6545)), 2, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0375 : BasePool := (.leaf ⟨((-4097, -2210, -5746), (5746,
    1105, -4522), (2210, -6970, 1105)), 2, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0376 : BasePool := (.node gPool3p14_pool14_part_0374
    gPool3p14_pool14_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0377 : BasePool := (.node gPool3p14_pool14_part_0373
    gPool3p14_pool14_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0378 : BasePool := (.node gPool3p14_pool14_part_0370
    gPool3p14_pool14_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0379 : BasePool := (.node gPool3p14_pool14_part_0363
    gPool3p14_pool14_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0380 : BasePool := (.node gPool3p14_pool14_part_0348
    gPool3p14_pool14_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0381 : BasePool := (.node gPool3p14_pool14_part_0317
    gPool3p14_pool14_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0382 : BasePool := (.leaf ⟨((-2975, -6698, 986), (5270,
    -1615, 4930), (-4250,
    2686, 5423)), 2, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0383 : BasePool := (.leaf ⟨((-7055, -170, 2210), (-1190,
    6511, -3298), (-1870, -3502,
    -6239)), 2, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0384 : BasePool := (.node gPool3p14_pool14_part_0382
    gPool3p14_pool14_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0385 : BasePool := (.leaf ⟨((-2465, -5474, -4318), (4930,
    -4607, 3026), (-4930,
    -1870, 5185)), 2, 6, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0386 : BasePool := (.leaf ⟨((-3915, -6120, 1380), (3480,
    -765, 6480), (-5220, 4080,
    3285)), 0, 0, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0387 : BasePool := (.node gPool3p14_pool14_part_0385
    gPool3p14_pool14_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0388 : BasePool := (.node gPool3p14_pool14_part_0384
    gPool3p14_pool14_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0389 : BasePool := (.leaf ⟨((6545, -1870, -2890), (470,
    -5665, 4730),
    (-3410, -4370, -4895)), 1, 0, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0390 : BasePool := (.leaf ⟨((-5105, -4310, -3170),
    (-4990,
    2255, 4970),
    (-1930, 5570, -4465)), 1, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0391 : BasePool := (.node gPool3p14_pool14_part_0389
    gPool3p14_pool14_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0392 : BasePool := (.leaf ⟨((-7265, 1330, 370), (170,
    -1105,
    7310),
    (1370, 7190, 1055)), 1, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0393 : BasePool := (.leaf ⟨((-545, -6890, -2630), (6110,
    1055, -4030), (4130,
    -2470, 5615)), 1, 0, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0394 : BasePool := (.node gPool3p14_pool14_part_0392
    gPool3p14_pool14_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0395 : BasePool := (.node gPool3p14_pool14_part_0391
    gPool3p14_pool14_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0396 : BasePool := (.node gPool3p14_pool14_part_0388
    gPool3p14_pool14_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0397 : BasePool := (.leaf ⟨((5615, -2470, 4130), (4030,
    -1055, -6110), (2630, 6890, 545)), 1, 0, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0398 : BasePool := (.leaf ⟨((-4145, -5630, 2410), (-2870,
    -785,
    -6770), (5410, -4730, -1745)), 1, 0, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0399 : BasePool := (.node gPool3p14_pool14_part_0397
    gPool3p14_pool14_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0400 : BasePool := (.leaf ⟨((-7105, 2030, 290), (1270,
    3535, 6370), (1610, 6170, -3745)), 1, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0401 : BasePool := (.leaf ⟨((6305, 1010, 3730), (1210,
    -7295,
    -70), (3670, 670, -6385)), 2, 0, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0402 : BasePool := (.node gPool3p14_pool14_part_0400
    gPool3p14_pool14_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0403 : BasePool := (.node gPool3p14_pool14_part_0399
    gPool3p14_pool14_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0404 : BasePool := (.leaf ⟨((-3695, -6230, 1490),
    (-2270, -335, -7030), (5990, -3970, -1745)), 2, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0405 : BasePool := (.leaf ⟨((1265, 4030, 6070),
    (5830, -4255, 1610), (4370, 4510, -3905)), 4, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0406 : BasePool := (.node gPool3p14_pool14_part_0404
    gPool3p14_pool14_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0407 : BasePool := (.leaf ⟨((7105, 50, -2050),
    (-1450, -5105, -5150), (-1450, 5350, -4895)), 4, 0, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0408 : BasePool := (.leaf ⟨((-6545, -3430, 290),
    (3230, -6335, -2030), (1190, -1670, 7105)), 4, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0409 : BasePool := (.node gPool3p14_pool14_part_0407
    gPool3p14_pool14_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0410 : BasePool := (.node gPool3p14_pool14_part_0406
    gPool3p14_pool14_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0411 : BasePool := (.node gPool3p14_pool14_part_0403
    gPool3p14_pool14_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0412 : BasePool := (.node gPool3p14_pool14_part_0396
    gPool3p14_pool14_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0413 : BasePool := (.leaf ⟨((-2305, 890, -6970), (2210,
    7055, 170), (6670, -2030, -2465)), 1, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0414 : BasePool := (.leaf ⟨((4625, -2350, 5270), (-5770,
    -1825, 4250), (-50, -6770, -2975)), 1, 0, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0415 : BasePool := (.node gPool3p14_pool14_part_0413
    gPool3p14_pool14_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0416 : BasePool := (.leaf ⟨((5105, -3250, 4250), (-4250,
    1105, 5950), (-3250, -6550, -1105)), 1, 0, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0417 : BasePool := (.leaf ⟨((-6145, 3470, 2210), (2470,
    -65,
    6970), (3290, 6530, -1105)), 1, 0, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0418 : BasePool := (.node gPool3p14_pool14_part_0416
    gPool3p14_pool14_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0419 : BasePool := (.node gPool3p14_pool14_part_0415
    gPool3p14_pool14_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0420 : BasePool := (.leaf ⟨((-145, -6670, -3190), (230,
    3185, -6670), (7390, -230, 145)), 1, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0421 : BasePool := (.leaf ⟨((-1855, 350, -7150), (2650,
    6895, -350), (6650, -2650, -1855)), 1, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0422 : BasePool := (.node gPool3p14_pool14_part_0420
    gPool3p14_pool14_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0423 : BasePool := (.leaf ⟨((3905, -790, 6230), (3890,
    -5455, -3130), (4930, 4930, -2465)), 1, 0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0424 : BasePool := (.leaf ⟨((-1745, 2410, -6770), (5410,
    -4145, -2870), (-4730, -5630, -785)), 1, 0, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0425 : BasePool := (.node gPool3p14_pool14_part_0423
    gPool3p14_pool14_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0426 : BasePool := (.node gPool3p14_pool14_part_0422
    gPool3p14_pool14_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0427 : BasePool := (.node gPool3p14_pool14_part_0419
    gPool3p14_pool14_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0428 : BasePool := (.leaf ⟨((3535, 6370, 1270), (6170,
    -3745, 1610), (2030, 290, -7105)), 1, 0, 8,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0429 : BasePool := (.leaf ⟨((6895, 2650, -350), (350,
    -1855,
    -7150), (-2650, 6650, -1855)), 1, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0430 : BasePool := (.node gPool3p14_pool14_part_0428
    gPool3p14_pool14_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0431 : BasePool := (.leaf ⟨((3505, 6490, -530), (-2690,
    895,
    -6830), (-5930, 3430, 2785)), 1, 0, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0432 : BasePool := (.leaf ⟨((-4255, 1610, -5830), (4510,
    -3905, -4370), (-4030, -6070, 1265)), 1, 0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0433 : BasePool := (.node gPool3p14_pool14_part_0431
    gPool3p14_pool14_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0434 : BasePool := (.node gPool3p14_pool14_part_0430
    gPool3p14_pool14_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0435 : BasePool := (.leaf ⟨((5215, 370, 5230), (4570,
    3295,
    -4790), (-2570, 6610, 2095)), 1, 0, 11,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0436 : BasePool := (.leaf ⟨((385, -470, -7370), (-3170,
    6655, -590), (6670, 3190, 145)), 1, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0437 : BasePool := (.node gPool3p14_pool14_part_0435
    gPool3p14_pool14_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0438 : BasePool := (.leaf ⟨((1055, 7190, 1370), (-7310,
    1105, -170), (-370, -1330, 7265)), 1, 0, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0439 : BasePool := (.leaf ⟨((6385, 3730, 70), (3670,
    -6305,
    1210), (670, -1010, -7295)), 1, 0, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0440 : BasePool := (.node gPool3p14_pool14_part_0438
    gPool3p14_pool14_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0441 : BasePool := (.node gPool3p14_pool14_part_0437
    gPool3p14_pool14_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0442 : BasePool := (.node gPool3p14_pool14_part_0434
    gPool3p14_pool14_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0443 : BasePool := (.node gPool3p14_pool14_part_0427
    gPool3p14_pool14_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0444 : BasePool := (.node gPool3p14_pool14_part_0412
    gPool3p14_pool14_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0445 : BasePool := (.leaf ⟨((-785, -4730, -5630), (-6770,
    -1745, 2410),
    (-2870, 5410, -4145)), 1, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0446 : BasePool := (.leaf ⟨((-2305, -6970, -890), (6670,
    -2465, 2030),
    (-2210, -170, 7055)), 2, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0447 : BasePool := (.node gPool3p14_pool14_part_0445
    gPool3p14_pool14_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0448 : BasePool := (.leaf ⟨((-1825, -2350, -6770), (5770,
    -4625, 50),
    (-4250, -5270, 2975)), 2, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0449 : BasePool := (.leaf ⟨((7135, -230, -1930), (-530,
    -7295, -1090),
    (-1870, 1190, -7055)), 2, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0450 : BasePool := (.node gPool3p14_pool14_part_0448
    gPool3p14_pool14_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0451 : BasePool := (.node gPool3p14_pool14_part_0447
    gPool3p14_pool14_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0452 : BasePool := (.leaf ⟨((-5455, 3590, -3470), (4990,
    3745, -3970), (-170, -5270, -5185)), 2, 0, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0453 : BasePool := (.leaf ⟨((-4625, -50, -5770), (-5270,
    -2975, 4250), (-2350, 6770, 1825)), 2, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0454 : BasePool := (.node gPool3p14_pool14_part_0452
    gPool3p14_pool14_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0455 : BasePool := (.leaf ⟨((-6545, 2290, 2570),
    (2890, 6655, 1430), (-1870, 2270, -6785)), 2, 0, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0456 : BasePool := (.leaf ⟨((-5215, -2570, -4570),
    (-5230, 2095, 4790), (-370, 6610, -3295)), 3, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0457 : BasePool := (.node gPool3p14_pool14_part_0455
    gPool3p14_pool14_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0458 : BasePool := (.node gPool3p14_pool14_part_0454
    gPool3p14_pool14_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0459 : BasePool := (.node gPool3p14_pool14_part_0451
    gPool3p14_pool14_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0460 : BasePool := (.leaf ⟨((-6815, 2030, -2030), (2870,
    4945, -4690), (70, -5110, -5345)), 3, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0461 : BasePool := (.leaf ⟨((3745, -3970, 4990), (-5270,
    -5185, -170), (3590, -3470, -5455)), 3, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0462 : BasePool := (.node gPool3p14_pool14_part_0460
    gPool3p14_pool14_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0463 : BasePool := (.leaf ⟨((-5825, 230, -4550), (3950,
    -3425, -5230), (-2270, -6550, 2575)), 3, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0464 : BasePool := (.leaf ⟨((-2785, -6830, 530), (-3430,
    895, -6490), (5930, -2690, -3505)), 3, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0465 : BasePool := (.node gPool3p14_pool14_part_0463
    gPool3p14_pool14_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0466 : BasePool := (.node gPool3p14_pool14_part_0462
    gPool3p14_pool14_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0467 : BasePool := (.leaf ⟨((7105, -1450, -1450), (-2050,
    -4895, -5150), (50, 5350, -5105)), 4, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0468 : BasePool := (.leaf ⟨((7055, -890, -2030), (2210,
    2305, 6670), (-170, -6970, 2465)), 4, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0469 : BasePool := (.node gPool3p14_pool14_part_0467
    gPool3p14_pool14_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0470 : BasePool := (.leaf ⟨((2095, 7090, -170), (2410,
    -545,
    6970), (6670, -2030, -2465)), 1, 0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0471 : BasePool := (.leaf ⟨((7105, -1670, -1190), (-2030,
    -6335, -3230), (-290, 3430, -6545)), 1, 0, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0472 : BasePool := (.node gPool3p14_pool14_part_0470
    gPool3p14_pool14_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0473 : BasePool := (.node gPool3p14_pool14_part_0469
    gPool3p14_pool14_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0474 : BasePool := (.node gPool3p14_pool14_part_0466
    gPool3p14_pool14_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0475 : BasePool := (.node gPool3p14_pool14_part_0459
    gPool3p14_pool14_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0476 : BasePool := (.leaf ⟨((5345, -3010, 4130), (1190,
    6545, 3230), (-4970, -1670, 5215)),
    1, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0477 : BasePool := (.leaf ⟨((-6145, -1150, 3950), (3850,
    895, 6250), (-1450, 7250, -145)), 1, 0, 5,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0478 : BasePool := (.node gPool3p14_pool14_part_0476
    gPool3p14_pool14_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0479 : BasePool := (.leaf ⟨((4655, -3430, 4610), (-1330,
    -6415, -3430), (5590, 1330, -4655)), 1, 0,
    10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0480 : BasePool := (.leaf ⟨((-6305, 3670, 1210), (3730,
    6385, 70), (-1010, 670, -7295)), 1, 0, 13,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0481 : BasePool := (.node gPool3p14_pool14_part_0479
    gPool3p14_pool14_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0482 : BasePool := (.node gPool3p14_pool14_part_0478
    gPool3p14_pool14_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0483 : BasePool := (.leaf ⟨((-2735, 3730, -5770), (5930,
    -1855, -4010), (-3470, -6110,
    -2305)), 2, 0, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0484 : BasePool := (.leaf ⟨((-5185, -1870, 4930), (-4570,
    -1855, -5510), (2630, -6910,
    145)), 2, 0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0485 : BasePool := (.node gPool3p14_pool14_part_0483
    gPool3p14_pool14_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0486 : BasePool := (.leaf ⟨((3505, 6490, 530), (-2690,
    895,
    6830), (5930, -3430,
    2785)), 2, 0, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0487 : BasePool := (.leaf ⟨((-6145, 3290, 2470), (2210,
    -1105, 6970), (3470, 6530, -65)),
    2, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0488 : BasePool := (.node gPool3p14_pool14_part_0486
    gPool3p14_pool14_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0489 : BasePool := (.node gPool3p14_pool14_part_0485
    gPool3p14_pool14_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0490 : BasePool := (.node gPool3p14_pool14_part_0482
    gPool3p14_pool14_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0491 : BasePool := (.leaf ⟨((-7055, 1090, -1930), (-1190,
    -7295, 230),
    (-1870, 530, 7135)), 2, 0, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0492 : BasePool := (.leaf ⟨((-7295, 1190, -230), (-1090,
    -7055, -1930),
    (-530, -1870, 7135)), 3, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0493 : BasePool := (.node gPool3p14_pool14_part_0491
    gPool3p14_pool14_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0494 : BasePool := (.leaf ⟨((2305, 2210, 6670), (-890,
    7055,
    -2030),
    (-6970, -170, 2465)), 3, 0, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0495 : BasePool := (.leaf ⟨((7135, -1870, -530), (-1930,
    -7055, -1090), (-230,
    1190, -7295)), 3, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0496 : BasePool := (.node gPool3p14_pool14_part_0494
    gPool3p14_pool14_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0497 : BasePool := (.node gPool3p14_pool14_part_0493
    gPool3p14_pool14_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0498 : BasePool := (.leaf ⟨((6305, -3170, 2210), (1430,
    -2015,
    -6970), (3590, 6370, -1105)), 3, 0, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0499 : BasePool := (.leaf ⟨((1105, 7310, -170), (-5110,
    895,
    5270),
    (5230, -670, 5185)), 3, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0500 : BasePool := (.node gPool3p14_pool14_part_0498
    gPool3p14_pool14_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0501 : BasePool := (.leaf ⟨((-2305, -890, -6970), (-2210,
    7055, -170),
    (6670, 2030, -2465)), 3, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0502 : BasePool := (.leaf ⟨((3535, -1270, 6370), (-2030,
    -7105, -290), (6170,
    -1610, -3745)), 3, 0, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0503 : BasePool := (.node gPool3p14_pool14_part_0501
    gPool3p14_pool14_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0504 : BasePool := (.node gPool3p14_pool14_part_0500
    gPool3p14_pool14_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0505 : BasePool := (.node gPool3p14_pool14_part_0497
    gPool3p14_pool14_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0506 : BasePool := (.node gPool3p14_pool14_part_0490
    gPool3p14_pool14_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0507 : BasePool := (.node gPool3p14_pool14_part_0475
    gPool3p14_pool14_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0508 : BasePool := (.node gPool3p14_pool14_part_0444
    gPool3p14_pool14_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0509 : BasePool := (.node gPool3p14_pool14_part_0381
    gPool3p14_pool14_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p14_pool14_part_0510 : BasePool := (.node gPool3p14_pool14_part_0254
    gPool3p14_pool14_part_0509)

/-- Generated certificate root. -/
noncomputable def pool14 : BasePool := gPool3p14_pool14_part_0510

theorem pool14_ok : poolValid 17 29 dirs17 dirs29 pool14 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
