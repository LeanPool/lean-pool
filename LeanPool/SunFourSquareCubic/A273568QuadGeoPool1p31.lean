/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p31 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool31` for the quad geo pool1p31 case. -/
noncomputable abbrev gPool1p31_pool31Part0000 : BasePool := (.leaf ⟨((2995, -3080, 2240), (3080,
    3635, 880), (-2240, 880, 4205)), 2, 0, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0001 : BasePool := (.leaf ⟨((1955, 3860, -2180), (-340,
    -2245,
    -4280), (-4420, 1880, -635)), 2, 0, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0002 : BasePool := (.node gPool1p31_pool31Part0000
    gPool1p31_pool31Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0003 : BasePool := (.leaf ⟨((4767, -810, 306), (-594,
    -4305,
    -2142), (630, 2070, -4335)), 0, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0004 : BasePool := (.leaf ⟨((59, 4820, 488), (212, 485,
    -4816), (-4840,
    80, -205)), 1, 3, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0005 : BasePool := (.node gPool1p31_pool31Part0003
    gPool1p31_pool31Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0006 : BasePool := (.node gPool1p31_pool31Part0002
    gPool1p31_pool31Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0007 : BasePool := (.leaf ⟨((-3421, 3428, 140), (-3020,
    -2915, -2420),
    (-1628, -1796, 4195)), 1, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0008 : BasePool := (.leaf ⟨((851, 4232, -2200), (2840,
    -2245, -3220),
    (-3832, -724, -2875)), 1, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0009 : BasePool := (.node gPool1p31_pool31Part0007
    gPool1p31_pool31Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0010 : BasePool := (.leaf ⟨((4165, -2444, -392), (-2380,
    -4165,
    680), (-680, -392, -4781)), 1, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0011 : BasePool := (.leaf ⟨((1955, -4420, -340), (1780,
    1123, -4364),
    (4060, 1636, 2077)), 1, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0012 : BasePool := (.node gPool1p31_pool31Part0010
    gPool1p31_pool31Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0013 : BasePool := (.node gPool1p31_pool31Part0009
    gPool1p31_pool31Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0014 : BasePool := (.node gPool1p31_pool31Part0006
    gPool1p31_pool31Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0015 : BasePool := (.leaf ⟨((3805, -2972, -404), (340,
    -221, 4828), (-2980, -3820, 35)), 1, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0016 : BasePool := (.leaf ⟨((-805, 4580, 1360), (4324,
    1285,
    -1768), (-2032, 920, -4301)), 2, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0017 : BasePool := (.node gPool1p31_pool31Part0015
    gPool1p31_pool31Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0018 : BasePool := (.leaf ⟨((485, 80, -4820), (-4816,
    -205,
    -488), (-212, 4840, 59)), 2, 2, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0019 : BasePool := (.leaf ⟨((3763, -2720, -1384), (-640,
    1445, -4580),
    (2984, 3740, 763)), 2, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0020 : BasePool := (.node gPool1p31_pool31Part0018
    gPool1p31_pool31Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0021 : BasePool := (.node gPool1p31_pool31Part0017
    gPool1p31_pool31Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0022 : BasePool := (.leaf ⟨((1445, -1360, 4420), (4048,
    2611,
    -520), (-2236, 3848, 1915)), 2, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0023 : BasePool := (.leaf ⟨((-4763, -116, -880), (-884,
    187,
    4760),
    (-80, 4840, -205)), 2, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0024 : BasePool := (.node gPool1p31_pool31Part0022
    gPool1p31_pool31Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0025 : BasePool := (.leaf ⟨((-1445, -3740, 2720), (3428,
    -2779, -2000),
    (3104, 1328, 3475)), 2, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0026 : BasePool := (.leaf ⟨((-95, -3230, 3610), (950,
    -3553,
    -3154), (4750,
    646, 703)), 1, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0027 : BasePool := (.node gPool1p31_pool31Part0025
    gPool1p31_pool31Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0028 : BasePool := (.node gPool1p31_pool31Part0024
    gPool1p31_pool31Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0029 : BasePool := (.node gPool1p31_pool31Part0021
    gPool1p31_pool31Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0030 : BasePool := (.node gPool1p31_pool31Part0014
    gPool1p31_pool31Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0031 : BasePool := (.leaf ⟨((635, -4420, 1880), (-2116,
    1445, 4112), (-4312, -1360, -1741)), 1, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0032 : BasePool := (.leaf ⟨((-1885, -4420, -620), (4396,
    -1955, 572), (-772, -340, 4771)), 2, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0033 : BasePool := (.node gPool1p31_pool31Part0031
    gPool1p31_pool31Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0034 : BasePool := (.leaf ⟨((1285, -4520, 1180), (-4216,
    -595, 2312), (-2012, -1640, -4091)), 1, 2, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0035 : BasePool := (.leaf ⟨((4261, -2240, -548), (2048,
    4205,
    -1264), (1060, 880, 4645)), 1, 3, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0036 : BasePool := (.node gPool1p31_pool31Part0034
    gPool1p31_pool31Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0037 : BasePool := (.node gPool1p31_pool31Part0033
    gPool1p31_pool31Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0038 : BasePool := (.leaf ⟨((-4315, 880, 2020), (-1936,
    -3635, -2552), (1052, -3080, 3589)), 4, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0039 : BasePool := (.leaf ⟨((3035, 2980, 2320), (2620,
    -3805,
    1460), (2720, 340, -3995)), 4, 0, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0040 : BasePool := (.node gPool1p31_pool31Part0038
    gPool1p31_pool31Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0041 : BasePool := (.leaf ⟨((4709, -340, 1088), (212,
    4805,
    584), (-1120, -520, 4685)), 1, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0042 : BasePool := (.leaf ⟨((1309, 2380, -4012), (1988,
    3485, 2716),
    (4220, -2380, -35)), 2, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0043 : BasePool := (.node gPool1p31_pool31Part0041
    gPool1p31_pool31Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0044 : BasePool := (.node gPool1p31_pool31Part0040
    gPool1p31_pool31Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0045 : BasePool := (.node gPool1p31_pool31Part0037
    gPool1p31_pool31Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0046 : BasePool := (.leaf ⟨((-2125, 2720, 3400),
    (-3904, 485, -2828), (-1928, -3980, 1979)), 2, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0047 : BasePool := (.leaf ⟨((4685, 1120, 520), (-256,
    -1115, 4708), (1208, -4580, -1019)), 4, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0048 : BasePool := (.node gPool1p31_pool31Part0046
    gPool1p31_pool31Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0049 : BasePool := (.leaf ⟨((2945, -3838, 266),
    (-3610, -2641, 1862), (-1330, -1330, -4465)), 1, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0050 : BasePool := (.leaf ⟨((-1071, 3978, -2550),
    (3522, -1071, -3150), (-3150, -2550, -2655)), 0, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0051 : BasePool := (.node gPool1p31_pool31Part0049
    gPool1p31_pool31Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0052 : BasePool := (.node gPool1p31_pool31Part0048
    gPool1p31_pool31Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0053 : BasePool := (.leaf ⟨((-1935,
    4386, -702), (-1530, -1377, -4386), (-4170, -1530, 1935)), 0, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0054 : BasePool := (.leaf ⟨((2655, 3930,
    990), (-4050, 2529, 822), (150, -1278, 4671)), 0, 5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0055 : BasePool := (.node gPool1p31_pool31Part0053
    gPool1p31_pool31Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0056 : BasePool := (.leaf ⟨((-2125, 2720,
    -3400), (-1024, 3365, 3332), (4232, 2180, -901)), 1, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0057 : BasePool := (.leaf ⟨((2845, -2180, -3260),
    (-2284, -4195, 812), (-3188, 1060, -3491)), 1, 3, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0058 : BasePool := (.node gPool1p31_pool31Part0056
    gPool1p31_pool31Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0059 : BasePool := (.node gPool1p31_pool31Part0055
    gPool1p31_pool31Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0060 : BasePool := (.node gPool1p31_pool31Part0052
    gPool1p31_pool31Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0061 : BasePool := (.node gPool1p31_pool31Part0045
    gPool1p31_pool31Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0062 : BasePool := (.node gPool1p31_pool31Part0030
    gPool1p31_pool31Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0063 : BasePool := (.leaf ⟨((805, -3332, 3424), (1660,
    3451,
    2968), (-4480, 680, 1715)), 1, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0064 : BasePool := (.leaf ⟨((-3245, 2536, -2552), (1720,
    -1925, -4100), (-3160, -3652, 389)), 1, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0065 : BasePool := (.node gPool1p31_pool31Part0063
    gPool1p31_pool31Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0066 : BasePool := (.leaf ⟨((-221, 340, -4828), (2972,
    -3805, -404), (-3820, -2980, -35)), 2, 2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0067 : BasePool := (.leaf ⟨((389, -3160, 3652), (-2552,
    -3245, -2536), (4100, -1720, -1925)), 2, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0068 : BasePool := (.node gPool1p31_pool31Part0066
    gPool1p31_pool31Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0069 : BasePool := (.node gPool1p31_pool31Part0065
    gPool1p31_pool31Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0070 : BasePool := (.leaf ⟨((2963, -3280, 1984), (1360,
    -1445, -4420), (3584, 3260, 37)), 2, 2, 16,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0071 : BasePool := (.leaf ⟨((1915, -1220, 4280), (-1796,
    -4475, -472), (4072, -1400, -2221)), 2, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0072 : BasePool := (.node gPool1p31_pool31Part0070
    gPool1p31_pool31Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0073 : BasePool := (.leaf ⟨((-3131, -3500, -1192), (3692,
    -2875, -1256), (200, -1720, 4525)), 2, 3, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0074 : BasePool := (.leaf ⟨((3635, -880, -3080), (-2992,
    731, -3740), (1144, 4708, 5)), 2, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0075 : BasePool := (.node gPool1p31_pool31Part0073
    gPool1p31_pool31Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0076 : BasePool := (.node gPool1p31_pool31Part0072
    gPool1p31_pool31Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0077 : BasePool := (.node gPool1p31_pool31Part0069
    gPool1p31_pool31Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0078 : BasePool := (.leaf ⟨((-2915, 3820, 620), (-3868,
    -2851, -620), (-124, -868, 4765)), 2, 4,
    16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0079 : BasePool := (.leaf ⟨((3043, 2924, -2380), (-3524,
    3293, -460), (1340, 2020, 4195)), 4, 1, 12,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0080 : BasePool := (.node gPool1p31_pool31Part0078
    gPool1p31_pool31Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0081 : BasePool := (.leaf ⟨((4315, 2180, 320), (-1916,
    3365,
    2912), (1088, -2720, 3859)), 4, 2, 9,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0082 : BasePool := (.leaf ⟨((-2011, 700, -4352), (-1852,
    -4475, 136), (-4000, 1720, 2125)), 4, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0083 : BasePool := (.node gPool1p31_pool31Part0081
    gPool1p31_pool31Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0084 : BasePool := (.node gPool1p31_pool31Part0080
    gPool1p31_pool31Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0085 : BasePool := (.leaf ⟨((-4435, -824, 1768), (-1880,
    635, -4420), (520, -4732, -901)), 4, 5, 1,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0086 : BasePool := (.leaf ⟨((-3875, -2452, -1564), (2300,
    -989, -4148), (1780, -4060, 1955)), 4, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0087 : BasePool := (.node gPool1p31_pool31Part0085
    gPool1p31_pool31Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0088 : BasePool := (.leaf ⟨((3805, -340, -2980), (1220,
    4573, 1036), (2740, -1564, 3677)), 4, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0089 : BasePool := (.leaf ⟨((-1551, -4590, -18), (810,
    -255,
    -4770), (4518, -1530, 849)), 0, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0090 : BasePool := (.node gPool1p31_pool31Part0088
    gPool1p31_pool31Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0091 : BasePool := (.node gPool1p31_pool31Part0087
    gPool1p31_pool31Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0092 : BasePool := (.node gPool1p31_pool31Part0084
    gPool1p31_pool31Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0093 : BasePool := (.node gPool1p31_pool31Part0077
    gPool1p31_pool31Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0094 : BasePool := (.leaf ⟨((-4645, -640, -1220), (-1360,
    1445, 4420), (-220, 4580,
    -1565)), 2, 0, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0095 : BasePool := (.leaf ⟨((-1445, -4352, 1564), (2720,
    -2125, -3400), (3740, -136,
    3077)), 1, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0096 : BasePool := (.node gPool1p31_pool31Part0094
    gPool1p31_pool31Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0097 : BasePool := (.leaf ⟨((-1445, -4540, -880), (-3740,
    605, 3020), (-2720, 1580,
    -3685)), 4, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0098 : BasePool := (.leaf ⟨((-3365, 1180, 3280), (2180,
    -2845, 3260), (2720, 3740, 1445)),
    1, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0099 : BasePool := (.node gPool1p31_pool31Part0097
    gPool1p31_pool31Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0100 : BasePool := (.node gPool1p31_pool31Part0096
    gPool1p31_pool31Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0101 : BasePool := (.leaf ⟨((-3485, -980, -3220), (-2380,
    3995, 1360), (2380, 2560,
    -3355)), 2, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0102 : BasePool := (.leaf ⟨((-4239, -1998, 1230), (-2202,
    2511, -3510), (810, -3630,
    -3105)), 0, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0103 : BasePool := (.node gPool1p31_pool31Part0101
    gPool1p31_pool31Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0104 : BasePool := (.leaf ⟨((-1075, -4720, -200), (1264,
    -485, 4652), (-4552,
    980, 1339)), 2, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0105 : BasePool := (.leaf ⟨((-1307, 224, -4660), (3776,
    2893, -920), (2740, -3880,
    -955)), 4, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0106 : BasePool := (.node gPool1p31_pool31Part0104
    gPool1p31_pool31Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0107 : BasePool := (.node gPool1p31_pool31Part0103
    gPool1p31_pool31Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0108 : BasePool := (.node gPool1p31_pool31Part0100
    gPool1p31_pool31Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0109 : BasePool := (.leaf ⟨((-2033, 4294, 950), (-494,
    817,
    -4750),
    (-4370, -2090, 95)), 2, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0110 : BasePool := (.leaf ⟨((817, -4750, 494), (2090,
    -95,
    -4370), (4294, 950,
    2033)), 4, 3, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0111 : BasePool := (.node gPool1p31_pool31Part0109
    gPool1p31_pool31Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0112 : BasePool := (.leaf ⟨((-901, -3400, 3332), (-4760,
    595, -680), (68, -3400,
    -3451)), 1, 2, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0113 : BasePool := (.leaf ⟨((-3743, -950, -2926), (-1330,
    4655, 190), (2774, 950, -3857)),
    2, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0114 : BasePool := (.node gPool1p31_pool31Part0112
    gPool1p31_pool31Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0115 : BasePool := (.node gPool1p31_pool31Part0111
    gPool1p31_pool31Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0116 : BasePool := (.leaf ⟨((-3663, -3066, -810), (-3150,
    3375, 1470), (-366, 1638,
    -4545)), 0, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0117 : BasePool := (.leaf ⟨((2845, -3740, 1180), (-212,
    1309, 4660), (-3916, -2788, 605)),
    1, 1, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0118 : BasePool := (.node gPool1p31_pool31Part0116
    gPool1p31_pool31Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0119 : BasePool := (.leaf ⟨((901, 1768, 4420), (-3640,
    3155,
    -520), (-3068, -3224, 1915)),
    1, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0120 : BasePool := (.leaf ⟨((4429, -128, 1960), (1760,
    2405,
    -3820), (-872, 4204, 2245)), 1, 1, 13,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0121 : BasePool := (.node gPool1p31_pool31Part0119
    gPool1p31_pool31Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0122 : BasePool := (.node gPool1p31_pool31Part0118
    gPool1p31_pool31Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0123 : BasePool := (.node gPool1p31_pool31Part0115
    gPool1p31_pool31Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0124 : BasePool := (.node gPool1p31_pool31Part0108
    gPool1p31_pool31Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0125 : BasePool := (.node gPool1p31_pool31Part0093
    gPool1p31_pool31Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0126 : BasePool := (.node gPool1p31_pool31Part0062
    gPool1p31_pool31Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0127 : BasePool := (.leaf ⟨((-4709, 340, -1088), (812,
    -2245, -4216), (-800, -4280, 2125)), 1, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0128 : BasePool := (.leaf ⟨((1445, -2020, 4160), (-3740,
    2053,
    2296), (-2720, -3896, -947)), 1, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0129 : BasePool := (.node gPool1p31_pool31Part0127
    gPool1p31_pool31Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0130 : BasePool := (.leaf ⟨((2845, -2180, 3260), (-2284,
    -4195, -812), (3188, -1060, -3491)), 2, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0131 : BasePool := (.leaf ⟨((-3035, -2980, -2320), (-604,
    -2555, 4072), (-3728, 2840, 1229)), 4, 3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0132 : BasePool := (.node gPool1p31_pool31Part0130
    gPool1p31_pool31Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0133 : BasePool := (.node gPool1p31_pool31Part0129
    gPool1p31_pool31Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0134 : BasePool := (.leaf ⟨((-2765, -2728,
    -2896), (3880, -2629, -1228), (-880, -3020, 3685)), 4, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0135 : BasePool := (.leaf ⟨((-275, 4832, 224),
    (-4000, -101, -2732), (-2720, -340, 3995)), 4, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0136 : BasePool := (.node gPool1p31_pool31Part0134
    gPool1p31_pool31Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0137 : BasePool := (.leaf ⟨((-3245, 1720,
    3160), (-2536, 1925, -3652), (-2552, -4100, -389)), 1, 3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0138 : BasePool := (.leaf ⟨((-4671, 822,
    -990), (1278, 2529, -3930), (-150, -4050, -2655)), 0, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0139 : BasePool := (.node gPool1p31_pool31Part0137
    gPool1p31_pool31Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0140 : BasePool := (.node gPool1p31_pool31Part0136
    gPool1p31_pool31Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0141 : BasePool := (.node gPool1p31_pool31Part0133
    gPool1p31_pool31Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0142 : BasePool := (.leaf ⟨((-3087, 2934, -2310), (3390,
    945, -3330), (-1566, -3738, -2655)), 0, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0143 : BasePool := (.leaf ⟨((2817, 3930, -306), (-3006,
    2385, 2958), (2550, -1530, 3825)), 0, 3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0144 : BasePool := (.node gPool1p31_pool31Part0142
    gPool1p31_pool31Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0145 : BasePool := (.leaf ⟨((-4095, -2574, -282), (-2310,
    3393, 2574), (-1170, 2310, -4095)), 0, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0146 : BasePool := (.leaf ⟨((-4575, -1494, 558), (450,
    417,
    4806), (-1530, 4590, -255)), 0, 5, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0147 : BasePool := (.node gPool1p31_pool31Part0145
    gPool1p31_pool31Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0148 : BasePool := (.node gPool1p31_pool31Part0144
    gPool1p31_pool31Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0149 : BasePool := (.leaf ⟨((-493, -1360, -4624), (4720,
    805, -740), (976, -4580, 1243)), 1, 2, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0150 : BasePool := (.leaf ⟨((-4771, -772, -340), (620,
    -1885, -4420), (572, -4396, 1955)), 1, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0151 : BasePool := (.node gPool1p31_pool31Part0149
    gPool1p31_pool31Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0152 : BasePool := (.leaf ⟨((-4061, 700, -2548), (-2548,
    -2275, 3436), (-700, 4220, 2275)), 2, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0153 : BasePool := (.leaf ⟨((805,
    -4220, -2240), (3836, 1925, -2248), (2848, -1400, 3661)), 1, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0154 : BasePool := (.node gPool1p31_pool31Part0152
    gPool1p31_pool31Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0155 : BasePool := (.node gPool1p31_pool31Part0151
    gPool1p31_pool31Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0156 : BasePool := (.node gPool1p31_pool31Part0148
    gPool1p31_pool31Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0157 : BasePool := (.node gPool1p31_pool31Part0141
    gPool1p31_pool31Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0158 : BasePool := (.leaf ⟨((-35, -4580, -1580), (4220,
    -805, 2240), (-2380, -1360, 3995)), 1, 0,
    16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0159 : BasePool := (.leaf ⟨((-901, -4420, -1768), (-4732,
    635, 824), (-520, 1880, -4435)), 1, 2, 13,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0160 : BasePool := (.node gPool1p31_pool31Part0158
    gPool1p31_pool31Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0161 : BasePool := (.leaf ⟨((-1445, 2236, 4048), (-4420,
    -1915, -520), (1360, -3848, 2611)), 1, 5,
    18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0162 : BasePool := (.leaf ⟨((-605, -4580, 1460), (4436,
    35,
    1948), (-1852, 1580, 4189)), 2, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0163 : BasePool := (.node gPool1p31_pool31Part0161
    gPool1p31_pool31Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0164 : BasePool := (.node gPool1p31_pool31Part0160
    gPool1p31_pool31Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0165 : BasePool := (.leaf ⟨((-3245, 3160, 1720), (3560,
    3155, 920), (-520, 1880, -4435)), 1, 0, 13,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0166 : BasePool := (.leaf ⟨((605, 4436, -1852), (-4580,
    -35,
    -1580), (-1460, 1948, 4189)), 1, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0167 : BasePool := (.node gPool1p31_pool31Part0165
    gPool1p31_pool31Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0168 : BasePool := (.leaf ⟨((-221, -340, 4828), (-4420,
    -1955, -340), (1972, -4420, -221)), 3, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0169 : BasePool := (.leaf ⟨((-1075, -4400, -1720),
    (-4720,
    1075, 200), (200, 1720, -4525)), 3, 0, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0170 : BasePool := (.node gPool1p31_pool31Part0168
    gPool1p31_pool31Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0171 : BasePool := (.node gPool1p31_pool31Part0167
    gPool1p31_pool31Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0172 : BasePool := (.node gPool1p31_pool31Part0164
    gPool1p31_pool31Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0173 : BasePool := (.leaf ⟨((-205, -2840, 3920), (-4760,
    -595, -680), (880, -3880, -2765)),
    3, 0, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0174 : BasePool := (.leaf ⟨((2275, -1220, -4100), (-700,
    4475, -1720), (4220, 1400, 1925)), 1, 0,
    9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0175 : BasePool := (.node gPool1p31_pool31Part0173
    gPool1p31_pool31Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0176 : BasePool := (.leaf ⟨((355, -2620, -4060), (-4580,
    1115, -1120), (1540, 3920, -2395)), 4,
    0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0177 : BasePool := (.leaf ⟨((1115, -1120, 4580), (3920,
    -2395, -1540), (2620, 4060, 355)), 1, 0, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0178 : BasePool := (.node gPool1p31_pool31Part0176
    gPool1p31_pool31Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0179 : BasePool := (.node gPool1p31_pool31Part0175
    gPool1p31_pool31Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0180 : BasePool := (.leaf ⟨((275, -2720, 4000), (4000,
    -2125, -1720), (2720, 3400, 2125)), 4,
    0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0181 : BasePool := (.leaf ⟨((3969, -450, 2742), (-1770,
    -4095, 1890), (2142, -2550, -3519)), 0, 2, 14,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0182 : BasePool := (.node gPool1p31_pool31Part0180
    gPool1p31_pool31Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0183 : BasePool := (.leaf ⟨((1473, -2214, -4050), (4590,
    255, 1530), (-486, -4302, 2175)), 0, 4, 5,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0184 : BasePool := (.leaf ⟨((3475, -800, 3280), (2720,
    -2125, -3400), (2000, 4280, -1075)), 1, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0185 : BasePool := (.node gPool1p31_pool31Part0183
    gPool1p31_pool31Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0186 : BasePool := (.node gPool1p31_pool31Part0182
    gPool1p31_pool31Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0187 : BasePool := (.node gPool1p31_pool31Part0179
    gPool1p31_pool31Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0188 : BasePool := (.node gPool1p31_pool31Part0172
    gPool1p31_pool31Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0189 : BasePool := (.node gPool1p31_pool31Part0157
    gPool1p31_pool31Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0190 : BasePool := (.leaf ⟨((3293, -1780, -3076), (740,
    4445, -1780), (3476,
    740, 3293)), 1, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0191 : BasePool := (.leaf ⟨((1133, 2240, -4144), (4480,
    805,
    1660), (1456, -4220,
    -1883)), 1, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0192 : BasePool := (.node gPool1p31_pool31Part0190
    gPool1p31_pool31Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0193 : BasePool := (.leaf ⟨((1565, -220, 4580), (2804,
    3875,
    -772), (-3628, 2900,
    1379)), 1, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0194 : BasePool := (.leaf ⟨((-109, -2560, 4112), (1088,
    3995, 2516), (-4720, 980, 485)),
    1, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0195 : BasePool := (.node gPool1p31_pool31Part0193
    gPool1p31_pool31Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0196 : BasePool := (.node gPool1p31_pool31Part0192
    gPool1p31_pool31Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0197 : BasePool := (.leaf ⟨((35, -2380, 4220), (-4612,
    -1309, -700), (1484, -4012,
    -2275)), 1, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0198 : BasePool := (.leaf ⟨((-1229, 4072, 2320), (-2840,
    -2555, 2980), (3728, -604,
    3035)), 1, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0199 : BasePool := (.node gPool1p31_pool31Part0197
    gPool1p31_pool31Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0200 : BasePool := (.leaf ⟨((-3875, -2900, 220), (-2908,
    3869, -220), (-44, -308,
    -4835)), 1, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0201 : BasePool := (.leaf ⟨((-2669, 2992, -2720), (-1360,
    2405, 3980), (3808, 2956,
    -485)), 1, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0202 : BasePool := (.node gPool1p31_pool31Part0200
    gPool1p31_pool31Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0203 : BasePool := (.node gPool1p31_pool31Part0199
    gPool1p31_pool31Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0204 : BasePool := (.node gPool1p31_pool31Part0196
    gPool1p31_pool31Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0205 : BasePool := (.leaf ⟨((-3155, -920, -3560), (1400,
    4037,
    -2284), (3400, -2516, -2363)), 1, 5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0206 : BasePool := (.leaf ⟨((1955, 3860, 2180), (3740,
    -157,
    -3076), (-2380, 2924, -3043)), 1, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0207 : BasePool := (.node gPool1p31_pool31Part0205
    gPool1p31_pool31Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0208 : BasePool := (.leaf ⟨((-35, -1268, -4676), (-3620,
    -3101, 868), (-3220, 3500, -925)), 1, 6, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0209 : BasePool := (.leaf ⟨((-1955, 2380, -3740), (-4420,
    -733,
    1844), (340, 4156, 2467)), 1, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0210 : BasePool := (.node gPool1p31_pool31Part0208
    gPool1p31_pool31Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0211 : BasePool := (.node gPool1p31_pool31Part0207
    gPool1p31_pool31Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0212 : BasePool := (.leaf ⟨((3661, 2248, 2240), (1400,
    1925, -4220), (-2848, 3836, 805)), 2, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0213 : BasePool := (.leaf ⟨((-163, -1684, 4540), (1316,
    -4387,
    -1580), (4660, 1180, 605)), 2, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0214 : BasePool := (.node gPool1p31_pool31Part0212
    gPool1p31_pool31Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0215 : BasePool := (.leaf ⟨((-187, 884, -4760), (-4084,
    -2587,
    -320), (-2600, 4000, 845)), 2, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0216 : BasePool := (.leaf ⟨((-901, 3332, 3400), (-2300,
    2725, -3280),
    (-4168, -2224, 1075)), 2, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0217 : BasePool := (.node gPool1p31_pool31Part0215
    gPool1p31_pool31Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0218 : BasePool := (.node gPool1p31_pool31Part0214
    gPool1p31_pool31Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0219 : BasePool := (.node gPool1p31_pool31Part0211
    gPool1p31_pool31Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0220 : BasePool := (.node gPool1p31_pool31Part0204
    gPool1p31_pool31Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0221 : BasePool := (.leaf ⟨((1885, -620,
    -4420), (4004, -1885, 1972), (-1972, -4420, -221)), 2, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0222 : BasePool := (.leaf ⟨((613, 460, 4784),
    (-460, -4795, 520), (4784, -520, -563)), 2, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0223 : BasePool := (.node gPool1p31_pool31Part0221
    gPool1p31_pool31Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0224 : BasePool := (.leaf ⟨((1709, -1960, -4088),
    (-4088, -2555, -484), (-1960, 3620, -2555)), 2, 2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0225 : BasePool := (.leaf ⟨((-2587, -4000, -884),
    (320, 845, -4760), (4084, -2600, -187)), 2, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0226 : BasePool := (.node gPool1p31_pool31Part0224
    gPool1p31_pool31Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0227 : BasePool := (.node gPool1p31_pool31Part0223
    gPool1p31_pool31Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0228 : BasePool := (.leaf ⟨((2917, 3220,
    2144), (-3860, 2245, 1880), (256, -2840, 3917)), 2, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0229 : BasePool := (.leaf ⟨((163, 4660, 1316),
    (4540, -605, 1580), (1684, 1180, -4387)), 2, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0230 : BasePool := (.node gPool1p31_pool31Part0228
    gPool1p31_pool31Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0231 : BasePool := (.leaf ⟨((-4573, -1036,
    -1220), (-1564, 3677, 2740), (340, 2980, -3805)), 2, 4, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0232 : BasePool := (.leaf ⟨((-2555, -3740,
    -1720), (2980, -3077, 2264), (-2840, 136, 3923)), 2, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0233 : BasePool := (.node gPool1p31_pool31Part0231
    gPool1p31_pool31Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0234 : BasePool := (.node gPool1p31_pool31Part0230
    gPool1p31_pool31Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0235 : BasePool := (.node gPool1p31_pool31Part0227
    gPool1p31_pool31Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0236 : BasePool := (.leaf ⟨((35, -2716, 4012), (2380,
    -3485,
    -2380), (4220, 1988, 1309)), 2, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0237 : BasePool := (.leaf ⟨((-2245,
    812, 4216), (-340, 4709, -1088), (-4280, -800, -2125)), 2, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0238 : BasePool := (.node gPool1p31_pool31Part0236
    gPool1p31_pool31Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0239 : BasePool := (.leaf ⟨((-35,
    -1268, 4676), (-3620, -3101, -868), (3220, -3500, -925)), 2, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0240 : BasePool := (.leaf ⟨((-2125,
    1088, 4216), (800, 4709, -812), (-4280, 340, -2245)), 2, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0241 : BasePool := (.node gPool1p31_pool31Part0239
    gPool1p31_pool31Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0242 : BasePool := (.node gPool1p31_pool31Part0238
    gPool1p31_pool31Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0243 : BasePool := (.leaf ⟨((-2395, 3332, -2576), (1540,
    3451, 3032), (3920, 680, -2765)), 2, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0244 : BasePool := (.leaf ⟨((4147,
    -2104, 1360), (2504, 3397, -2380), (80, 2740, 3995)), 3, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0245 : BasePool := (.node gPool1p31_pool31Part0243
    gPool1p31_pool31Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0246 : BasePool := (.leaf ⟨((-2875,
    2200, -3220), (-3832, -851, 2840), (724, 4232, 2245)), 3, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0247 : BasePool := (.leaf ⟨((-2669, -2992,
    -2720), (3920, -1115, -2620), (992, -3644, 3035)), 3, 1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0248 : BasePool := (.node gPool1p31_pool31Part0246
    gPool1p31_pool31Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0249 : BasePool := (.node gPool1p31_pool31Part0245
    gPool1p31_pool31Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0250 : BasePool := (.node gPool1p31_pool31Part0242
    gPool1p31_pool31Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0251 : BasePool := (.node gPool1p31_pool31Part0235
    gPool1p31_pool31Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0252 : BasePool := (.node gPool1p31_pool31Part0220
    gPool1p31_pool31Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0253 : BasePool := (.node gPool1p31_pool31Part0189
    gPool1p31_pool31Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0254 : BasePool := (.node gPool1p31_pool31Part0126
    gPool1p31_pool31Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0255 : BasePool := (.leaf ⟨((-2747, -3700, -1496),
    (-3980,
    2405, 1360), (-296, 2000,
    -4403)), 3, 2, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0256 : BasePool := (.leaf ⟨((-901, 3400, 3332), (4232,
    2125,
    -1024), (-2180, 2720, -3365)),
    3, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0257 : BasePool := (.node gPool1p31_pool31Part0255
    gPool1p31_pool31Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0258 : BasePool := (.leaf ⟨((-4771, 340, -772), (-572,
    1955,
    4396), (620, 4420, -1885)), 3,
    3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0259 : BasePool := (.leaf ⟨((605, -1580, -4540), (4804,
    35,
    628), (-172, -4580, 1571)), 3, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0260 : BasePool := (.node gPool1p31_pool31Part0258
    gPool1p31_pool31Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0261 : BasePool := (.node gPool1p31_pool31Part0257
    gPool1p31_pool31Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0262 : BasePool := (.leaf ⟨((4195, -460, 2380), (1852,
    -2461, -3740), (1564, 4148, -1955)), 3, 4,
    1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0263 : BasePool := (.leaf ⟨((-2651, 1568, -3740), (4000,
    275, -2720), (-668, -4576, -1445)), 3, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0264 : BasePool := (.node gPool1p31_pool31Part0262
    gPool1p31_pool31Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0265 : BasePool := (.leaf ⟨((349, -4732, -980), (3500,
    925,
    -3220), (3332, -476, 3485)), 3, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0266 : BasePool := (.leaf ⟨((-1811, -352, 4480), (4000,
    2075, 1780), (-2048, 4364, -485)), 3, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0267 : BasePool := (.node gPool1p31_pool31Part0265
    gPool1p31_pool31Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0268 : BasePool := (.node gPool1p31_pool31Part0264
    gPool1p31_pool31Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0269 : BasePool := (.node gPool1p31_pool31Part0261
    gPool1p31_pool31Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0270 : BasePool := (.leaf ⟨((-355, 340, 4820), (1540,
    -4573,
    436), (4580, 1564, 227)), 3, 5,
    2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0271 : BasePool := (.leaf ⟨((-275, -4576, -1568), (-2720,
    1445, -3740), (4000, 668, -2651)), 3, 5, 12,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0272 : BasePool := (.node gPool1p31_pool31Part0270
    gPool1p31_pool31Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0273 : BasePool := (.leaf ⟨((-1565, -3628, -2804), (4580,
    -1379, -772), (-220, -2900, 3875)), 3, 5,
    16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0274 : BasePool := (.leaf ⟨((-3995, -2320, -1460), (1360,
    563, -4616), (2380, -4216, 187)), 3, 5, 18,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0275 : BasePool := (.node gPool1p31_pool31Part0273
    gPool1p31_pool31Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0276 : BasePool := (.node gPool1p31_pool31Part0272
    gPool1p31_pool31Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0277 : BasePool := (.leaf ⟨((605, -3740, 3020), (1460,
    3043,
    3476), (-4580, 476, 1507)), 3,
    6, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0278 : BasePool := (.leaf ⟨((2075, -884, -4288), (1780,
    -4165, 1720), (-4000, -2312, -1459)), 3, 6, 2,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0279 : BasePool := (.node gPool1p31_pool31Part0277
    gPool1p31_pool31Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0280 : BasePool := (.leaf ⟨((-2555, -604, 4072), (-2980,
    -3035, -2320), (2840, -3728, 1229)), 3, 6,
    6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0281 : BasePool := (.leaf ⟨((-845, -3112, 3616), (1640,
    3259, 3188), (-4480, 1780, 485)), 3, 6, 10,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0282 : BasePool := (.node gPool1p31_pool31Part0280
    gPool1p31_pool31Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0283 : BasePool := (.node gPool1p31_pool31Part0279
    gPool1p31_pool31Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0284 : BasePool := (.node gPool1p31_pool31Part0276
    gPool1p31_pool31Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0285 : BasePool := (.node gPool1p31_pool31Part0269
    gPool1p31_pool31Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0286 : BasePool := (.leaf ⟨((4165, 2456, -308), (680,
    -1715,
    -4480), (-2380,
    3808, -1819)), 3, 6, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0287 : BasePool := (.leaf ⟨((-739, 2980, 3748), (-4748,
    35,
    -964), (-620, -3820,
    2915)), 4, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0288 : BasePool := (.node gPool1p31_pool31Part0286
    gPool1p31_pool31Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0289 : BasePool := (.leaf ⟨((485, -80, -4820), (4816,
    -205,
    488), (-212, -4840,
    59)), 4, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0290 : BasePool := (.leaf ⟨((3859, 320, 2912), (-1088,
    -4315, 1916), (2720, -2180, -3365)),
    4, 2, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0291 : BasePool := (.node gPool1p31_pool31Part0289
    gPool1p31_pool31Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0292 : BasePool := (.node gPool1p31_pool31Part0288
    gPool1p31_pool31Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0293 : BasePool := (.leaf ⟨((-901, 4540, 1432), (68,
    -1445,
    4624), (4760, 880,
    205)), 4, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0294 : BasePool := (.leaf ⟨((-851, 2840, -3832), (-4232,
    -2245, -724), (-2200, 3220,
    2875)), 4, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0295 : BasePool := (.node gPool1p31_pool31Part0293
    gPool1p31_pool31Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0296 : BasePool := (.leaf ⟨((-3269, 1580, -3208), (-1108,
    3685, 2944), (3400,
    2720, -2125)), 4, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0297 : BasePool := (.leaf ⟨((763, -484, 4760), (1316,
    -4613,
    -680), (4600, 1400,
    -595)), 4, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0298 : BasePool := (.node gPool1p31_pool31Part0296
    gPool1p31_pool31Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0299 : BasePool := (.node gPool1p31_pool31Part0295
    gPool1p31_pool31Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0300 : BasePool := (.node gPool1p31_pool31Part0292
    gPool1p31_pool31Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0301 : BasePool := (.leaf ⟨((2333, -1244, 4060), (3244,
    -2467,
    -2620), (2740, 3980, -355)), 4, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0302 : BasePool := (.leaf ⟨((3181, -2608, -2560), (1360,
    3995, -2380),
    (3392, 844, 3355)), 4, 4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0303 : BasePool := (.node gPool1p31_pool31Part0301
    gPool1p31_pool31Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0304 : BasePool := (.leaf ⟨((4301, -368, 2200), (-1360,
    3355, 3220),
    (-1768, -3476, 2875)), 4, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0305 : BasePool := (.leaf ⟨((-2125, 4000, 1720), (-1088,
    -2341, 4100),
    (4216, 1412, 1925)), 4, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0306 : BasePool := (.node gPool1p31_pool31Part0304
    gPool1p31_pool31Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0307 : BasePool := (.node gPool1p31_pool31Part0303
    gPool1p31_pool31Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0308 : BasePool := (.leaf ⟨((2245, -2296, -3628), (-1880,
    3155, -3160), (3860, 2872, 571)), 4, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0309 : BasePool := (.leaf ⟨((-3365, -3376, -868), (3280,
    -3475,
    800), (-1180, -32, 4699)), 4, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0310 : BasePool := (.node gPool1p31_pool31Part0308
    gPool1p31_pool31Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0311 : BasePool := (.leaf ⟨((-4475, -136, -1852), (1720,
    -2125,
    -4000), (-700, -4352, 2011)), 4, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0312 : BasePool := (.leaf ⟨((-1445, 2720, 3740), (-640,
    3763, -2984),
    (-4580, -1384, -763)), 4, 6, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0313 : BasePool := (.node gPool1p31_pool31Part0311
    gPool1p31_pool31Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0314 : BasePool := (.node gPool1p31_pool31Part0310
    gPool1p31_pool31Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0315 : BasePool := (.node gPool1p31_pool31Part0307
    gPool1p31_pool31Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0316 : BasePool := (.node gPool1p31_pool31Part0300
    gPool1p31_pool31Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0317 : BasePool := (.node gPool1p31_pool31Part0285
    gPool1p31_pool31Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0318 : BasePool := (.leaf ⟨((-805,
    -1660, 4480), (740, 4445, 1780), (-4720, 980, -485)), 2, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0319 : BasePool := (.leaf ⟨((-2845, -1300,
    3700), (-3700, 2405, -2000), (-1300, -4000, -2405)), 2, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0320 : BasePool := (.node gPool1p31_pool31Part0318
    gPool1p31_pool31Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0321 : BasePool := (.leaf ⟨((-3035,
    2980, -2320), (2620, 3805, 1460), (2720, -340, -3995)), 2, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0322 : BasePool := (.leaf ⟨((2145, -2790,
    -3330), (-1746, 2847, -3510), (3978, 2754, 255)), 0, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0323 : BasePool := (.node gPool1p31_pool31Part0321
    gPool1p31_pool31Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0324 : BasePool := (.node gPool1p31_pool31Part0320
    gPool1p31_pool31Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0325 : BasePool := (.leaf ⟨((-3825, -1530, 2550), (-1662,
    4545, 234), (-2466, -690, -4113)), 0, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0326 : BasePool := (.leaf ⟨((-485, -2720, -3980), (3904,
    2125, -1928), (2828, -3400, 1979)), 1, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0327 : BasePool := (.node gPool1p31_pool31Part0325
    gPool1p31_pool31Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0328 : BasePool := (.leaf ⟨((4067, 980, 2444), (1660,
    -4445,
    -980), (2044, 1660, -4067)), 1, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0329 : BasePool := (.leaf ⟨((3155,
    -3640, -520), (1768, 901, 4420), (-3224, -3068, 1915)), 1, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0330 : BasePool := (.node gPool1p31_pool31Part0328
    gPool1p31_pool31Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0331 : BasePool := (.node gPool1p31_pool31Part0327
    gPool1p31_pool31Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0332 : BasePool := (.node gPool1p31_pool31Part0324
    gPool1p31_pool31Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0333 : BasePool := (.leaf ⟨((2845, -3260, -2180), (-1300,
    1757, -4324), (3700, 3124, 157)), 1, 5, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0334 : BasePool := (.leaf ⟨((2125, -2720, -3400), (-2944,
    -3685, 1108), (-3208, 1580, -3269)), 2, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0335 : BasePool := (.node gPool1p31_pool31Part0333
    gPool1p31_pool31Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0336 : BasePool := (.leaf ⟨((1285, 1180, 4520), (3484,
    -3365, -112), (3112, 3280, -1741)), 2, 3, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0337 : BasePool := (.leaf ⟨((-1445, 1360, -4420), (3280,
    -2963, -1984), (-3260, -3584, -37)), 2, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0338 : BasePool := (.node gPool1p31_pool31Part0336
    gPool1p31_pool31Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0339 : BasePool := (.node gPool1p31_pool31Part0335
    gPool1p31_pool31Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0340 : BasePool := (.leaf ⟨((-1715, 3808, 2456), (4480,
    1819, 308), (-680, 2380, -4165)), 2, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0341 : BasePool := (.leaf ⟨((-3155, -920, 3560), (1400,
    4037, 2284), (-3400, 2516, -2363)), 2, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0342 : BasePool := (.node gPool1p31_pool31Part0340
    gPool1p31_pool31Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0343 : BasePool := (.leaf ⟨((-845, -2600, -4000), (4760,
    -187, -884), (320, -4084, 2587)), 2, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0344 : BasePool := (.leaf ⟨((-3293, -2020, 2924), (-460,
    4195, 2380), (-3524, 1340, -3043)), 4, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0345 : BasePool := (.node gPool1p31_pool31Part0343
    gPool1p31_pool31Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0346 : BasePool := (.node gPool1p31_pool31Part0342
    gPool1p31_pool31Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0347 : BasePool := (.node gPool1p31_pool31Part0339
    gPool1p31_pool31Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0348 : BasePool := (.node gPool1p31_pool31Part0332
    gPool1p31_pool31Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0349 : BasePool := (.leaf ⟨((-3995, 2516, 1088), (-980,
    485,
    -4720), (-2560, -4112,
    109)), 4, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0350 : BasePool := (.leaf ⟨((-4671, 630, 1122), (-1230,
    -945, -4590), (-378, -4710, 1071)),
    0, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0351 : BasePool := (.node gPool1p31_pool31Part0349
    gPool1p31_pool31Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0352 : BasePool := (.leaf ⟨((-879, -1278, 4590), (-3222,
    -3279, -1530), (3510, -3330,
    -255)), 0, 4, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0353 : BasePool := (.leaf ⟨((-3043, 3700, 724), (-3740,
    -2845, -1180), (-476, -1300, 4643)),
    4, 3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0354 : BasePool := (.node gPool1p31_pool31Part0352
    gPool1p31_pool31Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0355 : BasePool := (.node gPool1p31_pool31Part0351
    gPool1p31_pool31Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0356 : BasePool := (.leaf ⟨((-609, 2070, 4338), (-1170,
    -4305, 1890), (4662, -810,
    1041)), 0, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0357 : BasePool := (.leaf ⟨((2527, 3610, 2014), (1330,
    -2945, 3610), (3914, -1330, -2527)),
    1, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0358 : BasePool := (.node gPool1p31_pool31Part0356
    gPool1p31_pool31Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0359 : BasePool := (.leaf ⟨((4165, -2420, -520), (884,
    2405,
    -4112), (2312, 3440, 2509)),
    2, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0360 : BasePool := (.leaf ⟨((3857, 950, 2774), (190,
    -4655,
    1330), (2926, -950, -3743)), 1, 3, 12,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0361 : BasePool := (.node gPool1p31_pool31Part0359
    gPool1p31_pool31Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0362 : BasePool := (.node gPool1p31_pool31Part0358
    gPool1p31_pool31Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0363 : BasePool := (.node gPool1p31_pool31Part0355
    gPool1p31_pool31Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0364 : BasePool := (.leaf ⟨((1445, -4420, 1360), (-2020,
    -1885, -3980), (4160, 620,
    -2405)), 2, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0365 : BasePool := (.leaf ⟨((-2245, 3820, 1960), (3220,
    35,
    3620), (2840, 2980, -2555)),
    4, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0366 : BasePool := (.node gPool1p31_pool31Part0364
    gPool1p31_pool31Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0367 : BasePool := (.leaf ⟨((3519, 3330, -42), (2550,
    -2655,
    3150), (2142, -2310, -3681)),
    0, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0368 : BasePool := (.leaf ⟨((2125, -2720, -3400), (-1024,
    3365, -3332), (4232, 2180, 901)), 2, 2,
    1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0369 : BasePool := (.node gPool1p31_pool31Part0367
    gPool1p31_pool31Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0370 : BasePool := (.node gPool1p31_pool31Part0366
    gPool1p31_pool31Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0371 : BasePool := (.leaf ⟨((-2245, -3220, -2840), (3820,
    -35, -2980), (1960, -3620,
    2555)), 2, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0372 : BasePool := (.leaf ⟨((-495, -1470, -4590), (3402,
    -3375, 714), (-3414, -3150,
    1377)), 0, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0373 : BasePool := (.node gPool1p31_pool31Part0371
    gPool1p31_pool31Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0374 : BasePool := (.leaf ⟨((541, 4588, 1460), (-4060,
    -355,
    2620), (2588, -1516,
    3805)), 2, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0375 : BasePool := (.leaf ⟨((2245, 724, 4232), (3220,
    2875,
    -2200), (-2840, 3832, 851)), 2,
    5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0376 : BasePool := (.node gPool1p31_pool31Part0374
    gPool1p31_pool31Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0377 : BasePool := (.node gPool1p31_pool31Part0373
    gPool1p31_pool31Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0378 : BasePool := (.node gPool1p31_pool31Part0370
    gPool1p31_pool31Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0379 : BasePool := (.node gPool1p31_pool31Part0363
    gPool1p31_pool31Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0380 : BasePool := (.node gPool1p31_pool31Part0348
    gPool1p31_pool31Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0381 : BasePool := (.node gPool1p31_pool31Part0317
    gPool1p31_pool31Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0382 : BasePool := (.leaf ⟨((-2995, -3808, -56),
    (-2240, 1819, -3892), (3080, -2380, -2885)), 2, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0383 : BasePool := (.leaf ⟨((-4685, -1208, -256),
    (520, -1019, -4708), (1120, -4580, 1115)), 2, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0384 : BasePool := (.node gPool1p31_pool31Part0382
    gPool1p31_pool31Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0385 : BasePool := (.leaf ⟨((205, 4840, 80),
    (-4760, 187, 884), (880, -116, 4763)), 2, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0386 : BasePool := (.leaf ⟨((-227, 4580, 1564), (-4820,
    -355,
    340), (436, -1540, 4573)), 3, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0387 : BasePool := (.node gPool1p31_pool31Part0385
    gPool1p31_pool31Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0388 : BasePool := (.node gPool1p31_pool31Part0384
    gPool1p31_pool31Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0389 : BasePool := (.leaf ⟨((-4301, -2032, -920), (1360,
    -805, -4580), (1768, -4324, 1285)), 3, 4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0390 : BasePool := (.leaf ⟨((3553, -646, -3230), (3154,
    -703,
    3610), (-950, -4750, -95)), 3, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0391 : BasePool := (.node gPool1p31_pool31Part0389
    gPool1p31_pool31Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0392 : BasePool := (.leaf ⟨((-595, -3880, -2840), (680,
    2765,
    -3920), (4760, -880, 205)), 2, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0393 : BasePool := (.leaf ⟨((-4475, -1400, 1220), (472,
    2221, 4280),
    (-1796, 4072, -1915)), 2, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0394 : BasePool := (.node gPool1p31_pool31Part0392
    gPool1p31_pool31Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0395 : BasePool := (.node gPool1p31_pool31Part0391
    gPool1p31_pool31Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0396 : BasePool := (.node gPool1p31_pool31Part0388
    gPool1p31_pool31Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0397 : BasePool := (.leaf ⟨((-35, -4436, -1948),
    (4580, 605, -1460), (1580, -1852, 4189)), 2, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0398 : BasePool := (.leaf ⟨((-955, 2188, -4216), (-2740,
    3259, 2312), (3880, 2840, 595)), 3, 5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0399 : BasePool := (.node gPool1p31_pool31Part0397
    gPool1p31_pool31Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0400 : BasePool := (.leaf ⟨((-1075, -2672, 3896), (4400,
    -2021, -172), (1720, 3500, 2875)), 3, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0401 : BasePool := (.leaf ⟨((3859, -1088, 2720), (1088,
    4709,
    340), (-2720, 340, 3995)), 2, 1, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0402 : BasePool := (.node gPool1p31_pool31Part0400
    gPool1p31_pool31Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0403 : BasePool := (.node gPool1p31_pool31Part0399
    gPool1p31_pool31Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0404 : BasePool := (.leaf ⟨((205, 488, 4816), (-4840,
    -59, 212), (80, -4820, 485)), 3, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0405 : BasePool := (.leaf ⟨((-3155, -2600, 2600), (-2600,
    -845,
    -4000), (2600, -4000, -845)), 2, 0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0406 : BasePool := (.node gPool1p31_pool31Part0404
    gPool1p31_pool31Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0407 : BasePool := (.leaf ⟨((2175, 486, -4302), (4050,
    1473,
    2214), (1530, -4590, 255)), 0, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0408 : BasePool := (.leaf ⟨((-1935, -1902, -4014),
    (-1530,
    -3825,
    2550), (-4170, 2286, 927)), 0, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0409 : BasePool := (.node gPool1p31_pool31Part0407
    gPool1p31_pool31Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0410 : BasePool := (.node gPool1p31_pool31Part0406
    gPool1p31_pool31Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0411 : BasePool := (.node gPool1p31_pool31Part0403
    gPool1p31_pool31Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0412 : BasePool := (.node gPool1p31_pool31Part0396
    gPool1p31_pool31Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0413 : BasePool := (.leaf ⟨((2669,
    3920, 992), (-2992, 1115, 3644), (2720, -2620, 3035)), 1, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0414 : BasePool := (.leaf ⟨((3155, -3640,
    -520), (2600, 2693, -3076), (2600, 1724, 3707)), 1, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0415 : BasePool := (.node gPool1p31_pool31Part0413
    gPool1p31_pool31Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0416 : BasePool := (.leaf ⟨((-571, -2872,
    -3860), (-3160, 3155, -1880), (3628, 2296, -2245)), 2, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0417 : BasePool := (.leaf ⟨((-3995, -80, -2740),
    (-1360, -4147, 2104), (-2380, 2504, 3397)), 2, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0418 : BasePool := (.node gPool1p31_pool31Part0416
    gPool1p31_pool31Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0419 : BasePool := (.node gPool1p31_pool31Part0415
    gPool1p31_pool31Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0420 : BasePool := (.leaf ⟨((3685,
    1888, 2516), (2720, -3859, -1088), (1580, 2240, -3995)), 2, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0421 : BasePool := (.leaf ⟨((595, 4760,
    680), (-4808, 581, 140), (56, -692, 4795)), 4, 1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0422 : BasePool := (.node gPool1p31_pool31Part0420
    gPool1p31_pool31Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0423 : BasePool := (.leaf ⟨((1229, 2320,
    4072), (-3728, 3035, -604), (-2840, -2980, 2555)), 4, 2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0424 : BasePool := (.leaf ⟨((-3155, 3640, -520),
    (3640, 2995, -1120), (-520, -1120, -4685)), 2, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0425 : BasePool := (.node gPool1p31_pool31Part0423
    gPool1p31_pool31Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0426 : BasePool := (.node gPool1p31_pool31Part0422
    gPool1p31_pool31Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0427 : BasePool := (.node gPool1p31_pool31Part0419
    gPool1p31_pool31Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0428 : BasePool := (.leaf ⟨((2483, 4160, 56), (-4000,
    2405,
    -1300), (-1144, 620, 4667)), 1, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0429 : BasePool := (.leaf ⟨((-1445,
    -4352, 1564), (4160, -1939, -1552), (2020, 880, 4315)), 1, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0430 : BasePool := (.node gPool1p31_pool31Part0428
    gPool1p31_pool31Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0431 : BasePool := (.leaf ⟨((2405,
    -3820, -1760), (4204, 2245, 872), (128, -1960, 4429)), 2, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0432 : BasePool := (.leaf ⟨((-2275, 4220,
    700), (3436, 2275, -2548), (-2548, -700, -4061)), 2, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0433 : BasePool := (.node gPool1p31_pool31Part0431
    gPool1p31_pool31Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0434 : BasePool := (.node gPool1p31_pool31Part0430
    gPool1p31_pool31Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0435 : BasePool := (.leaf ⟨((-2405, 4000, -1300), (-4160,
    -2483, 56), (-620, 1144, 4667)), 2, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0436 : BasePool := (.leaf ⟨((-4275,
    -1824, 1368), (0, -2907, -3876), (2280, -3420, 2565)), 0, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0437 : BasePool := (.node gPool1p31_pool31Part0435
    gPool1p31_pool31Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0438 : BasePool := (.leaf ⟨((1915,
    3880, -2180), (4280, -955, 2060), (1220, -2740, -3805)), 1, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0439 : BasePool := (.leaf ⟨((-4655, 1330,
    -190), (646, 1615, -4522), (-1178, -4370, -1729)), 2, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0440 : BasePool := (.node gPool1p31_pool31Part0438
    gPool1p31_pool31Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0441 : BasePool := (.node gPool1p31_pool31Part0437
    gPool1p31_pool31Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0442 : BasePool := (.node gPool1p31_pool31Part0434
    gPool1p31_pool31Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0443 : BasePool := (.node gPool1p31_pool31Part0427
    gPool1p31_pool31Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0444 : BasePool := (.node gPool1p31_pool31Part0412
    gPool1p31_pool31Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0445 : BasePool := (.leaf ⟨((-1075, -2000, -4280), (3280,
    -3475, 800), (-3400, -2720, 2125)), 4, 0,
    16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0446 : BasePool := (.leaf ⟨((945, 4710, -630), (2466, 63,
    4170), (4062, -1134, -2385)), 0, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0447 : BasePool := (.node gPool1p31_pool31Part0445
    gPool1p31_pool31Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0448 : BasePool := (.leaf ⟨((3105, 3090, -2070), (-2826,
    207, -3930), (-2418, 3726, 1935)), 0, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0449 : BasePool := (.leaf ⟨((-4573, 1220, -1036), (-340,
    -3805, -2980), (-1564, -2740, 3677)), 1, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0450 : BasePool := (.node gPool1p31_pool31Part0448
    gPool1p31_pool31Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0451 : BasePool := (.node gPool1p31_pool31Part0447
    gPool1p31_pool31Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0452 : BasePool := (.leaf ⟨((4645, 1264, -548), (880,
    -4205,
    -2240), (-1060, 2048, -4261)), 1, 5,
    10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0453 : BasePool := (.leaf ⟨((-355, 4580, 1540), (4820,
    227,
    436), (340, 1564, -4573)), 2, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0454 : BasePool := (.node gPool1p31_pool31Part0452
    gPool1p31_pool31Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0455 : BasePool := (.leaf ⟨((1709, 4312, 1400), (-1400,
    1925, -4220), (-4312, 1084, 1925)), 3, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0456 : BasePool := (.leaf ⟨((3565, 2672, -1904), (-3280,
    2971, -1972), (80, 2740, 3995)), 3, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0457 : BasePool := (.node gPool1p31_pool31Part0455
    gPool1p31_pool31Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0458 : BasePool := (.node gPool1p31_pool31Part0454
    gPool1p31_pool31Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0459 : BasePool := (.node gPool1p31_pool31Part0451
    gPool1p31_pool31Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0460 : BasePool := (.leaf ⟨((1459, -4288, -1720), (4000,
    2075, -1780), (2312, -884, 4165)), 4, 1,
    15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0461 : BasePool := (.leaf ⟨((4465, -1330, -1330), (-1862,
    -2641, -3610), (266, 3838, -2945)), 4, 1, 5,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0462 : BasePool := (.node gPool1p31_pool31Part0460
    gPool1p31_pool31Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0463 : BasePool := (.leaf ⟨((1615, 3230, 3230), (-4370,
    95,
    2090), (1330, -3610, 2945)), 4, 0, 15,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0464 : BasePool := (.leaf ⟨((-1377, -4386, 1530), (714,
    1377, 4590), (-4590, 1530, 255)), 0, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0465 : BasePool := (.node gPool1p31_pool31Part0463
    gPool1p31_pool31Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0466 : BasePool := (.node gPool1p31_pool31Part0462
    gPool1p31_pool31Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0467 : BasePool := (.leaf ⟨((3825, 306, 2958), (-1530,
    4335,
    1530), (-2550, -2142, 3519)), 0, 5, 0,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0468 : BasePool := (.leaf ⟨((255, 4590, 1530), (-1530,
    -1377, 4386), (4590, -714, 1377)), 0, 6, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0469 : BasePool := (.node gPool1p31_pool31Part0467
    gPool1p31_pool31Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0470 : BasePool := (.leaf ⟨((-4095, -2550, -450), (2550,
    -3825, -1530), (450, -1530, 4575)), 0, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0471 : BasePool := (.leaf ⟨((945, 4710, 630), (-1770,
    945,
    -4410), (-4410, 630, 1905)), 0, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0472 : BasePool := (.node gPool1p31_pool31Part0470
    gPool1p31_pool31Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0473 : BasePool := (.node gPool1p31_pool31Part0469
    gPool1p31_pool31Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0474 : BasePool := (.node gPool1p31_pool31Part0466
    gPool1p31_pool31Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0475 : BasePool := (.node gPool1p31_pool31Part0459
    gPool1p31_pool31Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0476 : BasePool := (.leaf ⟨((3825, 2550, -1530), (2550,
    -4095, -450), (-1530, -450, -4575)),
    0, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0477 : BasePool := (.leaf ⟨((-3105, 1530, -3390), (-3510,
    255, 3330), (1230, 4590, 945)), 0, 0, 2,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0478 : BasePool := (.node gPool1p31_pool31Part0476
    gPool1p31_pool31Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0479 : BasePool := (.leaf ⟨((731, 2992, 3740), (-2992,
    -2669, 2720), (3740, -2720, 1445)), 3, 4, 0,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0480 : BasePool := (.leaf ⟨((4709, 1088, 340), (-1088,
    3859,
    2720), (340, -2720, 3995)), 2, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0481 : BasePool := (.node gPool1p31_pool31Part0479
    gPool1p31_pool31Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0482 : BasePool := (.node gPool1p31_pool31Part0478
    gPool1p31_pool31Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0483 : BasePool := (.leaf ⟨((-1445, -4352, -1564), (2720,
    -2125, 3400), (-3740, 136, 3077)), 2, 6,
    0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0484 : BasePool := (.leaf ⟨((1729, 4370, 1178), (4522,
    -1615, -646), (-190, 1330, -4655)), 4, 3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0485 : BasePool := (.node gPool1p31_pool31Part0483
    gPool1p31_pool31Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0486 : BasePool := (.leaf ⟨((-3485, 2380, 2380), (476,
    -3043, 3740), (3332, 2924, 1955)), 1, 4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0487 : BasePool := (.leaf ⟨((-4545, 690, 1530), (1470,
    -495,
    4590), (810, 4770, 255)), 0, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0488 : BasePool := (.node gPool1p31_pool31Part0486
    gPool1p31_pool31Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0489 : BasePool := (.node gPool1p31_pool31Part0485
    gPool1p31_pool31Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0490 : BasePool := (.node gPool1p31_pool31Part0482
    gPool1p31_pool31Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0491 : BasePool := (.leaf ⟨((2641, 3838, -1330), (-3610,
    2945, 1330), (1862, 266, 4465)), 2, 1, 8,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0492 : BasePool := (.leaf ⟨((2641, -1330, 3838), (-1862,
    -4465, -266), (3610, -1330, -2945)), 3, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0493 : BasePool := (.node gPool1p31_pool31Part0491
    gPool1p31_pool31Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0494 : BasePool := (.leaf ⟨((-3995, -340, -2720), (340,
    4709, -1088), (2720, -1088, -3859)), 3, 5, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0495 : BasePool := (.leaf ⟨((-2125, -4216, 1088), (3400,
    -2363, -2516), (2720, -340, 3995)), 1, 6, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0496 : BasePool := (.node gPool1p31_pool31Part0494
    gPool1p31_pool31Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0497 : BasePool := (.node gPool1p31_pool31Part0493
    gPool1p31_pool31Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0498 : BasePool := (.leaf ⟨((-4165, -884, 2312), (-2380,
    187, -4216), (680, -4760, -595)), 3, 6, 0,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0499 : BasePool := (.leaf ⟨((-3451, -680, -3332), (-3400,
    595, 3400), (-68, 4760, -901)), 4, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0500 : BasePool := (.node gPool1p31_pool31Part0498
    gPool1p31_pool31Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0501 : BasePool := (.leaf ⟨((3451, 3332, 680), (68, 901,
    -4760), (-3400, 3400, 595)), 4, 4, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0502 : BasePool := (.leaf ⟨((1729, 190, 4522), (-1178,
    -4655, 646), (4370, -1330, -1615)), 1, 2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0503 : BasePool := (.node gPool1p31_pool31Part0501
    gPool1p31_pool31Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0504 : BasePool := (.node gPool1p31_pool31Part0500
    gPool1p31_pool31Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0505 : BasePool := (.node gPool1p31_pool31Part0497
    gPool1p31_pool31Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0506 : BasePool := (.node gPool1p31_pool31Part0490
    gPool1p31_pool31Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0507 : BasePool := (.node gPool1p31_pool31Part0475
    gPool1p31_pool31Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0508 : BasePool := (.node gPool1p31_pool31Part0444
    gPool1p31_pool31Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0509 : BasePool := (.node gPool1p31_pool31Part0381
    gPool1p31_pool31Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p31_pool31Part0510 : BasePool := (.node gPool1p31_pool31Part0254
    gPool1p31_pool31Part0509)

/-- Generated certificate root. -/
noncomputable def pool31 : BasePool := gPool1p31_pool31Part0510

theorem pool31_ok : poolValid 17 19 dirs17 dirs19 pool31 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
