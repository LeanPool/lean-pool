/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p12 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool12` for the quad geo pool1p12 case. -/
noncomputable abbrev gPool1p12_pool12Part0000 : BasePool := (.leaf ⟨((4275, -2280, 0), (-2280,
    -4275, 0), (0, 0, -4845)), 0, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0001 : BasePool := (.leaf ⟨((-255, -1530, 4590), (-1530,
    -4335, -1530),
    (4590, -1530, -255)), 0, 0, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0002 : BasePool := (.node gPool1p12_pool12Part0000
    gPool1p12_pool12Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0003 : BasePool := (.leaf ⟨((4275, 0, 2280), (0, -4845,
    0),
    (2280, 0,
    -4275)), 0, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0004 : BasePool := (.leaf ⟨((1615, -4522, -646), (3230,
    1615, -3230), (3230, 646, 3553)),
    4, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0005 : BasePool := (.node gPool1p12_pool12Part0003
    gPool1p12_pool12Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0006 : BasePool := (.node gPool1p12_pool12Part0002
    gPool1p12_pool12Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0007 : BasePool := (.leaf ⟨((95, -4370, 2090), (3230,
    1615,
    3230), (-3610, 1330,
    2945)), 3, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0008 : BasePool := (.leaf ⟨((-1955, 3740, 2380), (4420,
    1445, 1360), (340, 2720, -3995)), 3,
    0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0009 : BasePool := (.node gPool1p12_pool12Part0007
    gPool1p12_pool12Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0010 : BasePool := (.leaf ⟨((2565, 3420, -2280), (-3876,
    2907, 0), (1368, 1824, 4275)), 0, 1,
    15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0011 : BasePool := (.leaf ⟨((2655, 3150, -2550), (-4050,
    2175, -1530), (150, 2970, 3825)), 0, 0, 1,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0012 : BasePool := (.node gPool1p12_pool12Part0010
    gPool1p12_pool12Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0013 : BasePool := (.node gPool1p12_pool12Part0009
    gPool1p12_pool12Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0014 : BasePool := (.node gPool1p12_pool12Part0006
    gPool1p12_pool12Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0015 : BasePool := (.leaf ⟨((4465, 1330, 1330), (-1330,
    4655, -190), (-1330, -190,
    4655)), 1, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0016 : BasePool := (.leaf ⟨((2565, 4104, 228), (-2280,
    1197,
    4104), (3420, -2280, 2565)), 0,
    6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0017 : BasePool := (.node gPool1p12_pool12Part0015
    gPool1p12_pool12Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0018 : BasePool := (.leaf ⟨((2145, 4230, 990), (-2790,
    495,
    3930), (3330, -2310, 2655)), 0, 0,
    14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0019 : BasePool := (.leaf ⟨((-95, -4370, -2090), (950,
    2033,
    -4294), (4750, -494, 817)), 1, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0020 : BasePool := (.node gPool1p12_pool12Part0018
    gPool1p12_pool12Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0021 : BasePool := (.node gPool1p12_pool12Part0017
    gPool1p12_pool12Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0022 : BasePool := (.leaf ⟨((-1615, -4522, 646), (-1330,
    1121, 4522), (-4370, 1330, -1615)), 2, 6,
    1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0023 : BasePool := (.leaf ⟨((495, 2310, 4230), (-3930,
    2655,
    -990), (-2790, -3330, 2145)), 0, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0024 : BasePool := (.node gPool1p12_pool12Part0022
    gPool1p12_pool12Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0025 : BasePool := (.leaf ⟨((-95, 4294, 2242), (3230,
    -1615,
    3230), (3610, 1558, -2831)), 1, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0026 : BasePool := (.leaf ⟨((-4465, 266, -1862), (1330,
    -2945, -3610), (-1330, -3838, 2641)), 2, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0027 : BasePool := (.node gPool1p12_pool12Part0025
    gPool1p12_pool12Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0028 : BasePool := (.node gPool1p12_pool12Part0024
    gPool1p12_pool12Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0029 : BasePool := (.node gPool1p12_pool12Part0021
    gPool1p12_pool12Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0030 : BasePool := (.node gPool1p12_pool12Part0014
    gPool1p12_pool12Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0031 : BasePool := (.leaf ⟨((2831, 2242, -3230), (-3610,
    -95, -3230), (-1558, 4294,
    1615)), 4, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0032 : BasePool := (.leaf ⟨((4403, 1904, -680), (-1360,
    3995, 2380), (1496, -1972, 4165)),
    2, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0033 : BasePool := (.node gPool1p12_pool12Part0031
    gPool1p12_pool12Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0034 : BasePool := (.leaf ⟨((-221, -4828, -340), (-1972,
    -221, 4420), (-4420, 340, -1955)),
    4, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0035 : BasePool := (.leaf ⟨((-3825, 306, -2958), (-1530,
    -4335, 1530), (-2550, 2142, 3519)), 0, 6,
    0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0036 : BasePool := (.node gPool1p12_pool12Part0034
    gPool1p12_pool12Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0037 : BasePool := (.node gPool1p12_pool12Part0033
    gPool1p12_pool12Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0038 : BasePool := (.leaf ⟨((1215, 2970, -3630), (-2970,
    -2415, -2970), (-3630, 2970,
    1215)), 0, 0, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0039 : BasePool := (.leaf ⟨((-901, 4760, -68), (3400,
    595,
    -3400), (-3332, -680, -3451)), 2,
    2, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0040 : BasePool := (.node gPool1p12_pool12Part0038
    gPool1p12_pool12Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0041 : BasePool := (.leaf ⟨((805, -4580, 1360), (4220,
    35,
    -2380), (2240, 1580, 3995)), 1, 0,
    1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0042 : BasePool := (.leaf ⟨((35, -3820, -2980), (3220,
    2245,
    -2840), (3620, -1960, 2555)), 1, 0, 7,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0043 : BasePool := (.node gPool1p12_pool12Part0041
    gPool1p12_pool12Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0044 : BasePool := (.node gPool1p12_pool12Part0040
    gPool1p12_pool12Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0045 : BasePool := (.node gPool1p12_pool12Part0037
    gPool1p12_pool12Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0046 : BasePool := (.leaf ⟨((-805, -4480, -1660), (-4720,
    485, 980), (-740, 1780,
    -4445)), 1, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0047 : BasePool := (.leaf ⟨((-205, 80, 4840), (3280,
    3565,
    80), (-3560, 3280, -205)), 2,
    0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0048 : BasePool := (.node gPool1p12_pool12Part0046
    gPool1p12_pool12Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0049 : BasePool := (.leaf ⟨((1075, -4720, -200), (-4400,
    -1075, 1720), (-1720, -200, -4525)),
    3, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0050 : BasePool := (.leaf ⟨((-4575, 450, 1530), (954,
    4497,
    1530), (-1278, 1746, -4335)), 0, 1, 1,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0051 : BasePool := (.node gPool1p12_pool12Part0049
    gPool1p12_pool12Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0052 : BasePool := (.node gPool1p12_pool12Part0048
    gPool1p12_pool12Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0053 : BasePool := (.leaf ⟨((4305, 1170, 1890), (198,
    -4305,
    2214), (2214, -1890, -3873)),
    0, 2, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0054 : BasePool := (.leaf ⟨((3825, 1902, -2286), (1530,
    1935, 4170), (2550, -4014, 927)), 0, 6, 18,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0055 : BasePool := (.node gPool1p12_pool12Part0053
    gPool1p12_pool12Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0056 : BasePool := (.leaf ⟨((-1955, -3740, 2380), (-4420,
    1445, -1360), (340, -2720, -3995)), 1, 0,
    0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0057 : BasePool := (.leaf ⟨((-2385, -1530, -3930), (630,
    4335, -2070), (4170, -1530, -1935)), 0, 0, 3,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0058 : BasePool := (.node gPool1p12_pool12Part0056
    gPool1p12_pool12Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0059 : BasePool := (.node gPool1p12_pool12Part0055
    gPool1p12_pool12Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0060 : BasePool := (.node gPool1p12_pool12Part0052
    gPool1p12_pool12Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0061 : BasePool := (.node gPool1p12_pool12Part0045
    gPool1p12_pool12Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0062 : BasePool := (.node gPool1p12_pool12Part0030
    gPool1p12_pool12Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0063 : BasePool := (.leaf ⟨((-3825, -1530, 2550), (2970,
    -2175,
    3150), (150, 4050, 2655)), 0, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0064 : BasePool := (.leaf ⟨((3825, 2970, 150), (-1530,
    2175,
    -4050),
    (-2550, 3150, 2655)), 0, 0, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0065 : BasePool := (.node gPool1p12_pool12Part0063
    gPool1p12_pool12Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0066 : BasePool := (.leaf ⟨((255, 3510, 3330), (-1530,
    -3105, 3390),
    (4590, -1230, 945)), 0, 0, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0067 : BasePool := (.leaf ⟨((-1445, -3740, -2720), (3740,
    731, -2992), (2720,
    -2992, 2669)), 1, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0068 : BasePool := (.node gPool1p12_pool12Part0066
    gPool1p12_pool12Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0069 : BasePool := (.node gPool1p12_pool12Part0065
    gPool1p12_pool12Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0070 : BasePool := (.leaf ⟨((-4165, -2312, 884), (-680,
    -595,
    -4760), (2380, -4216, 187)), 3, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0071 : BasePool := (.leaf ⟨((4195, 2380, 460), (2420,
    -4165,
    -520),
    (140, 680, -4795)), 1, 0, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0072 : BasePool := (.node gPool1p12_pool12Part0070
    gPool1p12_pool12Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0073 : BasePool := (.leaf ⟨((1285, 1180, -4520), (-4580,
    -605, -1460),
    (-920, 4660, 955)), 1, 0, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0074 : BasePool := (.leaf ⟨((-5, 220, 4840), (220, -4835,
    220), (4840, 220,
    -5)), 1, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0075 : BasePool := (.node gPool1p12_pool12Part0073
    gPool1p12_pool12Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0076 : BasePool := (.node gPool1p12_pool12Part0072
    gPool1p12_pool12Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0077 : BasePool := (.node gPool1p12_pool12Part0069
    gPool1p12_pool12Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0078 : BasePool := (.leaf ⟨((955, 3880, 2740), (4280,
    -1915,
    1220),
    (2060, 2180, -3805)), 1, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0079 : BasePool := (.leaf ⟨((-4445, 980, -1660), (-1780,
    -485, 4480), (740,
    4720, 805)), 4, 0, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0080 : BasePool := (.node gPool1p12_pool12Part0078
    gPool1p12_pool12Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0081 : BasePool := (.leaf ⟨((4315, 320, 2180), (880,
    -4645,
    -1060), (2020,
    1340, -4195)), 4, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0082 : BasePool := (.leaf ⟨((1935, -4170, 1530), (-4014,
    -927, 2550), (-1902,
    -2286, -3825)), 0, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0083 : BasePool := (.node gPool1p12_pool12Part0081
    gPool1p12_pool12Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0084 : BasePool := (.node gPool1p12_pool12Part0080
    gPool1p12_pool12Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0085 : BasePool := (.leaf ⟨((-879, -4590, 1278), (-3510,
    -255,
    -3330), (3222, -1530, -3279)), 0, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0086 : BasePool := (.leaf ⟨((-1377, 2790, 3714), (4386,
    -495, 1998),
    (1530, 3930, -2385)), 0, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0087 : BasePool := (.node gPool1p12_pool12Part0085
    gPool1p12_pool12Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0088 : BasePool := (.leaf ⟨((-495, 1470, -4590), (-4230,
    2079, 1122),
    (2310, 4122, 1071)), 0, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0089 : BasePool := (.leaf ⟨((-1215, 1122, -4554), (-2970,
    -3825, -150),
    (-3630, 2754, 1647)), 0, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0090 : BasePool := (.node gPool1p12_pool12Part0088
    gPool1p12_pool12Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0091 : BasePool := (.node gPool1p12_pool12Part0087
    gPool1p12_pool12Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0092 : BasePool := (.node gPool1p12_pool12Part0084
    gPool1p12_pool12Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0093 : BasePool := (.node gPool1p12_pool12Part0077
    gPool1p12_pool12Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0094 : BasePool := (.leaf ⟨((2385, 1998,
    3714), (-3930, -495, 2790), (1530, -4386, 1377)), 0, 5, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0095 : BasePool := (.leaf ⟨((-3105, -3714, 198),
    (-810, 927, 4686), (-3630, 2970, -1215)), 0, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0096 : BasePool := (.node gPool1p12_pool12Part0094
    gPool1p12_pool12Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0097 : BasePool := (.leaf ⟨((-4305, -1170,
    -1890), (-2070, 609, 4338), (-810, 4662, -1041)), 0, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0098 : BasePool := (.leaf ⟨((3105, -3090, 2070),
    (1530, 3519, 2958), (-3390, -1242, 3231)), 0, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0099 : BasePool := (.node gPool1p12_pool12Part0097
    gPool1p12_pool12Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0100 : BasePool := (.node gPool1p12_pool12Part0096
    gPool1p12_pool12Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0101 : BasePool := (.leaf ⟨((485, 980,
    -4720), (4652, -1339, 200), (-1264, -4552, -1075)), 1, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0102 : BasePool := (.leaf ⟨((-4573, -1564,
    -340), (436, -227, -4820), (1540, -4580, 355)), 1, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0103 : BasePool := (.node gPool1p12_pool12Part0101
    gPool1p12_pool12Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0104 : BasePool := (.leaf ⟨((3397, 1396,
    -3160), (2996, -3397, 1720), (-1720, -3160, -3245)), 2, 1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0105 : BasePool := (.leaf ⟨((-595, 2840,
    3880), (2312, -3259, 2740), (4216, 2188, -955)), 2, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0106 : BasePool := (.node gPool1p12_pool12Part0104
    gPool1p12_pool12Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0107 : BasePool := (.node gPool1p12_pool12Part0103
    gPool1p12_pool12Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0108 : BasePool := (.node gPool1p12_pool12Part0100
    gPool1p12_pool12Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0109 : BasePool := (.leaf ⟨((901, -1340, 4568), (68,
    -4645,
    -1376), (4760, 320, -845)), 2, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0110 : BasePool := (.leaf ⟨((5,
    -2728, -4004), (-4840, 179, -128), (220, 4000, -2725)), 2, 5, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0111 : BasePool := (.node gPool1p12_pool12Part0109
    gPool1p12_pool12Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0112 : BasePool := (.leaf ⟨((-955,
    1460, -4520), (-2060, 4027, 1736), (4280, 2264, -173)), 2, 5, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0113 : BasePool := (.leaf ⟨((-1285, 3656,
    2908), (920, 3155, -3560), (-4580, -392, -1531)), 2, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0114 : BasePool := (.node gPool1p12_pool12Part0112
    gPool1p12_pool12Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0115 : BasePool := (.node gPool1p12_pool12Part0111
    gPool1p12_pool12Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0116 : BasePool := (.leaf ⟨((205,
    -3560, -3280), (-2840, -2747, 2804), (-3920, 1804, -2203)), 2, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0117 : BasePool := (.leaf ⟨((-3485,
    -476, 3332), (-980, -4445, -1660), (3220, -1868, 3101)), 2, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0118 : BasePool := (.node gPool1p12_pool12Part0116
    gPool1p12_pool12Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0119 : BasePool := (.leaf ⟨((-2075, -2132, 3824), (2900,
    2501, 2968), (-3280, 3560, 205)), 2, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0120 : BasePool := (.leaf ⟨((635,
    2408, 4156), (-4280, -1619, 1592), (2180, -3880, 1915)), 2, 6, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0121 : BasePool := (.node gPool1p12_pool12Part0119
    gPool1p12_pool12Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0122 : BasePool := (.node gPool1p12_pool12Part0118
    gPool1p12_pool12Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0123 : BasePool := (.node gPool1p12_pool12Part0115
    gPool1p12_pool12Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0124 : BasePool := (.node gPool1p12_pool12Part0108
    gPool1p12_pool12Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0125 : BasePool := (.node gPool1p12_pool12Part0093
    gPool1p12_pool12Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0126 : BasePool := (.node gPool1p12_pool12Part0062
    gPool1p12_pool12Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0127 : BasePool := (.leaf ⟨((-1075, 1720, 4400), (-3896,
    -2875, 172), (2672, -3500,
    2021)), 3, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0128 : BasePool := (.leaf ⟨((-4643, -724, -1180), (476,
    3043, -3740), (1300, -3700, -2845)),
    4, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0129 : BasePool := (.node gPool1p12_pool12Part0127
    gPool1p12_pool12Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0130 : BasePool := (.leaf ⟨((3101, 868, -3620), (3500,
    925,
    3220), (1268, -4676, -35)), 4,
    1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0131 : BasePool := (.leaf ⟨((667, -4144, 2420), (-3056,
    1517, 3440), (-3700, -2000, -2405)), 4, 1, 11,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0132 : BasePool := (.node gPool1p12_pool12Part0130
    gPool1p12_pool12Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0133 : BasePool := (.node gPool1p12_pool12Part0129
    gPool1p12_pool12Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0134 : BasePool := (.leaf ⟨((-2971, -2672, 2740), (-3280,
    3565, -80), (-1972, -1904, -3995)),
    4, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0135 : BasePool := (.leaf ⟨((2845, 2180, 3260), (-3700,
    157,
    3124), (1300, -4324, 1757)), 4, 6, 6,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0136 : BasePool := (.node gPool1p12_pool12Part0134
    gPool1p12_pool12Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0137 : BasePool := (.leaf ⟨((1615, -3230, -3230), (-646,
    -3553, 3230), (-4522, -646, -1615)), 1, 1,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0138 : BasePool := (.leaf ⟨((-4335, 1530, 1530), (1530,
    -255, 4590), (1530, 4590, -255)), 0, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0139 : BasePool := (.node gPool1p12_pool12Part0137
    gPool1p12_pool12Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0140 : BasePool := (.node gPool1p12_pool12Part0136
    gPool1p12_pool12Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0141 : BasePool := (.node gPool1p12_pool12Part0133
    gPool1p12_pool12Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0142 : BasePool := (.leaf ⟨((4335, -2142, 306), (1530,
    3519,
    2958), (-1530, -2550, 3825)),
    0, 6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0143 : BasePool := (.leaf ⟨((1445, -1360, 4420), (-2720,
    -3995, -340), (3740, -2380, -1955)), 2, 0,
    0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0144 : BasePool := (.node gPool1p12_pool12Part0142
    gPool1p12_pool12Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0145 : BasePool := (.leaf ⟨((95, 4750, -950), (4750, 95,
    950), (950, -950, -4655)), 4, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0146 : BasePool := (.leaf ⟨((-2945, 1330, -3610), (-3230,
    1615, 3230), (2090, 4370, -95)), 2, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0147 : BasePool := (.node gPool1p12_pool12Part0145
    gPool1p12_pool12Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0148 : BasePool := (.node gPool1p12_pool12Part0144
    gPool1p12_pool12Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0149 : BasePool := (.leaf ⟨((2145, -2790, -3330), (4230,
    495, 2310), (-990, -3930, 2655)), 0, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0150 : BasePool := (.leaf ⟨((-703, 3610, -3154), (4750,
    95,
    -950), (-646, -3230, -3553)), 3, 2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0151 : BasePool := (.node gPool1p12_pool12Part0149
    gPool1p12_pool12Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0152 : BasePool := (.leaf ⟨((4435, -1880, -520), (-920,
    -3155, 3560), (-1720, -3160, -3245)), 2, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0153 : BasePool := (.leaf ⟨((1215, 3630, 2970), (3630,
    1215,
    -2970), (-2970, 2970, -2415)), 0, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0154 : BasePool := (.node gPool1p12_pool12Part0152
    gPool1p12_pool12Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0155 : BasePool := (.node gPool1p12_pool12Part0151
    gPool1p12_pool12Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0156 : BasePool := (.node gPool1p12_pool12Part0148
    gPool1p12_pool12Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0157 : BasePool := (.node gPool1p12_pool12Part0141
    gPool1p12_pool12Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0158 : BasePool := (.leaf ⟨((1955, 340, -4420), (-4420,
    -221, -1972), (-340, 4828,
    221)), 3, 6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0159 : BasePool := (.leaf ⟨((-205, -880, 4760), (-3920,
    -2765, -680), (2840, -3880, -595)),
    1, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0160 : BasePool := (.node gPool1p12_pool12Part0158
    gPool1p12_pool12Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0161 : BasePool := (.leaf ⟨((-3475, 2000, 2720), (3280,
    1075, 3400), (800, 4280, -2125)),
    1, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0162 : BasePool := (.leaf ⟨((-4835, -220, 220), (-220,
    -5,
    -4840), (220, -4840, -5)), 3, 0, 6,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0163 : BasePool := (.node gPool1p12_pool12Part0161
    gPool1p12_pool12Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0164 : BasePool := (.node gPool1p12_pool12Part0160
    gPool1p12_pool12Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0165 : BasePool := (.leaf ⟨((2385, 3006, 2958), (-3930,
    2817, 306), (-1530, -2550, 3825)),
    0, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0166 : BasePool := (.leaf ⟨((2385, 1134, 4062), (4170,
    63,
    -2466), (-630, 4710, -945)), 0, 5, 13,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0167 : BasePool := (.node gPool1p12_pool12Part0165
    gPool1p12_pool12Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0168 : BasePool := (.leaf ⟨((3995, -1360, -2380), (1360,
    -2669, 3808), (-2380, -3808, -1819)), 1, 5,
    0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0169 : BasePool := (.leaf ⟨((-485, -80, -4820), (-2720,
    -3995, 340), (-3980, 2740, 355)), 1, 0, 15,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0170 : BasePool := (.node gPool1p12_pool12Part0168
    gPool1p12_pool12Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0171 : BasePool := (.node gPool1p12_pool12Part0167
    gPool1p12_pool12Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0172 : BasePool := (.node gPool1p12_pool12Part0164
    gPool1p12_pool12Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0173 : BasePool := (.leaf ⟨((3245, -3560, -520), (-3160,
    -3155, 1880), (-1720, -920,
    -4435)), 3, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0174 : BasePool := (.leaf ⟨((-4205, -880, -2240), (880,
    3635, -3080), (2240, -3080,
    -2995)), 3, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0175 : BasePool := (.node gPool1p12_pool12Part0173
    gPool1p12_pool12Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0176 : BasePool := (.leaf ⟨((609, -1170, 4662), (-2070,
    -4305, -810), (4338, -1890,
    -1041)), 0, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0177 : BasePool := (.leaf ⟨((945, 3738, 2934), (3330,
    -2655,
    2310), (3390, 1566, -3087)),
    0, 5, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0178 : BasePool := (.node gPool1p12_pool12Part0176
    gPool1p12_pool12Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0179 : BasePool := (.node gPool1p12_pool12Part0175
    gPool1p12_pool12Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0180 : BasePool := (.leaf ⟨((4335, 2142, -306), (-630,
    1905,
    4410), (2070, -3906,
    1983)), 0, 6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0181 : BasePool := (.leaf ⟨((-2915, 3820, -620), (964,
    -35,
    -4748), (-3748, -2980, -739)),
    1, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0182 : BasePool := (.node gPool1p12_pool12Part0180
    gPool1p12_pool12Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0183 : BasePool := (.leaf ⟨((205, -2840, -3920), (-3560,
    -2747, 1804), (-3280, 2804,
    -2203)), 1, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0184 : BasePool := (.leaf ⟨((1075, 2224, 4168), (3280,
    2725,
    -2300), (-3400, 3332,
    -901)), 1, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0185 : BasePool := (.node gPool1p12_pool12Part0183
    gPool1p12_pool12Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0186 : BasePool := (.node gPool1p12_pool12Part0182
    gPool1p12_pool12Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0187 : BasePool := (.node gPool1p12_pool12Part0179
    gPool1p12_pool12Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0188 : BasePool := (.node gPool1p12_pool12Part0172
    gPool1p12_pool12Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0189 : BasePool := (.node gPool1p12_pool12Part0157
    gPool1p12_pool12Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0190 : BasePool := (.leaf ⟨((2467, -1844, 3740),
    (-4156, -733, 2380), (-340, -4420, -1955)), 2, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0191 : BasePool := (.leaf ⟨((2915, -124, 3868), (620,
    -4765, -620), (3820, 868, -2851)), 2, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0192 : BasePool := (.node gPool1p12_pool12Part0190
    gPool1p12_pool12Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0193 : BasePool := (.leaf ⟨((-485, 2720, -3980), (-3904,
    2125, 1928), (2828, 3400, 1979)), 3, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0194 : BasePool := (.leaf ⟨((-2395, 4060, -1120), (4060,
    1883,
    -1856), (-1120, -1856, -4333)), 3, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0195 : BasePool := (.node gPool1p12_pool12Part0193
    gPool1p12_pool12Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0196 : BasePool := (.node gPool1p12_pool12Part0192
    gPool1p12_pool12Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0197 : BasePool := (.leaf ⟨((4525, 1256, 1192),
    (-1720, 2875, 3500), (200, -3692, 3131)), 3, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0198 : BasePool := (.leaf ⟨((-3685, -1580, -2720), (1108,
    3269, -3400), (2944, -3208, -2125)), 4, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0199 : BasePool := (.node gPool1p12_pool12Part0197
    gPool1p12_pool12Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0200 : BasePool := (.leaf ⟨((-2915, 2684, -2788),
    (3020, -605, -3740), (-2420, -3988, -1309)), 4, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0201 : BasePool := (.leaf ⟨((3485, 2380, 2380),
    (-2380, 4165, -680), (-2380, -680, 4165)), 4, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0202 : BasePool := (.node gPool1p12_pool12Part0200
    gPool1p12_pool12Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0203 : BasePool := (.node gPool1p12_pool12Part0199
    gPool1p12_pool12Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0204 : BasePool := (.node gPool1p12_pool12Part0196
    gPool1p12_pool12Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0205 : BasePool := (.leaf ⟨((741,
    0, -4788), (0, 4845, 0), (4788, 0, 741)), 0, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0206 : BasePool := (.leaf ⟨((-4335, -1530, 1530), (-306,
    3825, 2958), (-2142, 2550, -3519)), 0, 3, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0207 : BasePool := (.node gPool1p12_pool12Part0205
    gPool1p12_pool12Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0208 : BasePool := (.leaf ⟨((2565, -4104, 228), (2280,
    1197, -4104), (3420, 2280, 2565)), 0, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0209 : BasePool := (.leaf ⟨((1615, 4370, -1330), (3230,
    -95,
    3610), (3230, -2090, -2945)), 4, 0, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0210 : BasePool := (.node gPool1p12_pool12Part0208
    gPool1p12_pool12Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0211 : BasePool := (.node gPool1p12_pool12Part0207
    gPool1p12_pool12Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0212 : BasePool := (.leaf ⟨((4335, 1530, -1530),
    (-2142, 3519, -2550), (306, 2958, 3825)), 0, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0213 : BasePool := (.leaf ⟨((-4275, -2280, 0), (-1368,
    2565, -3876), (1824, -3420, -2907)), 0, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0214 : BasePool := (.node gPool1p12_pool12Part0212
    gPool1p12_pool12Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0215 : BasePool := (.leaf ⟨((2655, -4050, -150),
    (-3150, -2175, 2970), (-2550, -1530, -3825)), 0, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0216 : BasePool := (.leaf ⟨((255, -3330, -3510),
    (4590, -945, 1230), (-1530, -3390, 3105)), 0, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0217 : BasePool := (.node gPool1p12_pool12Part0215
    gPool1p12_pool12Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0218 : BasePool := (.node gPool1p12_pool12Part0214
    gPool1p12_pool12Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0219 : BasePool := (.node gPool1p12_pool12Part0211
    gPool1p12_pool12Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0220 : BasePool := (.node gPool1p12_pool12Part0204
    gPool1p12_pool12Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0221 : BasePool := (.leaf ⟨((3825, 1530, 2550), (-1530,
    4575, -450), (-2550, -450, 4095)), 0, 0, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0222 : BasePool := (.leaf ⟨((3995, 2380, 1360), (2380,
    -1819, -3808), (-1360, 3808, -2669)), 4, 6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0223 : BasePool := (.node gPool1p12_pool12Part0221
    gPool1p12_pool12Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0224 : BasePool := (.leaf ⟨((1819, 3808, 2380), (3808,
    -2669, 1360), (2380, 1360, -3995)), 1, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0225 : BasePool := (.leaf ⟨((-2669,
    2992, -2720), (-2992, 731, 3740), (2720, 3740, 1445)), 1, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0226 : BasePool := (.node gPool1p12_pool12Part0224
    gPool1p12_pool12Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0227 : BasePool := (.node gPool1p12_pool12Part0223
    gPool1p12_pool12Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0228 : BasePool := (.leaf ⟨((4305, 1170, -1890), (-1890,
    4095, -1770), (1170, 2310, 4095)), 0, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0229 : BasePool := (.leaf ⟨((-495,
    690, 4770), (-1470, 4545, -810), (-4590, -1530, -255)), 0, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0230 : BasePool := (.node gPool1p12_pool12Part0228
    gPool1p12_pool12Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0231 : BasePool := (.leaf ⟨((817,
    -2090, 4294), (4750, -95, -950), (494, 4370, 2033)), 1, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0232 : BasePool := (.leaf ⟨((1445, -1360,
    -4420), (4624, 493, 1360), (68, -4624, 1445)), 1, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0233 : BasePool := (.node gPool1p12_pool12Part0231
    gPool1p12_pool12Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0234 : BasePool := (.node gPool1p12_pool12Part0230
    gPool1p12_pool12Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0235 : BasePool := (.node gPool1p12_pool12Part0227
    gPool1p12_pool12Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0236 : BasePool := (.leaf ⟨((-4165, -2380, -680), (-1972,
    3995, -1904), (1496, -1360, -4403)), 2, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0237 : BasePool := (.leaf ⟨((-1615, -1330, -4370), (4522,
    -1121, -1330), (-646, -4522, 1615)), 2, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0238 : BasePool := (.node gPool1p12_pool12Part0236
    gPool1p12_pool12Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0239 : BasePool := (.leaf ⟨((3995, -340, 2720), (340,
    -4709,
    -1088), (2720, 1088, -3859)), 1, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0240 : BasePool := (.leaf ⟨((-3043, -3740, -476), (2924,
    -1955, -3332), (2380, -2380, 3485)), 4, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0241 : BasePool := (.node gPool1p12_pool12Part0239
    gPool1p12_pool12Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0242 : BasePool := (.node gPool1p12_pool12Part0238
    gPool1p12_pool12Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0243 : BasePool := (.leaf ⟨((-2125, 2720, 3400), (-4352,
    -1445, -1564), (136, -3740, 3077)), 2, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0244 : BasePool := (.leaf ⟨((-3485, -3332, 476), (-2380,
    1955, -3740), (2380, -2924, -3043)), 2, 6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0245 : BasePool := (.node gPool1p12_pool12Part0243
    gPool1p12_pool12Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0246 : BasePool := (.leaf ⟨((495, -4770, -690), (4590,
    255,
    1530), (-1470, -810, 4545)), 0, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0247 : BasePool := (.leaf ⟨((-2175, 2970, 3150), (-1530,
    -3825, 2550), (4050, 150, 2655)), 0, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0248 : BasePool := (.node gPool1p12_pool12Part0246
    gPool1p12_pool12Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0249 : BasePool := (.node gPool1p12_pool12Part0245
    gPool1p12_pool12Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0250 : BasePool := (.node gPool1p12_pool12Part0242
    gPool1p12_pool12Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0251 : BasePool := (.node gPool1p12_pool12Part0235
    gPool1p12_pool12Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0252 : BasePool := (.node gPool1p12_pool12Part0220
    gPool1p12_pool12Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0253 : BasePool := (.node gPool1p12_pool12Part0189
    gPool1p12_pool12Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0254 : BasePool := (.node gPool1p12_pool12Part0126
    gPool1p12_pool12Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0255 : BasePool := (.leaf ⟨((3485, -2380, 2380), (980,
    3995,
    2560), (-3220, -1360, 3355)), 2, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0256 : BasePool := (.leaf ⟨((-3825, -1530, 2550), (-1902,
    -1935,
    -4014), (2286, -4170, 927)), 0, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0257 : BasePool := (.node gPool1p12_pool12Part0255
    gPool1p12_pool12Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0258 : BasePool := (.leaf ⟨((-2655, -3150, 2550), (-2310,
    3681, 2142), (-3330, -42, -3519)), 0, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0259 : BasePool := (.leaf ⟨((-2875, -2200, -3220),
    (-1720,
    -2875, 3500), (-3500, 3220, 925)), 1, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0260 : BasePool := (.node gPool1p12_pool12Part0258
    gPool1p12_pool12Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0261 : BasePool := (.node gPool1p12_pool12Part0257
    gPool1p12_pool12Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0262 : BasePool := (.leaf ⟨((1955, -4420, -340),
    (4420, 1915, 520), (-340, -520, 4805)), 1, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0263 : BasePool := (.leaf ⟨((4165, 2380, 680), (-2420,
    4195, 140), (-520, -460, 4795)), 2, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0264 : BasePool := (.node gPool1p12_pool12Part0262
    gPool1p12_pool12Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0265 : BasePool := (.leaf ⟨((2875, 1720, 3500), (2200,
    2875, -3220), (-3220, 3500, 925)), 2, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0266 : BasePool := (.leaf ⟨((-3995, -2740, -80), (340,
    -355,
    -4820), (2720, -3980, 485)), 3, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0267 : BasePool := (.node gPool1p12_pool12Part0265
    gPool1p12_pool12Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0268 : BasePool := (.node gPool1p12_pool12Part0264
    gPool1p12_pool12Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0269 : BasePool := (.node gPool1p12_pool12Part0261
    gPool1p12_pool12Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0270 : BasePool := (.leaf ⟨((-4835, -220,
    -220), (-220, -5, 4840), (-220, 4840, -5)), 4, 0, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0271 : BasePool := (.leaf ⟨((-3105, -3390, -1530),
    (-3546, 2097, 2550), (-1122, 2754, -3825)), 0, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0272 : BasePool := (.node gPool1p12_pool12Part0270
    gPool1p12_pool12Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0273 : BasePool := (.leaf ⟨((4239, -810, 2202),
    (-1230, 3105, 3510), (-1998, -3630, 2511)), 0, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0274 : BasePool := (.leaf ⟨((-3279, -3330, 1278),
    (1530, 255, 4590), (-3222, 3510, 879)), 0, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0275 : BasePool := (.node gPool1p12_pool12Part0273
    gPool1p12_pool12Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0276 : BasePool := (.node gPool1p12_pool12Part0272
    gPool1p12_pool12Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0277 : BasePool := (.leaf ⟨((207, -3090,
    3726), (-2826, -3105, -2418), (3930, -2070, -1935)), 0, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0278 : BasePool := (.leaf ⟨((1473, 4050,
    -2214), (486, 2175, 4302), (4590, -1530, 255)), 0, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0279 : BasePool := (.node gPool1p12_pool12Part0277
    gPool1p12_pool12Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0280 : BasePool := (.leaf ⟨((3633, -3150,
    -594), (-1206, -2175, 4158), (-2970, -2970, -2415)), 0, 3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0281 : BasePool := (.leaf ⟨((4497, 954, 1530),
    (450, -4575, 1530), (1746, -1278, -4335)), 0, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0282 : BasePool := (.node gPool1p12_pool12Part0280
    gPool1p12_pool12Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0283 : BasePool := (.node gPool1p12_pool12Part0279
    gPool1p12_pool12Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0284 : BasePool := (.node gPool1p12_pool12Part0276
    gPool1p12_pool12Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0285 : BasePool := (.node gPool1p12_pool12Part0269
    gPool1p12_pool12Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0286 : BasePool := (.leaf ⟨((-1551, 18, 4590), (-4518,
    849,
    -1530), (-810, -4770, -255)), 0, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0287 : BasePool := (.leaf ⟨((-1377, 4386, -1530), (1530,
    1935, 4170), (4386, 702, -1935)), 0, 4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0288 : BasePool := (.node gPool1p12_pool12Part0286
    gPool1p12_pool12Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0289 : BasePool := (.leaf ⟨((3825, -306, 2958), (150,
    4833,
    306), (-2970, -150, 3825)), 0, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0290 : BasePool := (.leaf ⟨((-495,
    -4818, -126), (-4230, 495, -2310), (2310, -126, -4257)), 0, 6, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0291 : BasePool := (.node gPool1p12_pool12Part0289
    gPool1p12_pool12Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0292 : BasePool := (.node gPool1p12_pool12Part0288
    gPool1p12_pool12Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0293 : BasePool := (.leaf ⟨((4095, 2310, 1170), (450,
    1521,
    -4578), (-2550, 3978, 1071)), 0, 6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0294 : BasePool := (.leaf ⟨((3105,
    1794, 3258), (-3510, 2817, 1794), (-1230, -3510, 3105)), 0, 6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0295 : BasePool := (.node gPool1p12_pool12Part0293
    gPool1p12_pool12Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0296 : BasePool := (.leaf ⟨((-955,
    4520, 1460), (920, -1285, 4580), (4660, 1180, -605)), 1, 0, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0297 : BasePool := (.leaf ⟨((-2275, 1220,
    -4100), (-700, 4475, 1720), (4220, 1400, -1925)), 2, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0298 : BasePool := (.node gPool1p12_pool12Part0296
    gPool1p12_pool12Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0299 : BasePool := (.node gPool1p12_pool12Part0295
    gPool1p12_pool12Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0300 : BasePool := (.node gPool1p12_pool12Part0292
    gPool1p12_pool12Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0301 : BasePool := (.leaf ⟨((-3995, -2720, -340), (-2320,
    3035, 2980), (-1460, 2620, -3805)), 2, 0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0302 : BasePool := (.leaf ⟨((3995, 980, 2560), (-2380,
    3485,
    2380), (-1360, -3220, 3355)), 2, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0303 : BasePool := (.node gPool1p12_pool12Part0301
    gPool1p12_pool12Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0304 : BasePool := (.leaf ⟨((-4165, -2420, -520), (-2380,
    4195, -460), (680, -140, -4795)), 3, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0305 : BasePool := (.leaf ⟨((635, -4280, -2180), (-1880,
    -2245, 3860), (-4420, 340, -1955)), 4, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0306 : BasePool := (.node gPool1p12_pool12Part0304
    gPool1p12_pool12Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0307 : BasePool := (.node gPool1p12_pool12Part0303
    gPool1p12_pool12Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0308 : BasePool := (.leaf ⟨((-3355, -1760, -3020), (3440,
    -2405, -2420), (-620, -3820, 2915)), 4, 0, 10,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0309 : BasePool := (.leaf ⟨((-4239, -2202, 810), (1998,
    -2511, 3630), (-1230, 3510, 3105)), 0, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0310 : BasePool := (.node gPool1p12_pool12Part0308
    gPool1p12_pool12Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0311 : BasePool := (.leaf ⟨((4335, 630, 2070), (306,
    -4767,
    810), (2142, -594, -4305)), 0, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0312 : BasePool := (.leaf ⟨((-255, 810, -4770), (2754,
    -3903, -810), (-3978, -2754, -255)), 0, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0313 : BasePool := (.node gPool1p12_pool12Part0311
    gPool1p12_pool12Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0314 : BasePool := (.node gPool1p12_pool12Part0310
    gPool1p12_pool12Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0315 : BasePool := (.node gPool1p12_pool12Part0307
    gPool1p12_pool12Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0316 : BasePool := (.node gPool1p12_pool12Part0300
    gPool1p12_pool12Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0317 : BasePool := (.node gPool1p12_pool12Part0285
    gPool1p12_pool12Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0318 : BasePool := (.leaf ⟨((3969, -1770, 2142), (-450,
    -4095, -2550), (2742,
    1890, -3519)), 0, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0319 : BasePool := (.leaf ⟨((-255, 1530, -4590), (558,
    4575,
    1494), (4806, -450,
    -417)), 0, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0320 : BasePool := (.node gPool1p12_pool12Part0318
    gPool1p12_pool12Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0321 : BasePool := (.leaf ⟨((-1377, 1530, -4386), (-3714,
    2385, 1998), (2790, 3930,
    495)), 0, 2, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0322 : BasePool := (.leaf ⟨((927, -810, -4686), (3714,
    3105,
    198), (2970, -3630, 1215)), 0,
    3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0323 : BasePool := (.node gPool1p12_pool12Part0321
    gPool1p12_pool12Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0324 : BasePool := (.node gPool1p12_pool12Part0320
    gPool1p12_pool12Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0325 : BasePool := (.leaf ⟨((417, -450, -4806), (1494,
    -4575, 558), (-4590, -1530,
    -255)), 0, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0326 : BasePool := (.leaf ⟨((3105, 3630, 810), (198,
    -1215,
    4686), (3714, -2970, -927)), 0,
    3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0327 : BasePool := (.node gPool1p12_pool12Part0325
    gPool1p12_pool12Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0328 : BasePool := (.leaf ⟨((1071, -1170, -4578), (-2550,
    -4095, 450), (-3978, 2310, -1521)),
    0, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0329 : BasePool := (.leaf ⟨((255, -4590, 1530), (4806,
    417,
    450), (-558, 1494, 4575)), 0, 4, 7,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0330 : BasePool := (.node gPool1p12_pool12Part0328
    gPool1p12_pool12Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0331 : BasePool := (.node gPool1p12_pool12Part0327
    gPool1p12_pool12Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0332 : BasePool := (.node gPool1p12_pool12Part0324
    gPool1p12_pool12Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0333 : BasePool := (.leaf ⟨((-495, -690, 4770), (4554,
    1503,
    690), (-1578, 4554,
    495)), 0, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0334 : BasePool := (.leaf ⟨((-4335, -2070, 630), (306,
    -1983, -4410), (2142, -3906, 1905)),
    0, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0335 : BasePool := (.node gPool1p12_pool12Part0333
    gPool1p12_pool12Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0336 : BasePool := (.leaf ⟨((1071, -378, -4710), (1122,
    -4671, 630), (-4590, -1230, -945)),
    0, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0337 : BasePool := (.leaf ⟨((255, 810, 4770), (-2754,
    -3903,
    810), (3978, -2754, 255)), 0, 4, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0338 : BasePool := (.node gPool1p12_pool12Part0336
    gPool1p12_pool12Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0339 : BasePool := (.node gPool1p12_pool12Part0335
    gPool1p12_pool12Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0340 : BasePool := (.leaf ⟨((-3105, 1530, 3390), (3090,
    3519, 1242), (-2070, 2958, -3231)),
    0, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0341 : BasePool := (.leaf ⟨((-945, -1230, -4590), (-630,
    4671, -1122), (4710, 378, -1071)), 0, 5, 4,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0342 : BasePool := (.node gPool1p12_pool12Part0340
    gPool1p12_pool12Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0343 : BasePool := (.leaf ⟨((4545, -690, 1530), (1530,
    3519,
    -2958), (-690, 3258, 3519)), 0, 5, 4,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0344 : BasePool := (.leaf ⟨((945, 3330, -3390), (-1770,
    -2961, -3402), (-4410, 1902, 639)), 0, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0345 : BasePool := (.node gPool1p12_pool12Part0343
    gPool1p12_pool12Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0346 : BasePool := (.node gPool1p12_pool12Part0342
    gPool1p12_pool12Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0347 : BasePool := (.node gPool1p12_pool12Part0339
    gPool1p12_pool12Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0348 : BasePool := (.node gPool1p12_pool12Part0332
    gPool1p12_pool12Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0349 : BasePool := (.leaf ⟨((3105, 3258, -1794), (1230,
    -3105, -3510), (-3510, 1794,
    -2817)), 0, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0350 : BasePool := (.leaf ⟨((3293, 740, 3476), (-1780,
    4445,
    740), (-3076, -1780, 3293)),
    1, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0351 : BasePool := (.node gPool1p12_pool12Part0349
    gPool1p12_pool12Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0352 : BasePool := (.leaf ⟨((-4387, -1180, -1684), (1580,
    605, -4540), (1316, -4660, -163)),
    1, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0353 : BasePool := (.leaf ⟨((187, -3020, 3784), (2380,
    3355,
    2560), (-4216, 1760, 1613)), 1, 3, 17,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0354 : BasePool := (.node gPool1p12_pool12Part0352
    gPool1p12_pool12Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0355 : BasePool := (.node gPool1p12_pool12Part0351
    gPool1p12_pool12Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0356 : BasePool := (.leaf ⟨((901, 520, 4732), (-1768,
    -4435,
    824), (4420, -1880, -635)), 1,
    3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0357 : BasePool := (.leaf ⟨((2149, -3632, 2380), (-3920,
    -2765, -680), (1868, -1624, -4165)), 1, 4,
    1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0358 : BasePool := (.node gPool1p12_pool12Part0356
    gPool1p12_pool12Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0359 : BasePool := (.leaf ⟨((-3995, -752, -2636), (-1360,
    4589, 752), (2380, 1360, -3995)), 1, 5,
    17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0360 : BasePool := (.leaf ⟨((-1883, 1456, 4220), (-4144,
    1133, -2240), (-1660, -4480, 805)), 2, 1, 15,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0361 : BasePool := (.node gPool1p12_pool12Part0359
    gPool1p12_pool12Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0362 : BasePool := (.node gPool1p12_pool12Part0358
    gPool1p12_pool12Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0363 : BasePool := (.node gPool1p12_pool12Part0355
    gPool1p12_pool12Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0364 : BasePool := (.leaf ⟨((-91, 1220, -4688), (-4412,
    1915, 584), (2000, 4280,
    1075)), 2, 2, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0365 : BasePool := (.leaf ⟨((-3355, -2560, 2380), (3392,
    -3181, 1360), (844, 2608, 3995)),
    2, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0366 : BasePool := (.node gPool1p12_pool12Part0364
    gPool1p12_pool12Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0367 : BasePool := (.leaf ⟨((-4643, -476, -1300), (-724,
    -3043, 3700), (-1180, 3740, 2845)),
    2, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0368 : BasePool := (.leaf ⟨((4261, -548, 2240), (1060,
    4645,
    -880), (-2048, 1264, 4205)), 2, 4, 5,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0369 : BasePool := (.node gPool1p12_pool12Part0367
    gPool1p12_pool12Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0370 : BasePool := (.node gPool1p12_pool12Part0366
    gPool1p12_pool12Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0371 : BasePool := (.leaf ⟨((-2203, 2804, 3280), (1804,
    -2747, 3560), (3920, 2840, 205)), 2,
    4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0372 : BasePool := (.leaf ⟨((1253, -2704, 3820), (-4496,
    403, 1760), (-1300, -4000, -2405)), 2, 4, 15,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0373 : BasePool := (.node gPool1p12_pool12Part0371
    gPool1p12_pool12Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0374 : BasePool := (.leaf ⟨((-221, 4828, -340), (-340,
    -355,
    -4820), (-4828, -196, 355)), 2, 4, 18,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0375 : BasePool := (.leaf ⟨((901, 4732, -520), (4420,
    -635,
    1880), (1768, -824, -4435)), 2, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0376 : BasePool := (.node gPool1p12_pool12Part0374
    gPool1p12_pool12Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0377 : BasePool := (.node gPool1p12_pool12Part0373
    gPool1p12_pool12Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0378 : BasePool := (.node gPool1p12_pool12Part0370
    gPool1p12_pool12Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0379 : BasePool := (.node gPool1p12_pool12Part0363
    gPool1p12_pool12Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0380 : BasePool := (.node gPool1p12_pool12Part0348
    gPool1p12_pool12Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0381 : BasePool := (.node gPool1p12_pool12Part0317
    gPool1p12_pool12Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0382 : BasePool := (.leaf ⟨((2629, -1972, -3560), (-2420,
    -4165, 520),
    (-3272, 1496, -3245)), 3, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0383 : BasePool := (.leaf ⟨((-763, 1384, 4580), (-2984,
    -3763, 640), (3740,
    -2720, 1445)), 3, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0384 : BasePool := (.node gPool1p12_pool12Part0382
    gPool1p12_pool12Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0385 : BasePool := (.leaf ⟨((-3995, 2636, -752), (-2380,
    -3995, -1360),
    (-1360, -752, 4589)), 3, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0386 : BasePool := (.leaf ⟨((-4315, -1916, 1088), (2180,
    -3365, 2720), (-320,
    2912, 3859)), 3, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0387 : BasePool := (.node gPool1p12_pool12Part0385
    gPool1p12_pool12Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0388 : BasePool := (.node gPool1p12_pool12Part0384
    gPool1p12_pool12Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0389 : BasePool := (.leaf ⟨((2245, 3860, 1880), (3628,
    -571,
    -3160),
    (-2296, 2872, -3155)), 4, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0390 : BasePool := (.leaf ⟨((3677, 2740, 1564), (-2980,
    3805, 340), (-1036,
    -1220, 4573)), 4, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0391 : BasePool := (.node gPool1p12_pool12Part0389
    gPool1p12_pool12Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0392 : BasePool := (.leaf ⟨((4421, -200, 1972), (872,
    4525,
    -1496), (-1780,
    1720, 4165)), 4, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0393 : BasePool := (.leaf ⟨((3805, -2620, 1460), (-1516,
    355, 4588), (-2588, -4060,
    -541)), 4, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0394 : BasePool := (.node gPool1p12_pool12Part0392
    gPool1p12_pool12Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0395 : BasePool := (.node gPool1p12_pool12Part0391
    gPool1p12_pool12Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0396 : BasePool := (.node gPool1p12_pool12Part0388
    gPool1p12_pool12Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0397 : BasePool := (.leaf ⟨((-389, 4100, 2552), (3652,
    1925,
    -2536), (-3160, 1720, -3245)), 4, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0398 : BasePool := (.leaf ⟨((-37, -3260, -3584), (-4420,
    -1445,
    1360), (-1984, 3280, -2963)), 4, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0399 : BasePool := (.node gPool1p12_pool12Part0397
    gPool1p12_pool12Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0400 : BasePool := (.leaf ⟨((4685, 520, 1120), (584,
    -4805,
    -212), (1088, 340, -4709)), 4, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0401 : BasePool := (.leaf ⟨((-2011, 3748, 2320), (-2980,
    -3035, 2320),
    (3248, -464, 3565)), 4, 4, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0402 : BasePool := (.node gPool1p12_pool12Part0400
    gPool1p12_pool12Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0403 : BasePool := (.node gPool1p12_pool12Part0399
    gPool1p12_pool12Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0404 : BasePool := (.leaf ⟨((-1715, 2456, -3808), (-680,
    -4165, -2380), (-4480, -308, 1819)), 4, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0405 : BasePool := (.leaf ⟨((2405, -2420, -3440), (-3700,
    667,
    -3056), (2000, 4144, -1517)), 4, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0406 : BasePool := (.node gPool1p12_pool12Part0404
    gPool1p12_pool12Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0407 : BasePool := (.leaf ⟨((3805, 2180, 2060), (-1460,
    4253,
    -1804), (-2620, 796, 3997)), 4, 6, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0408 : BasePool := (.leaf ⟨((285, -3420, 3420), (-3420,
    -2565, -2280),
    (3420, -2280, -2565)), 0, 0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0409 : BasePool := (.node gPool1p12_pool12Part0407
    gPool1p12_pool12Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0410 : BasePool := (.node gPool1p12_pool12Part0406
    gPool1p12_pool12Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0411 : BasePool := (.node gPool1p12_pool12Part0403
    gPool1p12_pool12Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0412 : BasePool := (.node gPool1p12_pool12Part0396
    gPool1p12_pool12Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0413 : BasePool := (.leaf ⟨((-2907, 0, 3876),
    (1824, -4275, 1368), (3420, 2280, 2565)), 0, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0414 : BasePool := (.leaf ⟨((595, 4760, -680), (680, 595,
    4760), (4760, -680, -595)), 3, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0415 : BasePool := (.node gPool1p12_pool12Part0413
    gPool1p12_pool12Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0416 : BasePool := (.leaf ⟨((-1445, -3740, -2720), (1564,
    -3077, 3400), (-4352, 136, 2125)), 1, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0417 : BasePool := (.leaf ⟨((-221, -1972, 4420), (-4828,
    -221,
    -340), (340, -4420, -1955)), 3, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0418 : BasePool := (.node gPool1p12_pool12Part0416
    gPool1p12_pool12Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0419 : BasePool := (.node gPool1p12_pool12Part0415
    gPool1p12_pool12Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0420 : BasePool := (.leaf ⟨((-3743, 950, -2926), (1330,
    4655, -190), (2774, -950, -3857)), 4, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0421 : BasePool := (.leaf ⟨((-945, 3330, 3390), (-3738,
    -2655,
    1566), (2934, -2310, 3087)), 0, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0422 : BasePool := (.node gPool1p12_pool12Part0420
    gPool1p12_pool12Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0423 : BasePool := (.leaf ⟨((-1905, 4410, -630), (3150,
    849,
    -3582), (-3150, -1818, -3201)), 0, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0424 : BasePool := (.leaf ⟨((1445, 3740, 2720), (3260,
    -2845,
    2180), (3280, 1180, -3365)), 1, 0, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0425 : BasePool := (.node gPool1p12_pool12Part0423
    gPool1p12_pool12Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0426 : BasePool := (.node gPool1p12_pool12Part0422
    gPool1p12_pool12Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0427 : BasePool := (.node gPool1p12_pool12Part0419
    gPool1p12_pool12Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0428 : BasePool := (.leaf ⟨((-3685, -2720,
    1580), (-880, -1445, -4540), (3020, -3740, 605)), 3, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0429 : BasePool := (.leaf ⟨((-1075, -4400, 1720),
    (-4720, 1075, -200), (-200, -1720, -4525)), 4, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0430 : BasePool := (.node gPool1p12_pool12Part0428
    gPool1p12_pool12Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0431 : BasePool := (.leaf ⟨((-4525, -200, 1720),
    (1720, -1075, 4400), (200, 4720, 1075)), 4, 0, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0432 : BasePool := (.leaf ⟨((-1565, 4580, -220), (4420,
    1445, -1360), (-1220, -640, -4645)), 4, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0433 : BasePool := (.node gPool1p12_pool12Part0431
    gPool1p12_pool12Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0434 : BasePool := (.node gPool1p12_pool12Part0430
    gPool1p12_pool12Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0435 : BasePool := (.leaf ⟨((-1071, -2550,
    3978), (-3150, -2655, -2550), (3522, -3150, -1071)), 0, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0436 : BasePool := (.leaf ⟨((-4091, -200,
    2588), (2488, 1075, 4016), (-740, 4720, -805)), 2, 3, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0437 : BasePool := (.node gPool1p12_pool12Part0435
    gPool1p12_pool12Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0438 : BasePool := (.leaf ⟨((-3931, -1808,
    -2180), (880, 2765, -3880), (2692, -3544, -1915)), 4, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0439 : BasePool := (.leaf ⟨((-1115, 4580,
    -1120), (4708, 1019, -520), (-256, -1208, -4685)), 4, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0440 : BasePool := (.node gPool1p12_pool12Part0438
    gPool1p12_pool12Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0441 : BasePool := (.node gPool1p12_pool12Part0437
    gPool1p12_pool12Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0442 : BasePool := (.node gPool1p12_pool12Part0434
    gPool1p12_pool12Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0443 : BasePool := (.node gPool1p12_pool12Part0427
    gPool1p12_pool12Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0444 : BasePool := (.node gPool1p12_pool12Part0412
    gPool1p12_pool12Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0445 : BasePool := (.leaf ⟨((-3451, -680, -3332), (-2968,
    -1715, 3424), (-1660, 4480, 805)), 4, 3,
    9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0446 : BasePool := (.leaf ⟨((-2555, 3620, -1960), (-484,
    -2555, -4088), (-4088, -1960, 1709)), 4, 3, 15,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0447 : BasePool := (.node gPool1p12_pool12Part0445
    gPool1p12_pool12Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0448 : BasePool := (.leaf ⟨((-635, -4420, 1880), (-4732,
    901, 520), (-824, -1768, -4435)), 4, 4, 3,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0449 : BasePool := (.leaf ⟨((2693, 3076, -2600), (1724,
    -3707, -2600), (-3640, 520, -3155)), 4, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0450 : BasePool := (.node gPool1p12_pool12Part0448
    gPool1p12_pool12Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0451 : BasePool := (.node gPool1p12_pool12Part0447
    gPool1p12_pool12Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0452 : BasePool := (.leaf ⟨((817, 4750, 494), (-2090,
    -95,
    4370), (4294, -950, 2033)), 2, 3, 15,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0453 : BasePool := (.leaf ⟨((-95, -3610, 3230), (-4750,
    703,
    646), (-950, -3154, -3553)), 4, 6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0454 : BasePool := (.node gPool1p12_pool12Part0452
    gPool1p12_pool12Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0455 : BasePool := (.leaf ⟨((-2145, 990, 4230), (-3330,
    2655, -2310), (-2790, -3930, -495)), 0, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0456 : BasePool := (.leaf ⟨((-1955, 3740, -2380), (3740,
    -5,
    -3080), (-2380, -3080, -2885)), 4, 0, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0457 : BasePool := (.node gPool1p12_pool12Part0455
    gPool1p12_pool12Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0458 : BasePool := (.node gPool1p12_pool12Part0454
    gPool1p12_pool12Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0459 : BasePool := (.node gPool1p12_pool12Part0451
    gPool1p12_pool12Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0460 : BasePool := (.leaf ⟨((-3105, 2418, 2826), (-2070,
    1935, -3930), (-3090, -3726,
    -207)), 0, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0461 : BasePool := (.leaf ⟨((3375, 3150, 1470), (-3150,
    1905, 3150), (1470, -3150, 3375)),
    0, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0462 : BasePool := (.node gPool1p12_pool12Part0460
    gPool1p12_pool12Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0463 : BasePool := (.leaf ⟨((1729, -4522, -190), (4370,
    1615, 1330), (-1178, -646, 4655)),
    4, 4, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0464 : BasePool := (.leaf ⟨((1955, -1564, -4148), (-340,
    -4573, 1564), (-4420, -340, -1955)), 2, 6,
    0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0465 : BasePool := (.node gPool1p12_pool12Part0463
    gPool1p12_pool12Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0466 : BasePool := (.node gPool1p12_pool12Part0462
    gPool1p12_pool12Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0467 : BasePool := (.leaf ⟨((-1935, 4014, -1902), (-4170,
    -927, 2286), (1530, 2550,
    3825)), 0, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0468 : BasePool := (.leaf ⟨((-805, -4480, 1660), (-2240,
    -1133, -4144), (4220, -1456,
    -1883)), 2, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0469 : BasePool := (.node gPool1p12_pool12Part0467
    gPool1p12_pool12Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0470 : BasePool := (.leaf ⟨((2779, 1328, -3740), (-2000,
    -3475, -2720), (-3428,
    3104, -1445)), 3, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0471 : BasePool := (.leaf ⟨((581, -140, -4808), (-692,
    -4795, 56), (-4760, 680,
    -595)), 4, 3, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0472 : BasePool := (.node gPool1p12_pool12Part0470
    gPool1p12_pool12Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0473 : BasePool := (.node gPool1p12_pool12Part0469
    gPool1p12_pool12Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0474 : BasePool := (.node gPool1p12_pool12Part0466
    gPool1p12_pool12Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0475 : BasePool := (.node gPool1p12_pool12Part0459
    gPool1p12_pool12Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0476 : BasePool := (.leaf ⟨((1445, -3260, 3280), (-68,
    -3451, -3400), (4624, 968, -1075)), 4, 4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0477 : BasePool := (.leaf ⟨((-1445, 1360, -4420), (4624,
    493,
    -1360), (68, -4624, -1445)), 2, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0478 : BasePool := (.node gPool1p12_pool12Part0476
    gPool1p12_pool12Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0479 : BasePool := (.leaf ⟨((-3201, 630, -3582), (3150,
    -1905,
    -3150), (-1818, -4410, 849)), 0, 3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0480 : BasePool := (.leaf ⟨((2405, 3980, -1360), (-620,
    1885, 4420),
    (4160, -2020, 1445)), 1, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0481 : BasePool := (.node gPool1p12_pool12Part0479
    gPool1p12_pool12Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0482 : BasePool := (.node gPool1p12_pool12Part0478
    gPool1p12_pool12Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0483 : BasePool := (.leaf ⟨((255, 3978, -2754), (-3330,
    2145,
    2790), (3510, 1746, 2847)), 0, 6, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0484 : BasePool := (.leaf ⟨((-595, 1400, -4600), (-680,
    -4613, -1316),
    (-4760, 484, 763)), 1, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0485 : BasePool := (.node gPool1p12_pool12Part0483
    gPool1p12_pool12Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0486 : BasePool := (.leaf ⟨((-2175, -3150, 2970), (-4050,
    2655, -150),
    (-1530, -2550, -3825)), 0, 0, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0487 : BasePool := (.leaf ⟨((805, 4480, -1660), (-4720,
    485,
    -980), (-740,
    1780, 4445)), 2, 0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0488 : BasePool := (.node gPool1p12_pool12Part0486
    gPool1p12_pool12Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0489 : BasePool := (.node gPool1p12_pool12Part0485
    gPool1p12_pool12Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0490 : BasePool := (.node gPool1p12_pool12Part0482
    gPool1p12_pool12Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0491 : BasePool := (.leaf ⟨((-1445, 3740, -2720), (-1564,
    -3077, -3400), (-4352, -136, 2125)), 3, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0492 : BasePool := (.leaf ⟨((-1885, 4420, 620), (2020,
    1445,
    -4160), (-3980, -1360, -2405)), 3, 0, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0493 : BasePool := (.node gPool1p12_pool12Part0491
    gPool1p12_pool12Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0494 : BasePool := (.leaf ⟨((2145, -990, -4230), (-234,
    -4737, 990), (-4338, -234, -2145)), 0, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0495 : BasePool := (.leaf ⟨((955, 4280, 2060), (-4520,
    173,
    1736), (1460, -2264, 4027)), 4, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0496 : BasePool := (.node gPool1p12_pool12Part0494
    gPool1p12_pool12Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0497 : BasePool := (.node gPool1p12_pool12Part0493
    gPool1p12_pool12Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0498 : BasePool := (.leaf ⟨((95, 2090, -4370), (-3610,
    2945, 1330), (3230, 3230, 1615)), 2, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0499 : BasePool := (.leaf ⟨((4465, -1330, 1330), (-1862,
    -2641,
    3610), (-266, -3838, -2945)), 3, 1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0500 : BasePool := (.node gPool1p12_pool12Part0498
    gPool1p12_pool12Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0501 : BasePool := (.leaf ⟨((-945, 3390, -3330), (1230,
    -3105,
    -3510), (-4590, -1530, -255)), 0, 0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0502 : BasePool := (.leaf ⟨((-1955, -2924, -3332),
    (-3740,
    3043,
    -476), (2380, 2380, -3485)), 1, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0503 : BasePool := (.node gPool1p12_pool12Part0501
    gPool1p12_pool12Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0504 : BasePool := (.node gPool1p12_pool12Part0500
    gPool1p12_pool12Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0505 : BasePool := (.node gPool1p12_pool12Part0497
    gPool1p12_pool12Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0506 : BasePool := (.node gPool1p12_pool12Part0490
    gPool1p12_pool12Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0507 : BasePool := (.node gPool1p12_pool12Part0475
    gPool1p12_pool12Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0508 : BasePool := (.node gPool1p12_pool12Part0444
    gPool1p12_pool12Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0509 : BasePool := (.node gPool1p12_pool12Part0381
    gPool1p12_pool12Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p12_pool12Part0510 : BasePool := (.node gPool1p12_pool12Part0254
    gPool1p12_pool12Part0509)

/-- Generated certificate root. -/
noncomputable def pool12 : BasePool := gPool1p12_pool12Part0510

theorem pool12_ok : poolValid 17 19 dirs17 dirs19 pool12 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
