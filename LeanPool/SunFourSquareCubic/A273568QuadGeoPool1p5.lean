/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p5 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool5` for the quad geo pool1p5 case. -/
noncomputable abbrev gPool1p5_pool5Part0000 : BasePool := (.leaf ⟨((-1615, -3230, -3230), (-3686,
    2945, -1102), (2698, 2090, -3439)), 4, 3, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0001 : BasePool := (.leaf ⟨((635, 4280, 2180), (1880,
    -2245,
    3860), (4420, 340, -1955)), 1, 0, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0002 : BasePool := (.node gPool1p5_pool5Part0000
    gPool1p5_pool5Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0003 : BasePool := (.leaf ⟨((-3355, 1760, 3020), (-3440,
    -2405,
    -2420), (620, -3820, 2915)), 1, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0004 : BasePool := (.leaf ⟨((-4165, 2420, 520), (2380,
    4195,
    -460),
    (-680, -140, -4795)), 2, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0005 : BasePool := (.node gPool1p5_pool5Part0003
    gPool1p5_pool5Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0006 : BasePool := (.node gPool1p5_pool5Part0002
    gPool1p5_pool5Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0007 : BasePool := (.leaf ⟨((-3995, 2720, 340), (2320,
    3035,
    2980), (1460, 2620, -3805)), 3, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0008 : BasePool := (.leaf ⟨((-2275, -1220, 4100), (700,
    4475,
    1720),
    (-4220, 1400, -1925)), 3, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0009 : BasePool := (.node gPool1p5_pool5Part0007
    gPool1p5_pool5Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0010 : BasePool := (.leaf ⟨((3995, -980, -2560), (2380,
    3485,
    2380),
    (1360, -3220, 3355)), 3, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0011 : BasePool := (.leaf ⟨((-955, -4520, -1460), (-920,
    -1285, 4580),
    (-4660, 1180, -605)), 4, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0012 : BasePool := (.node gPool1p5_pool5Part0010
    gPool1p5_pool5Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0013 : BasePool := (.node gPool1p5_pool5Part0009
    gPool1p5_pool5Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0014 : BasePool := (.node gPool1p5_pool5Part0006
    gPool1p5_pool5Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0015 : BasePool := (.leaf ⟨((1445, 1360, 4420),
    (4160, -2405, -620), (2020, 3980, -1885)), 4, 0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0016 : BasePool := (.leaf ⟨((-495, 690, -4770), (-4554,
    1503, 690), (1578, 4554, 495)), 0, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0017 : BasePool := (.node gPool1p5_pool5Part0015
    gPool1p5_pool5Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0018 : BasePool := (.leaf ⟨((255, 4590, -1530), (-4806,
    417,
    450), (558, 1494, 4575)), 0, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0019 : BasePool := (.leaf ⟨((-2175, -3150, -2970), (-3654,
    -447, 3150),
    (-2322, 3654, -2175)), 0, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0020 : BasePool := (.node gPool1p5_pool5Part0018
    gPool1p5_pool5Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0021 : BasePool := (.node gPool1p5_pool5Part0017
    gPool1p5_pool5Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0022 : BasePool := (.leaf ⟨((-4335, 2070, -630), (-306,
    -1983, -4410), (-2142, -3906, 1905)), 0, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0023 : BasePool := (.leaf ⟨((1071, 378, 4710), (-1122,
    -4671,
    630), (4590, -1230, -945)), 0, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0024 : BasePool := (.node gPool1p5_pool5Part0022
    gPool1p5_pool5Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0025 : BasePool := (.leaf ⟨((-1377, 714, 4590), (-4590,
    -945,
    -1230), (714, -4698, 945)), 0, 1, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0026 : BasePool := (.leaf ⟨((255, -810, -4770), (2754,
    -3903,
    810),
    (-3978, -2754, 255)), 0, 1, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0027 : BasePool := (.node gPool1p5_pool5Part0025
    gPool1p5_pool5Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0028 : BasePool := (.node gPool1p5_pool5Part0024
    gPool1p5_pool5Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0029 : BasePool := (.node gPool1p5_pool5Part0021
    gPool1p5_pool5Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0030 : BasePool := (.node gPool1p5_pool5Part0014
    gPool1p5_pool5Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0031 : BasePool := (.leaf ⟨((927, 810,
    4686), (-3714, 3105, 198), (-2970, -3630, 1215)), 0, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0032 : BasePool := (.leaf ⟨((3105, -3630, -810),
    (-198, -1215, 4686), (-3714, -2970, -927)), 0, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0033 : BasePool := (.node gPool1p5_pool5Part0031
    gPool1p5_pool5Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0034 : BasePool := (.leaf ⟨((417, 450, 4806),
    (-1494, -4575, 558), (4590, -1530, -255)), 0, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0035 : BasePool := (.leaf ⟨((3663, 3150, -366), (3066,
    -3375, 1638), (810, -1470, -4545)), 0, 2, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0036 : BasePool := (.node gPool1p5_pool5Part0034
    gPool1p5_pool5Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0037 : BasePool := (.node gPool1p5_pool5Part0033
    gPool1p5_pool5Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0038 : BasePool := (.leaf ⟨((1215, -2970,
    -3630), (1122, 3825, -2754), (4554, -150, 1647)), 0, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0039 : BasePool := (.leaf ⟨((1071, 1170, 4578),
    (2550, -4095, 450), (3978, 2310, -1521)), 0, 2, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0040 : BasePool := (.node gPool1p5_pool5Part0038
    gPool1p5_pool5Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0041 : BasePool := (.leaf ⟨((3969, 1770, -2142),
    (450, -4095, -2550), (-2742, 1890, -3519)), 0, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0042 : BasePool := (.leaf ⟨((-255, -1530, 4590), (-558,
    4575, 1494), (-4806, -450, -417)), 0, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0043 : BasePool := (.node gPool1p5_pool5Part0041
    gPool1p5_pool5Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0044 : BasePool := (.node gPool1p5_pool5Part0040
    gPool1p5_pool5Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0045 : BasePool := (.node gPool1p5_pool5Part0037
    gPool1p5_pool5Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0046 : BasePool := (.leaf ⟨((-1377,
    -1530, 4386), (3714, 2385, 1998), (-2790, 3930, 495)), 0, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0047 : BasePool := (.leaf ⟨((-4239, 2202,
    -810), (-1998, -2511, 3630), (1230, 3510, 3105)), 0, 4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0048 : BasePool := (.node gPool1p5_pool5Part0046
    gPool1p5_pool5Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0049 : BasePool := (.leaf ⟨((4335, -630,
    -2070), (-306, -4767, 810), (-2142, -594, -4305)), 0, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0050 : BasePool := (.leaf ⟨((-255, -810, 4770),
    (-2754, -3903, -810), (3978, -2754, -255)), 0, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0051 : BasePool := (.node gPool1p5_pool5Part0049
    gPool1p5_pool5Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0052 : BasePool := (.node gPool1p5_pool5Part0048
    gPool1p5_pool5Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0053 : BasePool := (.leaf ⟨((-945,
    1230, 4590), (630, 4671, -1122), (-4710, 378, -1071)), 0, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0054 : BasePool := (.leaf ⟨((4545, 690,
    -1530), (-1530, 3519, -2958), (690, 3258, 3519)), 0, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0055 : BasePool := (.node gPool1p5_pool5Part0053
    gPool1p5_pool5Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0056 : BasePool := (.leaf ⟨((-3105,
    -1530, -3390), (-3090, 3519, 1242), (2070, 2958, -3231)), 0, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0057 : BasePool := (.leaf ⟨((-945, 2466,
    4062), (-4710, 63, -1134), (-630, -4170, 2385)), 0, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0058 : BasePool := (.node gPool1p5_pool5Part0056
    gPool1p5_pool5Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0059 : BasePool := (.node gPool1p5_pool5Part0055
    gPool1p5_pool5Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0060 : BasePool := (.node gPool1p5_pool5Part0052
    gPool1p5_pool5Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0061 : BasePool := (.node gPool1p5_pool5Part0045
    gPool1p5_pool5Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0062 : BasePool := (.node gPool1p5_pool5Part0030
    gPool1p5_pool5Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0063 : BasePool := (.leaf ⟨((3105, -3258, 1794), (-1230,
    -3105, -3510), (3510, 1794, -2817)), 0, 6, 14,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0064 : BasePool := (.leaf ⟨((945, -3330, 3390), (1770,
    -2961,
    -3402), (4410, 1902, 639)), 0, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0065 : BasePool := (.node gPool1p5_pool5Part0063
    gPool1p5_pool5Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0066 : BasePool := (.leaf ⟨((-2011, -3748, -2320), (2980,
    -3035, 2320), (-3248, -464, 3565)), 1, 1, 8,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0067 : BasePool := (.leaf ⟨((3677, -2740, -1564), (2980,
    3805,
    340), (1036, -1220, 4573)), 1, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0068 : BasePool := (.node gPool1p5_pool5Part0066
    gPool1p5_pool5Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0069 : BasePool := (.node gPool1p5_pool5Part0065
    gPool1p5_pool5Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0070 : BasePool := (.leaf ⟨((4421, 200, -1972), (-872,
    4525,
    -1496), (1780, 1720, 4165)), 1, 2, 1,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0071 : BasePool := (.leaf ⟨((3805, 2620, -1460), (1516,
    355,
    4588), (2588, -4060, -541)), 1, 2, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0072 : BasePool := (.node gPool1p5_pool5Part0070
    gPool1p5_pool5Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0073 : BasePool := (.leaf ⟨((4685, -520, -1120), (-584,
    -4805,
    -212), (-1088, 340, -4709)), 1, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0074 : BasePool := (.leaf ⟨((-37, 3260, 3584), (4420,
    -1445,
    1360), (1984, 3280, -2963)), 1, 2, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0075 : BasePool := (.node gPool1p5_pool5Part0073
    gPool1p5_pool5Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0076 : BasePool := (.node gPool1p5_pool5Part0072
    gPool1p5_pool5Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0077 : BasePool := (.node gPool1p5_pool5Part0069
    gPool1p5_pool5Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0078 : BasePool := (.leaf ⟨((-389, -4100, -2552), (-3652,
    1925, -2536), (3160, 1720,
    -3245)), 1, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0079 : BasePool := (.leaf ⟨((2245, -3860, -1880), (-3628,
    -571, -3160), (2296, 2872,
    -3155)), 1, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0080 : BasePool := (.node gPool1p5_pool5Part0078
    gPool1p5_pool5Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0081 : BasePool := (.leaf ⟨((-1715, -2456, 3808), (680,
    -4165,
    -2380), (4480,
    -308, 1819)), 1, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0082 : BasePool := (.leaf ⟨((2405, 2420, 3440), (3700, 667,
    -3056), (-2000, 4144,
    -1517)), 1, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0083 : BasePool := (.node gPool1p5_pool5Part0081
    gPool1p5_pool5Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0084 : BasePool := (.node gPool1p5_pool5Part0080
    gPool1p5_pool5Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0085 : BasePool := (.leaf ⟨((3805, -2180, -2060), (1460,
    4253,
    -1804),
    (2620, 796, 3997)), 1, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0086 : BasePool := (.leaf ⟨((2629, 1972, 3560), (2420,
    -4165,
    520), (3272,
    1496, -3245)), 2, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0087 : BasePool := (.node gPool1p5_pool5Part0085
    gPool1p5_pool5Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0088 : BasePool := (.leaf ⟨((-763, -1384, -4580), (2984,
    -3763, 640), (-3740,
    -2720, 1445)), 2, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0089 : BasePool := (.leaf ⟨((-3995, -2636, 752), (2380,
    -3995,
    -1360), (1360, -752,
    4589)), 2, 5, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0090 : BasePool := (.node gPool1p5_pool5Part0088
    gPool1p5_pool5Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0091 : BasePool := (.node gPool1p5_pool5Part0087
    gPool1p5_pool5Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0092 : BasePool := (.node gPool1p5_pool5Part0084
    gPool1p5_pool5Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0093 : BasePool := (.node gPool1p5_pool5Part0077
    gPool1p5_pool5Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0094 : BasePool := (.leaf ⟨((-4315, 1916, -1088), (-2180,
    -3365, 2720), (320, 2912, 3859)), 2, 6, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0095 : BasePool := (.leaf ⟨((-4643, 476, 1300), (724,
    -3043,
    3700), (1180, 3740, 2845)), 3, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0096 : BasePool := (.node gPool1p5_pool5Part0094
    gPool1p5_pool5Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0097 : BasePool := (.leaf ⟨((-3355, 2560, -2380), (-3392,
    -3181, 1360), (-844, 2608, 3995)), 3, 1, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0098 : BasePool := (.leaf ⟨((4261, 548, -2240), (-1060,
    4645,
    -880), (2048, 1264, 4205)), 3, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0099 : BasePool := (.node gPool1p5_pool5Part0097
    gPool1p5_pool5Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0100 : BasePool := (.node gPool1p5_pool5Part0096
    gPool1p5_pool5Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0101 : BasePool := (.leaf ⟨((-2203, -2804, -3280),
    (-1804, -2747, 3560), (-3920, 2840, 205)), 3, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0102 : BasePool := (.leaf ⟨((1253, 2704, -3820), (4496,
    403, 1760), (1300, -4000, -2405)), 3, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0103 : BasePool := (.node gPool1p5_pool5Part0101
    gPool1p5_pool5Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0104 : BasePool := (.leaf ⟨((-221, -4828, 340), (340,
    -355, -4820), (4828, -196, 355)), 3, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0105 : BasePool := (.leaf ⟨((901, -4732, 520), (-4420,
    -635,
    1880), (-1768, -824, -4435)), 3, 1, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0106 : BasePool := (.node gPool1p5_pool5Part0104
    gPool1p5_pool5Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0107 : BasePool := (.node gPool1p5_pool5Part0103
    gPool1p5_pool5Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0108 : BasePool := (.node gPool1p5_pool5Part0100
    gPool1p5_pool5Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0109 : BasePool := (.leaf ⟨((955, 4520,
    -1460), (3176, -1715, -3232), (-3532, -320, -3301)), 3, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0110 : BasePool := (.leaf ⟨((-91, -1220,
    4688), (4412, 1915, 584), (-2000, 4280, 1075)), 3, 3, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0111 : BasePool := (.node gPool1p5_pool5Part0109
    gPool1p5_pool5Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0112 : BasePool := (.leaf ⟨((-1883, -1456,
    -4220), (4144, 1133, -2240), (1660, -4480, 805)), 3, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0113 : BasePool := (.leaf ⟨((2149, 3632, -2380),
    (3920, -2765, -680), (-1868, -1624, -4165)), 4, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0114 : BasePool := (.node gPool1p5_pool5Part0112
    gPool1p5_pool5Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0115 : BasePool := (.node gPool1p5_pool5Part0111
    gPool1p5_pool5Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0116 : BasePool := (.leaf ⟨((3293,
    -740, -3476), (1780, 4445, 740), (3076, -1780, 3293)), 4, 2, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0117 : BasePool := (.leaf ⟨((-4387, 1180,
    1684), (-1580, 605, -4540), (-1316, -4660, -163)), 4, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0118 : BasePool := (.node gPool1p5_pool5Part0116
    gPool1p5_pool5Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0119 : BasePool := (.leaf ⟨((187, 3020,
    -3784), (-2380, 3355, 2560), (4216, 1760, 1613)), 4, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0120 : BasePool := (.leaf ⟨((901, -520, -4732),
    (1768, -4435, 824), (-4420, -1880, -635)), 4, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0121 : BasePool := (.node gPool1p5_pool5Part0119
    gPool1p5_pool5Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0122 : BasePool := (.node gPool1p5_pool5Part0118
    gPool1p5_pool5Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0123 : BasePool := (.node gPool1p5_pool5Part0115
    gPool1p5_pool5Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0124 : BasePool := (.node gPool1p5_pool5Part0108
    gPool1p5_pool5Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0125 : BasePool := (.node gPool1p5_pool5Part0093
    gPool1p5_pool5Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0126 : BasePool := (.node gPool1p5_pool5Part0062
    gPool1p5_pool5Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0127 : BasePool := (.leaf ⟨((-3995, 752, 2636), (1360,
    4589,
    752), (-2380, 1360, -3995)), 4, 5, 17,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0128 : BasePool := (.leaf ⟨((285, 3420, -3420), (3420,
    -2565,
    -2280), (-3420, -2280, -2565)), 0, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0129 : BasePool := (.node gPool1p5_pool5Part0127
    gPool1p5_pool5Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0130 : BasePool := (.leaf ⟨((-2907, 0, -3876), (-1824,
    -4275,
    1368), (-3420, 2280, 2565)), 0, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0131 : BasePool := (.leaf ⟨((595, -4760, 680), (-680, 595,
    4760), (-4760, -680, -595)), 2, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0132 : BasePool := (.node gPool1p5_pool5Part0130
    gPool1p5_pool5Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0133 : BasePool := (.node gPool1p5_pool5Part0129
    gPool1p5_pool5Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0134 : BasePool := (.leaf ⟨((-3825, 1530, 2550), (306,
    4335,
    -2142), (-2958, -1530, -3519)), 0, 2, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0135 : BasePool := (.leaf ⟨((-1445, 3740, 2720), (-1564,
    -3077, 3400), (4352, 136, 2125)), 4, 1, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0136 : BasePool := (.node gPool1p5_pool5Part0134
    gPool1p5_pool5Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0137 : BasePool := (.leaf ⟨((-3825, -1530, -2550), (-2754,
    255, 3978), (-1122, 4590, -1071)), 0, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0138 : BasePool := (.leaf ⟨((2945, 3610, -1330), (1330,
    -2527,
    -3914), (-3610, 2014, -2527)), 3, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0139 : BasePool := (.node gPool1p5_pool5Part0137
    gPool1p5_pool5Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0140 : BasePool := (.node gPool1p5_pool5Part0136
    gPool1p5_pool5Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0141 : BasePool := (.node gPool1p5_pool5Part0133
    gPool1p5_pool5Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0142 : BasePool := (.leaf ⟨((-221, 1972, -4420), (4828,
    -221,
    -340), (-340, -4420, -1955)),
    2, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0143 : BasePool := (.leaf ⟨((-3743, -950, 2926), (-1330,
    4655,
    -190), (-2774, -950, -3857)), 1, 2,
    8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0144 : BasePool := (.node gPool1p5_pool5Part0142
    gPool1p5_pool5Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0145 : BasePool := (.leaf ⟨((-945, -3330, -3390), (3738,
    -2655, 1566), (-2934, -2310, 3087)), 0,
    3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0146 : BasePool := (.leaf ⟨((-1905, -4410, 630), (-3150,
    849,
    -3582), (3150, -1818, -3201)), 0, 6, 16,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0147 : BasePool := (.node gPool1p5_pool5Part0145
    gPool1p5_pool5Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0148 : BasePool := (.node gPool1p5_pool5Part0144
    gPool1p5_pool5Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0149 : BasePool := (.leaf ⟨((-1075, 4400, -1720), (4720,
    1075,
    -200), (200, -1720, -4525)),
    1, 0, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0150 : BasePool := (.leaf ⟨((-4525, 200, -1720), (-1720,
    -1075, 4400), (-200, 4720, 1075)), 1, 0,
    15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0151 : BasePool := (.node gPool1p5_pool5Part0149
    gPool1p5_pool5Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0152 : BasePool := (.leaf ⟨((-1565, -4580, 220), (-4420,
    1445,
    -1360), (1220, -640, -4645)), 1,
    0, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0153 : BasePool := (.leaf ⟨((-3685, 2720, -1580), (880,
    -1445,
    -4540), (-3020, -3740, 605)), 2, 0, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0154 : BasePool := (.node gPool1p5_pool5Part0152
    gPool1p5_pool5Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0155 : BasePool := (.node gPool1p5_pool5Part0151
    gPool1p5_pool5Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0156 : BasePool := (.node gPool1p5_pool5Part0148
    gPool1p5_pool5Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0157 : BasePool := (.node gPool1p5_pool5Part0141
    gPool1p5_pool5Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0158 : BasePool := (.leaf ⟨((1445, -3740, -2720), (-3260,
    -2845, 2180),
    (-3280, 1180, -3365)), 4, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0159 : BasePool := (.leaf ⟨((-1071, 2550, -3978), (3150,
    -2655, -2550),
    (-3522, -3150, -1071)), 0, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0160 : BasePool := (.node gPool1p5_pool5Part0158
    gPool1p5_pool5Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0161 : BasePool := (.leaf ⟨((-635, 4420, -1880), (4732,
    901,
    520),
    (824, -1768, -4435)), 1, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0162 : BasePool := (.leaf ⟨((2693, -3076, 2600), (-1724,
    -3707, -2600),
    (3640, 520, -3155)), 1, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0163 : BasePool := (.node gPool1p5_pool5Part0161
    gPool1p5_pool5Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0164 : BasePool := (.node gPool1p5_pool5Part0160
    gPool1p5_pool5Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0165 : BasePool := (.leaf ⟨((-2555, -3620, 1960), (484,
    -2555,
    -4088), (4088, -1960, 1709)), 1, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0166 : BasePool := (.leaf ⟨((-3451, 680, 3332), (2968,
    -1715,
    3424),
    (1660, 4480, 805)), 1, 2, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0167 : BasePool := (.node gPool1p5_pool5Part0165
    gPool1p5_pool5Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0168 : BasePool := (.leaf ⟨((-1115, -4580, 1120), (-4708,
    1019, -520),
    (256, -1208, -4685)), 1, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0169 : BasePool := (.leaf ⟨((-3931, 1808, 2180), (-880,
    2765,
    -3880), (-2692,
    -3544, -1915)), 1, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0170 : BasePool := (.node gPool1p5_pool5Part0168
    gPool1p5_pool5Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0171 : BasePool := (.node gPool1p5_pool5Part0167
    gPool1p5_pool5Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0172 : BasePool := (.node gPool1p5_pool5Part0164
    gPool1p5_pool5Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0173 : BasePool := (.leaf ⟨((-4091, 200, -2588), (-2488,
    1075, 4016), (740, 4720, -805)), 3, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0174 : BasePool := (.leaf ⟨((-2945, -2090, -3230), (3610,
    -95,
    -3230), (1330, -4370, 1615)), 1, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0175 : BasePool := (.node gPool1p5_pool5Part0173
    gPool1p5_pool5Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0176 : BasePool := (.leaf ⟨((3519, 2142, 2550), (-1530,
    4335,
    -1530), (-2958, 306, 3825)), 0, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0177 : BasePool := (.leaf ⟨((285, -3420, -3420), (4788,
    -285,
    684),
    (-684, -3420, 3363)), 0, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0178 : BasePool := (.node gPool1p5_pool5Part0176
    gPool1p5_pool5Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0179 : BasePool := (.node gPool1p5_pool5Part0175
    gPool1p5_pool5Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0180 : BasePool := (.leaf ⟨((-3553, -3230, -646), (646,
    -1615,
    4522), (-3230, 3230, 1615)), 3, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0181 : BasePool := (.leaf ⟨((-2415, 2970, 2970), (-2970,
    1215,
    -3630),
    (-2970, -3630, 1215)), 0, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0182 : BasePool := (.node gPool1p5_pool5Part0180
    gPool1p5_pool5Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0183 : BasePool := (.leaf ⟨((-95, 3610, -3230), (4750, 703,
    646),
    (950, -3154, -3553)), 1, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0184 : BasePool := (.leaf ⟨((817, -4750, -494), (2090, -95,
    4370), (-4294,
    -950, 2033)), 3, 2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0185 : BasePool := (.node gPool1p5_pool5Part0183
    gPool1p5_pool5Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0186 : BasePool := (.node gPool1p5_pool5Part0182
    gPool1p5_pool5Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0187 : BasePool := (.node gPool1p5_pool5Part0179
    gPool1p5_pool5Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0188 : BasePool := (.node gPool1p5_pool5Part0172
    gPool1p5_pool5Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0189 : BasePool := (.node gPool1p5_pool5Part0157
    gPool1p5_pool5Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0190 : BasePool := (.leaf ⟨((-2175, -4050,
    1530), (3150, -2655, -2550), (2970, -150, 3825)), 0, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0191 : BasePool := (.leaf ⟨((-2145, -990, -4230),
    (3330, 2655, -2310), (2790, -3930, -495)), 0, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0192 : BasePool := (.node gPool1p5_pool5Part0190
    gPool1p5_pool5Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0193 : BasePool := (.leaf ⟨((-1955, -3740,
    2380), (-3740, -5, -3080), (2380, -3080, -2885)), 1, 0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0194 : BasePool := (.leaf ⟨((-3105, -2418,
    -2826), (2070, 1935, -3930), (3090, -3726, -207)), 0, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0195 : BasePool := (.node gPool1p5_pool5Part0193
    gPool1p5_pool5Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0196 : BasePool := (.node gPool1p5_pool5Part0192
    gPool1p5_pool5Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0197 : BasePool := (.leaf ⟨((95,
    -950, -4750), (950, -4655, 950), (-4750, -950, 95)), 3, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0198 : BasePool := (.leaf ⟨((255, -3978,
    -2754), (4590, 1071, -1122), (1530, -2550, 3825)), 0, 5, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0199 : BasePool := (.node gPool1p5_pool5Part0197
    gPool1p5_pool5Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0200 : BasePool := (.leaf ⟨((3375,
    -3150, -1470), (3150, 1905, 3150), (-1470, -3150, 3375)), 0, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0201 : BasePool := (.leaf ⟨((1729, 4522,
    190), (-4370, 1615, 1330), (1178, -646, 4655)), 1, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0202 : BasePool := (.node gPool1p5_pool5Part0200
    gPool1p5_pool5Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0203 : BasePool := (.node gPool1p5_pool5Part0199
    gPool1p5_pool5Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0204 : BasePool := (.node gPool1p5_pool5Part0196
    gPool1p5_pool5Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0205 : BasePool := (.leaf ⟨((2831, 3230, 2242), (-1558,
    -1615,
    4294), (3610, -3230, 95)), 2, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0206 : BasePool := (.leaf ⟨((1955,
    1564, 4148), (340, -4573, 1564), (4420, -340, -1955)), 3, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0207 : BasePool := (.node gPool1p5_pool5Part0205
    gPool1p5_pool5Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0208 : BasePool := (.leaf ⟨((-1935,
    -4014, 1902), (4170, -927, 2286), (-1530, 2550, 3825)), 0, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0209 : BasePool := (.leaf ⟨((-495, 1578,
    -4554), (4770, -495, -690), (-690, -4554, -1503)), 0, 6, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0210 : BasePool := (.node gPool1p5_pool5Part0208
    gPool1p5_pool5Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0211 : BasePool := (.node gPool1p5_pool5Part0207
    gPool1p5_pool5Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0212 : BasePool := (.leaf ⟨((1445, 3260, -3280), (68,
    -3451,
    -3400), (-4624, 968, -1075)), 1, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0213 : BasePool := (.leaf ⟨((581,
    140, 4808), (692, -4795, 56), (4760, 680, -595)), 1, 2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0214 : BasePool := (.node gPool1p5_pool5Part0212
    gPool1p5_pool5Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0215 : BasePool := (.leaf ⟨((3035, 3728,
    -604), (-2320, 1229, -4072), (-2980, 2840, 2555)), 1, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0216 : BasePool := (.leaf ⟨((2779, -1328, 3740),
    (2000, -3475, -2720), (3428, 3104, -1445)), 2, 1, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0217 : BasePool := (.node gPool1p5_pool5Part0215
    gPool1p5_pool5Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0218 : BasePool := (.node gPool1p5_pool5Part0214
    gPool1p5_pool5Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0219 : BasePool := (.node gPool1p5_pool5Part0211
    gPool1p5_pool5Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0220 : BasePool := (.node gPool1p5_pool5Part0204
    gPool1p5_pool5Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0221 : BasePool := (.leaf ⟨((-805, 4480, -1660), (2240,
    -1133,
    -4144), (-4220, -1456, -1883)), 3, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0222 : BasePool := (.leaf ⟨((-2945, 2090, 3230), (-3610,
    -95,
    -3230), (-1330, -4370, 1615)), 4, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0223 : BasePool := (.node gPool1p5_pool5Part0221
    gPool1p5_pool5Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0224 : BasePool := (.leaf ⟨((-3363, -684, -3420), (-3420,
    -285, 3420), (-684, 4788, -285)), 0, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0225 : BasePool := (.leaf ⟨((-1445, -1360, 4420), (-4624,
    493,
    -1360), (-68, -4624, -1445)), 3, 1, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0226 : BasePool := (.node gPool1p5_pool5Part0224
    gPool1p5_pool5Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0227 : BasePool := (.node gPool1p5_pool5Part0223
    gPool1p5_pool5Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0228 : BasePool := (.leaf ⟨((-3201, -630, 3582), (-3150,
    -1905, -3150), (1818, -4410, 849)), 0, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0229 : BasePool := (.leaf ⟨((2405, -3980, 1360), (620,
    1885,
    4420), (-4160, -2020, 1445)), 4, 0, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0230 : BasePool := (.node gPool1p5_pool5Part0228
    gPool1p5_pool5Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0231 : BasePool := (.leaf ⟨((-495, -1578, 4554), (-4770,
    -495,
    -690), (690, -4554, -1503)), 0, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0232 : BasePool := (.leaf ⟨((255, -3978, 2754), (3330,
    2145,
    2790), (-3510, 1746, 2847)), 0, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0233 : BasePool := (.node gPool1p5_pool5Part0231
    gPool1p5_pool5Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0234 : BasePool := (.node gPool1p5_pool5Part0230
    gPool1p5_pool5Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0235 : BasePool := (.node gPool1p5_pool5Part0227
    gPool1p5_pool5Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0236 : BasePool := (.leaf ⟨((-595, -1400, 4600), (680,
    -4613,
    -1316), (4760, 484, 763)), 4, 6, 18,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0237 : BasePool := (.leaf ⟨((-255, 1530, 4590), (1530,
    -4335,
    1530), (4590, 1530, -255)), 0, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0238 : BasePool := (.node gPool1p5_pool5Part0236
    gPool1p5_pool5Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0239 : BasePool := (.leaf ⟨((-2175, 3150, -2970), (4050,
    2655,
    -150), (1530, -2550, -3825)), 0, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0240 : BasePool := (.leaf ⟨((-1615, 3230, 3230), (3686,
    2945,
    -1102), (-2698, 2090, -3439)), 1, 2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0241 : BasePool := (.node gPool1p5_pool5Part0239
    gPool1p5_pool5Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0242 : BasePool := (.node gPool1p5_pool5Part0238
    gPool1p5_pool5Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0243 : BasePool := (.leaf ⟨((805, -4480, 1660), (4720, 485,
    -980), (740, 1780, 4445)), 3, 0, 16,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0244 : BasePool := (.leaf ⟨((-1445, -3740, 2720), (1564,
    -3077, -3400), (4352, -136, 2125)), 2, 4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0245 : BasePool := (.node gPool1p5_pool5Part0243
    gPool1p5_pool5Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0246 : BasePool := (.leaf ⟨((-1885, -4420, -620), (-2020,
    1445, -4160), (3980, -1360, -2405)), 2, 0, 2,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0247 : BasePool := (.leaf ⟨((2145, 990, 4230), (234, -4737,
    990), (4338, -234, -2145)), 0, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0248 : BasePool := (.node gPool1p5_pool5Part0246
    gPool1p5_pool5Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0249 : BasePool := (.node gPool1p5_pool5Part0245
    gPool1p5_pool5Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0250 : BasePool := (.node gPool1p5_pool5Part0242
    gPool1p5_pool5Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0251 : BasePool := (.node gPool1p5_pool5Part0235
    gPool1p5_pool5Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0252 : BasePool := (.node gPool1p5_pool5Part0220
    gPool1p5_pool5Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0253 : BasePool := (.node gPool1p5_pool5Part0189
    gPool1p5_pool5Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0254 : BasePool := (.node gPool1p5_pool5Part0126
    gPool1p5_pool5Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0255 : BasePool := (.leaf ⟨((955, -4280, -2060), (4520,
    173,
    1736), (-1460, -2264, 4027)), 1, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0256 : BasePool := (.leaf ⟨((95, -2090, 4370), (3610, 2945,
    1330),
    (-3230, 3230, 1615)), 3, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0257 : BasePool := (.node gPool1p5_pool5Part0255
    gPool1p5_pool5Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0258 : BasePool := (.leaf ⟨((-285, 684, -4788), (3420,
    -3363,
    -684),
    (-3420, -3420, -285)), 0, 5, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0259 : BasePool := (.leaf ⟨((-95, -2090, -4370), (4750,
    817,
    -494), (950,
    -4294, 2033)), 1, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0260 : BasePool := (.node gPool1p5_pool5Part0258
    gPool1p5_pool5Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0261 : BasePool := (.node gPool1p5_pool5Part0257
    gPool1p5_pool5Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0262 : BasePool := (.leaf ⟨((3553, 2546, -2090), (-646,
    3553,
    3230),
    (3230, -2090, 2945)), 3, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0263 : BasePool := (.leaf ⟨((-95, 3230, 3610), (-950,
    -3553,
    3154), (4750,
    -646, 703)), 3, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0264 : BasePool := (.node gPool1p5_pool5Part0262
    gPool1p5_pool5Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0265 : BasePool := (.leaf ⟨((4465, 1330, -1330), (1862,
    -2641,
    3610), (266,
    -3838, -2945)), 2, 4, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0266 : BasePool := (.leaf ⟨((-945, -3390, 3330), (-1230,
    -3105, -3510), (4590,
    -1530, -255)), 0, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0267 : BasePool := (.node gPool1p5_pool5Part0265
    gPool1p5_pool5Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0268 : BasePool := (.node gPool1p5_pool5Part0264
    gPool1p5_pool5Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0269 : BasePool := (.node gPool1p5_pool5Part0261
    gPool1p5_pool5Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0270 : BasePool := (.leaf ⟨((-1955, 2924, 3332), (3740,
    3043, -476), (-2380, 2380, -3485)), 4, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0271 : BasePool := (.leaf ⟨((3155, 1400, -3400), (-3400,
    -595,
    -3400), (-1400, 4600, 595)), 1, 0, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0272 : BasePool := (.node gPool1p5_pool5Part0270
    gPool1p5_pool5Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0273 : BasePool := (.leaf ⟨((4765, -620, -620), (-620,
    -4805,
    40), (-620, 40, -4805)), 1, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0274 : BasePool := (.leaf ⟨((845, 1640, 4480), (-4760, 595,
    680), (-320,
    -4520, 1715)), 2, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0275 : BasePool := (.node gPool1p5_pool5Part0273
    gPool1p5_pool5Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0276 : BasePool := (.node gPool1p5_pool5Part0272
    gPool1p5_pool5Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0277 : BasePool := (.leaf ⟨((-1615, -1330, 4370), (4522,
    -1121,
    1330), (646, 4522, 1615)), 1, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0278 : BasePool := (.leaf ⟨((1955, 3740, -2380), (-2924,
    3043,
    2380),
    (3332, 476, 3485)), 1, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0279 : BasePool := (.node gPool1p5_pool5Part0277
    gPool1p5_pool5Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0280 : BasePool := (.leaf ⟨((4475, -1720, -700), (1400,
    1925,
    4220),
    (-1220, -4100, 2275)), 1, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0281 : BasePool := (.leaf ⟨((-2405, -3700, 2000), (-1300,
    2845, 3700),
    (-4000, 1300, -2405)), 4, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0282 : BasePool := (.node gPool1p5_pool5Part0280
    gPool1p5_pool5Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0283 : BasePool := (.node gPool1p5_pool5Part0279
    gPool1p5_pool5Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0284 : BasePool := (.node gPool1p5_pool5Part0276
    gPool1p5_pool5Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0285 : BasePool := (.node gPool1p5_pool5Part0269
    gPool1p5_pool5Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0286 : BasePool := (.leaf ⟨((-2511, 3510,
    2202), (3630, 3105, -810), (-1998, 1230, -4239)), 0, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0287 : BasePool := (.leaf ⟨((187, 884, -4760),
    (-2380, 4165, 680), (4216, 2312, 595)), 3, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0288 : BasePool := (.node gPool1p5_pool5Part0286
    gPool1p5_pool5Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0289 : BasePool := (.leaf ⟨((-355, -1540, -4580),
    (4060, 2395, -1120), (2620, -3920, 1115)), 2, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0290 : BasePool := (.leaf ⟨((-879, -3510, -3222), (4590,
    255, -1530), (1278, -3330, 3279)), 0, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0291 : BasePool := (.node gPool1p5_pool5Part0289
    gPool1p5_pool5Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0292 : BasePool := (.node gPool1p5_pool5Part0288
    gPool1p5_pool5Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0293 : BasePool := (.leaf ⟨((609, 1170, 4662),
    (2070, -4305, 810), (4338, 1890, -1041)), 0, 2, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0294 : BasePool := (.leaf ⟨((-2175, 3150, 2970), (3654,
    -447, 3150), (2322, 3654, -2175)), 0, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0295 : BasePool := (.node gPool1p5_pool5Part0293
    gPool1p5_pool5Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0296 : BasePool := (.leaf ⟨((1215, 3630, -2970), (-4554,
    1647, 150), (1122, 2754, 3825)), 0, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0297 : BasePool := (.leaf ⟨((-485, -3980, 2720), (-4820,
    355,
    -340), (80, -2740, -3995)), 2, 0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0298 : BasePool := (.node gPool1p5_pool5Part0296
    gPool1p5_pool5Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0299 : BasePool := (.node gPool1p5_pool5Part0295
    gPool1p5_pool5Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0300 : BasePool := (.node gPool1p5_pool5Part0292
    gPool1p5_pool5Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0301 : BasePool := (.leaf ⟨((355, -3980, -2740),
    (-4820, -485, 80), (-340, 2720, -3995)), 2, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0302 : BasePool := (.leaf ⟨((3969, -2658, -810), (-2358,
    -3969, 1470), (-1470, -810, -4545)), 0, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0303 : BasePool := (.node gPool1p5_pool5Part0301
    gPool1p5_pool5Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0304 : BasePool := (.leaf ⟨((-4113, 2466, -690), (2550,
    3825, -1530), (-234, -1662, -4545)), 0, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0305 : BasePool := (.leaf ⟨((1071, -1122, 4590), (-378,
    4671,
    1230), (-4710, -630, 945)), 0, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0306 : BasePool := (.node gPool1p5_pool5Part0304
    gPool1p5_pool5Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0307 : BasePool := (.node gPool1p5_pool5Part0303
    gPool1p5_pool5Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0308 : BasePool := (.leaf ⟨((2961, 1770, -3402),
    (3330, 945, 3390), (1902, -4410, -639)), 0, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0309 : BasePool := (.leaf ⟨((-2097, -990, 4254), (3846,
    -2655, 1278), (2070, 3930, 1935)), 0, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0310 : BasePool := (.node gPool1p5_pool5Part0308
    gPool1p5_pool5Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0311 : BasePool := (.leaf ⟨((1041, -1890, 4338), (810,
    -4305, -2070), (4662, 1170, -609)), 0, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0312 : BasePool := (.leaf ⟨((-639, 3390, -3402), (4410,
    -945,
    -1770), (-1902, -3330, -2961)), 0, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0313 : BasePool := (.node gPool1p5_pool5Part0311
    gPool1p5_pool5Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0314 : BasePool := (.node gPool1p5_pool5Part0310
    gPool1p5_pool5Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0315 : BasePool := (.node gPool1p5_pool5Part0307
    gPool1p5_pool5Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0316 : BasePool := (.node gPool1p5_pool5Part0300
    gPool1p5_pool5Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0317 : BasePool := (.node gPool1p5_pool5Part0285
    gPool1p5_pool5Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0318 : BasePool := (.leaf ⟨((-3087, -3390, -1566), (2934,
    -945, -3738), (2310, -3330, 2655)), 0, 2, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0319 : BasePool := (.leaf ⟨((-1503, -690, -4554), (4554,
    495,
    -1578), (690, -4770, 495)), 0, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0320 : BasePool := (.node gPool1p5_pool5Part0318
    gPool1p5_pool5Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0321 : BasePool := (.leaf ⟨((2817, 3510, 1794), (-1794,
    3105,
    -3258), (-3510, 1230, 3105)), 0, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0322 : BasePool := (.leaf ⟨((81,
    4842, -150), (2658, 81, 4050), (4050, -150, -2655)), 0, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0323 : BasePool := (.node gPool1p5_pool5Part0321
    gPool1p5_pool5Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0324 : BasePool := (.node gPool1p5_pool5Part0320
    gPool1p5_pool5Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0325 : BasePool := (.leaf ⟨((2655, -4050, 150), (-150, 81,
    4842), (-4050, -2658, -81)), 0, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0326 : BasePool := (.leaf ⟨((-1935,
    2418, 3726), (-2070, 3105, -3090), (-3930, -2826, -207)), 0, 6, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0327 : BasePool := (.node gPool1p5_pool5Part0325
    gPool1p5_pool5Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0328 : BasePool := (.leaf ⟨((3355, -620, -3440), (-3220,
    1307,
    -3376), (1360, 4624, 493)), 1, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0329 : BasePool := (.leaf ⟨((731,
    -2992, -3740), (880, -3635, 3080), (-4708, -1144, -5)), 2, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0330 : BasePool := (.node gPool1p5_pool5Part0328
    gPool1p5_pool5Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0331 : BasePool := (.node gPool1p5_pool5Part0327
    gPool1p5_pool5Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0332 : BasePool := (.node gPool1p5_pool5Part0324
    gPool1p5_pool5Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0333 : BasePool := (.leaf ⟨((4037, -2284, -1400), (2516,
    2363,
    3400), (-920, -3560, 3155)), 2, 1, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0334 : BasePool := (.leaf ⟨((-4435, -1720, -920), (1816,
    -4475, -388), (-712, -700, 4741)), 2, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0335 : BasePool := (.node gPool1p5_pool5Part0333
    gPool1p5_pool5Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0336 : BasePool := (.leaf ⟨((-485, -1780, 4480), (4364,
    -2075,
    -352), (2048, 4000, 1811)), 3, 3, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0337 : BasePool := (.leaf ⟨((-3635, -2992, 1144), (880,
    731,
    4708), (-3080, 3740, -5)), 3, 5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0338 : BasePool := (.node gPool1p5_pool5Part0336
    gPool1p5_pool5Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0339 : BasePool := (.node gPool1p5_pool5Part0335
    gPool1p5_pool5Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0340 : BasePool := (.leaf ⟨((-3155, 3656, -392), (920,
    1285,
    4580), (3560, 2908, -1531)), 3, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0341 : BasePool := (.leaf ⟨((-205, 3280, 3560), (3920,
    2203,
    -1804), (-2840, 2804, -2747)), 3, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0342 : BasePool := (.node gPool1p5_pool5Part0340
    gPool1p5_pool5Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0343 : BasePool := (.leaf ⟨((101, -4832, 340), (-4000,
    -275,
    -2720), (2732, -224, -3995)), 4, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0344 : BasePool := (.leaf ⟨((-2725, -2300, 3280), (-3332,
    -901, -3400), (2224, -4168, -1075)), 4, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0345 : BasePool := (.node gPool1p5_pool5Part0343
    gPool1p5_pool5Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0346 : BasePool := (.node gPool1p5_pool5Part0342
    gPool1p5_pool5Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0347 : BasePool := (.node gPool1p5_pool5Part0339
    gPool1p5_pool5Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0348 : BasePool := (.node gPool1p5_pool5Part0332
    gPool1p5_pool5Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0349 : BasePool := (.leaf ⟨((-3259, -2840, 2188), (-2312,
    -595, -4216), (2740, -3880,
    -955)), 4, 2, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0350 : BasePool := (.leaf ⟨((2363, 3400, -2516), (-3560,
    3155,
    920), (2284, 1400, 4037)),
    4, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0351 : BasePool := (.node gPool1p5_pool5Part0349
    gPool1p5_pool5Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0352 : BasePool := (.leaf ⟨((-3749, 2300, -2032), (3068,
    2725,
    -2576), (-80, -3280,
    -3565)), 4, 2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0353 : BasePool := (.leaf ⟨((3355, 620, 3440), (404, -4805,
    472), (3472, -40, -3379)), 4,
    2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0354 : BasePool := (.node gPool1p5_pool5Part0352
    gPool1p5_pool5Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0355 : BasePool := (.node gPool1p5_pool5Part0351
    gPool1p5_pool5Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0356 : BasePool := (.leaf ⟨((2077, 4364, -340), (-1636,
    1123,
    4420), (4060, -1780,
    1955)), 4, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0357 : BasePool := (.leaf ⟨((-541, 4588, -1460), (4060,
    -355,
    -2620), (-2588, -1516,
    -3805)), 4, 4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0358 : BasePool := (.node gPool1p5_pool5Part0356
    gPool1p5_pool5Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0359 : BasePool := (.leaf ⟨((4379, -1472, -1460), (-640,
    -4205, 2320), (-1972,
    -1904, -3995)), 4, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0360 : BasePool := (.leaf ⟨((2275, -3436, -2548), (-4220,
    -2275, -700), (-700,
    2548, -4061)), 4, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0361 : BasePool := (.node gPool1p5_pool5Part0359
    gPool1p5_pool5Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0362 : BasePool := (.node gPool1p5_pool5Part0358
    gPool1p5_pool5Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0363 : BasePool := (.node gPool1p5_pool5Part0355
    gPool1p5_pool5Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0364 : BasePool := (.leaf ⟨((-3565, -3248, -464), (2320,
    -2011, -3748), (2320, -2980, 3035)), 4, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0365 : BasePool := (.leaf ⟨((4645, -1360, -220), (-1360,
    -4403, -1496), (220, 1496, -4603)), 4, 6, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0366 : BasePool := (.node gPool1p5_pool5Part0364
    gPool1p5_pool5Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0367 : BasePool := (.leaf ⟨((205, 80, -4840), (880,
    4763, 116), (4760, -884, 187)), 4, 6, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0368 : BasePool := (.leaf ⟨((595, 680, 4760), (4600, -1477,
    -364),
    (1400, 4564, -827)), 4, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0369 : BasePool := (.node gPool1p5_pool5Part0367
    gPool1p5_pool5Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0370 : BasePool := (.node gPool1p5_pool5Part0366
    gPool1p5_pool5Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0371 : BasePool := (.leaf ⟨((-1615, 3230, -3230), (3230,
    -1615, -3230), (-3230, -3230, -1615)), 2, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0372 : BasePool := (.leaf ⟨((1615, 3230, -3230), (646,
    -3553,
    -3230), (-4522, 646, -1615)), 3, 4, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0373 : BasePool := (.node gPool1p5_pool5Part0371
    gPool1p5_pool5Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0374 : BasePool := (.leaf ⟨((285, -3420, 3420), (-684,
    3363,
    3420), (-4788, -684, -285)), 0, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0375 : BasePool := (.leaf ⟨((-2385, 630, 4170), (1530,
    -4335,
    1530),
    (3930, 2070, 1935)), 0, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0376 : BasePool := (.node gPool1p5_pool5Part0374
    gPool1p5_pool5Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0377 : BasePool := (.node gPool1p5_pool5Part0373
    gPool1p5_pool5Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0378 : BasePool := (.node gPool1p5_pool5Part0370
    gPool1p5_pool5Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0379 : BasePool := (.node gPool1p5_pool5Part0363
    gPool1p5_pool5Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0380 : BasePool := (.node gPool1p5_pool5Part0348
    gPool1p5_pool5Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0381 : BasePool := (.node gPool1p5_pool5Part0317
    gPool1p5_pool5Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0382 : BasePool := (.leaf ⟨((495, 4230, -2310), (-2790,
    2145,
    3330), (3930, 990, 2655)), 0, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0383 : BasePool := (.leaf ⟨((-2385,
    -630, 4170), (-1530, -4335, -1530), (3930, -2070, 1935)), 0, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0384 : BasePool := (.node gPool1p5_pool5Part0382
    gPool1p5_pool5Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0385 : BasePool := (.leaf ⟨((2655, -990, -3930), (-3330,
    2145,
    -2790), (2310, 4230, 495)), 0, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0386 : BasePool := (.leaf ⟨((-901, 3332, -3400), (-68,
    3451,
    3400), (4760, 680, -595)), 1, 1, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0387 : BasePool := (.node gPool1p5_pool5Part0385
    gPool1p5_pool5Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0388 : BasePool := (.node gPool1p5_pool5Part0384
    gPool1p5_pool5Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0389 : BasePool := (.leaf ⟨((1955, -1564, 4148), (-340,
    -4573,
    -1564), (4420, 340, -1955)), 1, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0390 : BasePool := (.leaf ⟨((595, -2312, 4216), (680,
    -4165,
    -2380), (4760, 884, -187)), 1, 6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0391 : BasePool := (.node gPool1p5_pool5Part0389
    gPool1p5_pool5Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0392 : BasePool := (.leaf ⟨((-1715, -4480, 680), (-320,
    845,
    4760), (-4520, 1640, -595)), 4, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0393 : BasePool := (.leaf ⟨((-205,
    -3560, 3280), (4840, -205, 80), (80, 3280, 3565)), 4, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0394 : BasePool := (.node gPool1p5_pool5Part0392
    gPool1p5_pool5Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0395 : BasePool := (.node gPool1p5_pool5Part0391
    gPool1p5_pool5Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0396 : BasePool := (.node gPool1p5_pool5Part0388
    gPool1p5_pool5Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0397 : BasePool := (.leaf ⟨((2467, 4156, 340), (-1844, 733,
    4420), (3740, -2380, 1955)), 1, 1, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0398 : BasePool := (.leaf ⟨((2245, -1960, -3820), (-872,
    -4429, 1760), (-4204, -128, -2405)), 4, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0399 : BasePool := (.node gPool1p5_pool5Part0397
    gPool1p5_pool5Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0400 : BasePool := (.leaf ⟨((1615, 3230, 3230), (-1330,
    -2945,
    3610), (4370, -2090, -95)), 4, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0401 : BasePool := (.leaf ⟨((2907, 3420, -1824), (-3876,
    2565,
    -1368), (0, 2280, 4275)), 0, 2, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0402 : BasePool := (.node gPool1p5_pool5Part0400
    gPool1p5_pool5Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0403 : BasePool := (.node gPool1p5_pool5Part0399
    gPool1p5_pool5Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0404 : BasePool := (.leaf ⟨((285, -3420, 3420), (4788,
    -285,
    -684), (684, 3420, 3363)), 0, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0405 : BasePool := (.leaf ⟨((2945, 1330, 3610), (266, 4465,
    -1862), (-3838, 1330, 2641)), 4, 2, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0406 : BasePool := (.node gPool1p5_pool5Part0404
    gPool1p5_pool5Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0407 : BasePool := (.leaf ⟨((1955, -2924, 3332), (-3740,
    -3043, -476), (2380, -2380, -3485)), 3, 6, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0408 : BasePool := (.leaf ⟨((-95, -3230, 3610), (-4370,
    1615,
    1330), (-2090, -3230, -2945)), 1, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0409 : BasePool := (.node gPool1p5_pool5Part0407
    gPool1p5_pool5Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0410 : BasePool := (.node gPool1p5_pool5Part0406
    gPool1p5_pool5Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0411 : BasePool := (.node gPool1p5_pool5Part0403
    gPool1p5_pool5Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0412 : BasePool := (.node gPool1p5_pool5Part0396
    gPool1p5_pool5Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0413 : BasePool := (.leaf ⟨((95, -4750, 950), (2090, -817,
    -4294), (4370, 494, 2033)), 1, 6,
    11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0414 : BasePool := (.leaf ⟨((2145, -3330, -2790), (3978,
    255,
    2754), (-1746, -3510, 2847)), 0, 2, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0415 : BasePool := (.node gPool1p5_pool5Part0413
    gPool1p5_pool5Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0416 : BasePool := (.leaf ⟨((-157, -2180, -4324), (3700,
    -2845, 1300), (-3124, -3260, 1757)), 3, 3,
    11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0417 : BasePool := (.leaf ⟨((-805, 1360, 4580), (-4720,
    493,
    -976), (-740, -4624, 1243)), 3, 5, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0418 : BasePool := (.node gPool1p5_pool5Part0416
    gPool1p5_pool5Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0419 : BasePool := (.node gPool1p5_pool5Part0415
    gPool1p5_pool5Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0420 : BasePool := (.leaf ⟨((2405, 4000, -1300), (-1760,
    -403,
    -4496), (-3820, 2704, 1253)), 3, 6,
    16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0421 : BasePool := (.leaf ⟨((205, 2840, 3920), (2152, 3461,
    -2620), (-4336, 1852, -1115)), 4, 1, 11,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0422 : BasePool := (.node gPool1p5_pool5Part0420
    gPool1p5_pool5Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0423 : BasePool := (.leaf ⟨((3475, 32, -3376), (800, 4699,
    868), (3280, -1180, 3365)), 4, 6, 15,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0424 : BasePool := (.leaf ⟨((3105, 810, 3630), (-2070,
    4305,
    810), (-3090, -2070, 3105)), 0, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0425 : BasePool := (.node gPool1p5_pool5Part0423
    gPool1p5_pool5Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0426 : BasePool := (.node gPool1p5_pool5Part0422
    gPool1p5_pool5Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0427 : BasePool := (.node gPool1p5_pool5Part0419
    gPool1p5_pool5Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0428 : BasePool := (.leaf ⟨((805, -1660, -4480), (740,
    -4445,
    1780), (-4720, -980, -485)),
    4, 0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0429 : BasePool := (.leaf ⟨((2565, 3876, 1368), (-3420,
    2907,
    -1824), (-2280, 0, 4275)), 0, 5, 2,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0430 : BasePool := (.node gPool1p5_pool5Part0428
    gPool1p5_pool5Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0431 : BasePool := (.leaf ⟨((1445, -68, 4624), (-4420,
    -1445,
    1360), (1360, -4624, -493)), 4, 6, 0,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0432 : BasePool := (.leaf ⟨((-1615, 2698, 3686), (-3230,
    -3439, 1102), (3230, -2090, 2945)), 3, 6, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0433 : BasePool := (.node gPool1p5_pool5Part0431
    gPool1p5_pool5Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0434 : BasePool := (.node gPool1p5_pool5Part0430
    gPool1p5_pool5Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0435 : BasePool := (.leaf ⟨((-2725, 3280, 2300), (4000,
    2075,
    1780), (220, 2900, -3875)), 3, 0, 16,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0436 : BasePool := (.leaf ⟨((927, -2970, 3714), (-4686,
    -1215,
    198), (810, -3630, -3105)), 0, 3, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0437 : BasePool := (.node gPool1p5_pool5Part0435
    gPool1p5_pool5Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0438 : BasePool := (.leaf ⟨((-495, 4770, -690), (3930, 801,
    2718), (2790, -282, -3951)), 0, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0439 : BasePool := (.leaf ⟨((-495, 3930, -2790), (4770,
    801,
    282), (690, -2718, -3951)), 0, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0440 : BasePool := (.node gPool1p5_pool5Part0438
    gPool1p5_pool5Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0441 : BasePool := (.node gPool1p5_pool5Part0437
    gPool1p5_pool5Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0442 : BasePool := (.node gPool1p5_pool5Part0434
    gPool1p5_pool5Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0443 : BasePool := (.node gPool1p5_pool5Part0427
    gPool1p5_pool5Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0444 : BasePool := (.node gPool1p5_pool5Part0412
    gPool1p5_pool5Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0445 : BasePool := (.leaf ⟨((-255, 2214, -4302), (4590,
    1473,
    486), (1530,
    -4050, -2175)), 0, 6, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0446 : BasePool := (.leaf ⟨((605, -1852, 4436), (-1460,
    4189,
    1948), (-4580, -1580,
    -35)), 1, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0447 : BasePool := (.node gPool1p5_pool5Part0445
    gPool1p5_pool5Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0448 : BasePool := (.leaf ⟨((-4795, 56, 692), (680, -595,
    4760), (140, 4808, 581)),
    1, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0449 : BasePool := (.leaf ⟨((-187, -884, -4760), (2380,
    -4165,
    680), (-4216, -2312, 595)), 4, 4, 0,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0450 : BasePool := (.node gPool1p5_pool5Part0448
    gPool1p5_pool5Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0451 : BasePool := (.node gPool1p5_pool5Part0447
    gPool1p5_pool5Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0452 : BasePool := (.leaf ⟨((-255, -4770, 810), (-1530,
    849,
    4518), (-4590, -18, -1551)), 0,
    6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0453 : BasePool := (.leaf ⟨((-1615, 3230, 3230), (3230,
    -1615,
    3230), (3230, 3230, -1615)), 1, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0454 : BasePool := (.node gPool1p5_pool5Part0452
    gPool1p5_pool5Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0455 : BasePool := (.leaf ⟨((4655, -190, 1330), (-190,
    4655,
    1330), (-1330, -1330, 4465)), 2, 0, 11,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0456 : BasePool := (.leaf ⟨((-4573, 340, -1564), (1564,
    1955,
    -4148), (340, -4420, -1955)), 3, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0457 : BasePool := (.node gPool1p5_pool5Part0455
    gPool1p5_pool5Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0458 : BasePool := (.node gPool1p5_pool5Part0454
    gPool1p5_pool5Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0459 : BasePool := (.node gPool1p5_pool5Part0451
    gPool1p5_pool5Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0460 : BasePool := (.leaf ⟨((-1615, -3686, 2698), (-3230,
    2945, 2090), (-3230, -1102,
    -3439)), 4, 6, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0461 : BasePool := (.leaf ⟨((-2125, -4352, -136), (-2720,
    1445, -3740), (3400, -1564,
    -3077)), 3, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0462 : BasePool := (.node gPool1p5_pool5Part0460
    gPool1p5_pool5Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0463 : BasePool := (.leaf ⟨((-3553, 3154, -950), (646,
    -703,
    -4750), (-3230, -3610,
    95)), 4, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0464 : BasePool := (.leaf ⟨((2945, -3686, 1102), (-3230,
    -1615, 3230), (-2090, -2698,
    -3439)), 4, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0465 : BasePool := (.node gPool1p5_pool5Part0463
    gPool1p5_pool5Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0466 : BasePool := (.node gPool1p5_pool5Part0462
    gPool1p5_pool5Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0467 : BasePool := (.leaf ⟨((3553, -646, 3230), (3154,
    -703,
    -3610), (950,
    4750, -95)), 4, 1, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0468 : BasePool := (.leaf ⟨((-3553, 3154, 950), (646, -703,
    4750), (3230, 3610, 95)),
    3, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0469 : BasePool := (.node gPool1p5_pool5Part0467
    gPool1p5_pool5Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0470 : BasePool := (.leaf ⟨((-2945, 3230, 2090), (3686,
    1615,
    2698), (1102, 3230, -3439)),
    4, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0471 : BasePool := (.leaf ⟨((4195, 140, 2420), (-460, 4795,
    520), (-2380, -680, 4165)), 4, 0, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0472 : BasePool := (.node gPool1p5_pool5Part0470
    gPool1p5_pool5Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0473 : BasePool := (.node gPool1p5_pool5Part0469
    gPool1p5_pool5Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0474 : BasePool := (.node gPool1p5_pool5Part0466
    gPool1p5_pool5Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0475 : BasePool := (.node gPool1p5_pool5Part0459
    gPool1p5_pool5Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0476 : BasePool := (.leaf ⟨((-2175, 4050, -1530), (-3150,
    -2655, -2550),
    (-2970, -150, 3825)), 0, 0, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0477 : BasePool := (.leaf ⟨((1935, 4170, -1530), (-3930,
    2385,
    1530), (2070,
    630, 4335)), 0, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0478 : BasePool := (.node gPool1p5_pool5Part0476
    gPool1p5_pool5Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0479 : BasePool := (.leaf ⟨((-2527, 1330, 3914), (3610,
    2945,
    1330), (-2014,
    3610, -2527)), 3, 2, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0480 : BasePool := (.leaf ⟨((1215, -2970, -3630), (2970,
    -2415, 2970), (-3630, -2970,
    1215)), 0, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0481 : BasePool := (.node gPool1p5_pool5Part0479
    gPool1p5_pool5Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0482 : BasePool := (.node gPool1p5_pool5Part0478
    gPool1p5_pool5Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0483 : BasePool := (.leaf ⟨((-4205, 2240, 880), (-2240,
    -2995,
    -3080),
    (-880, -3080, 3635)), 3, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0484 : BasePool := (.leaf ⟨((35, -4580, 1580), (-4220,
    -805,
    -2240), (2380,
    -1360, -3995)), 3, 0, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0485 : BasePool := (.node gPool1p5_pool5Part0483
    gPool1p5_pool5Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0486 : BasePool := (.leaf ⟨((1955, 4420, -340), (-4420,
    1915,
    -520), (-340,
    520, 4805)), 3, 0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0487 : BasePool := (.leaf ⟨((1075, -3280, -3400), (-2000,
    -3475, 2720), (-4280, 800,
    -2125)), 4, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0488 : BasePool := (.node gPool1p5_pool5Part0486
    gPool1p5_pool5Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0489 : BasePool := (.node gPool1p5_pool5Part0485
    gPool1p5_pool5Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0490 : BasePool := (.node gPool1p5_pool5Part0482
    gPool1p5_pool5Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0491 : BasePool := (.leaf ⟨((4765, 620, 620), (620, -4805,
    40),
    (620, 40, -4805)), 4, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0492 : BasePool := (.leaf ⟨((-3245, -1720, -3160), (-520,
    4435, -1880), (3560,
    -920, -3155)), 4, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0493 : BasePool := (.node gPool1p5_pool5Part0491
    gPool1p5_pool5Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0494 : BasePool := (.leaf ⟨((-1935, 3930, 2070), (-1278,
    -2655, 3846),
    (4254, 990, 2097)), 0, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0495 : BasePool := (.leaf ⟨((3519, 1890, -2742), (2550,
    -4095,
    450), (-2142,
    -1770, -3969)), 0, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0496 : BasePool := (.node gPool1p5_pool5Part0494
    gPool1p5_pool5Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0497 : BasePool := (.node gPool1p5_pool5Part0493
    gPool1p5_pool5Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0498 : BasePool := (.leaf ⟨((4095, -1170, -2310), (1890,
    4305,
    1170), (1770, -1890, 4095)), 0, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0499 : BasePool := (.leaf ⟨((3995, -1360, 2380), (-2560,
    -3355,
    2380), (980, -3220, -3485)), 2, 0, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0500 : BasePool := (.node gPool1p5_pool5Part0498
    gPool1p5_pool5Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0501 : BasePool := (.leaf ⟨((35, 3620, 3220), (-2980, 2555,
    -2840), (-3820, -1960, 2245)), 2, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0502 : BasePool := (.leaf ⟨((1115, 2620, 3920), (-4580,
    -355,
    1540), (1120, -4060, 2395)), 3, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0503 : BasePool := (.node gPool1p5_pool5Part0501
    gPool1p5_pool5Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0504 : BasePool := (.node gPool1p5_pool5Part0500
    gPool1p5_pool5Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0505 : BasePool := (.node gPool1p5_pool5Part0497
    gPool1p5_pool5Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0506 : BasePool := (.node gPool1p5_pool5Part0490
    gPool1p5_pool5Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0507 : BasePool := (.node gPool1p5_pool5Part0475
    gPool1p5_pool5Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0508 : BasePool := (.node gPool1p5_pool5Part0444
    gPool1p5_pool5Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0509 : BasePool := (.node gPool1p5_pool5Part0381
    gPool1p5_pool5Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p5_pool5Part0510 : BasePool := (.node gPool1p5_pool5Part0254
    gPool1p5_pool5Part0509)

/-- Generated certificate root. -/
noncomputable def pool5 : BasePool := gPool1p5_pool5Part0510

theorem pool5_ok : poolValid 17 19 dirs17 dirs19 pool5 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
