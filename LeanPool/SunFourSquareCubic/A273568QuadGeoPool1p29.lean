/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p29 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool29` for the quad geo pool1p29 case. -/
noncomputable abbrev gPool1p29_pool29Part0000 : BasePool := (.leaf ⟨((-495, 1578, 4554), (4770,
    -495, 690), (690, 4554, -1503)), 0, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0001 : BasePool := (.leaf ⟨((-1925, 1720, -4100), (2536,
    -3245,
    -2552), (-3652, -3160, 389)), 1, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0002 : BasePool := (.node gPool1p29_pool29Part0000
    gPool1p29_pool29Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0003 : BasePool := (.leaf ⟨((-595, -3400, -3400), (-4520,
    -773, 1564), (-1640, 3364, -3077)), 1, 6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0004 : BasePool := (.leaf ⟨((-4655, -950, 950), (950, 95,
    4750),
    (-950, 4750, 95)), 2, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0005 : BasePool := (.node gPool1p29_pool29Part0003
    gPool1p29_pool29Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0006 : BasePool := (.node gPool1p29_pool29Part0002
    gPool1p29_pool29Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0007 : BasePool := (.leaf ⟨((3155, 1880, 3160), (920,
    -4435,
    1720), (3560, -520, -3245)), 2, 0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0008 : BasePool := (.leaf ⟨((-485, 980, -4720), (-1780,
    -4445, -740),
    (-4480, 1660, 805)), 4, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0009 : BasePool := (.node gPool1p29_pool29Part0007
    gPool1p29_pool29Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0010 : BasePool := (.leaf ⟨((3663, -3150, -366), (-3066,
    -3375,
    -1638), (810, 1470, -4545)), 0, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0011 : BasePool := (.leaf ⟨((945, 1770, -4410), (2322,
    -4095, -1146),
    (-4146, -1890, -1647)), 0, 3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0012 : BasePool := (.node gPool1p29_pool29Part0010
    gPool1p29_pool29Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0013 : BasePool := (.node gPool1p29_pool29Part0009
    gPool1p29_pool29Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0014 : BasePool := (.node gPool1p29_pool29Part0006
    gPool1p29_pool29Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0015 : BasePool := (.leaf ⟨((-3995, -2516, 1088),
    (980, 485, 4720), (-2560, 4112, 109)), 2, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0016 : BasePool := (.leaf ⟨((1709, 1960, -4088), (4088,
    -2555, 484), (-1960, -3620, -2555)), 4, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0017 : BasePool := (.node gPool1p29_pool29Part0015
    gPool1p29_pool29Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0018 : BasePool := (.leaf ⟨((3077, -3236, -1880),
    (-1564, -3323, 3160), (-3400, -1400, -3155)), 4, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0019 : BasePool := (.leaf ⟨((3743, 2774, 1330),
    (-2926, 3857, 190), (-950, -950, 4655)), 2, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0020 : BasePool := (.node gPool1p29_pool29Part0018
    gPool1p29_pool29Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0021 : BasePool := (.node gPool1p29_pool29Part0017
    gPool1p29_pool29Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0022 : BasePool := (.leaf ⟨((-95, 3230,
    -3610), (-4294, 1615, 1558), (2242, 3230, 2831)), 4, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0023 : BasePool := (.leaf ⟨((3155, -3160, -1880),
    (-2872, -571, -3860), (2296, 3628, -2245)), 2, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0024 : BasePool := (.node gPool1p29_pool29Part0022
    gPool1p29_pool29Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0025 : BasePool := (.leaf ⟨((1571, -172,
    -4580), (-4540, 605, -1580), (628, 4804, 35)), 2, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0026 : BasePool := (.leaf ⟨((4795, -460, -520),
    (460, -613, 4784), (-520, -4784, -563)), 4, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0027 : BasePool := (.node gPool1p29_pool29Part0025
    gPool1p29_pool29Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0028 : BasePool := (.node gPool1p29_pool29Part0024
    gPool1p29_pool29Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0029 : BasePool := (.node gPool1p29_pool29Part0021
    gPool1p29_pool29Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0030 : BasePool := (.node gPool1p29_pool29Part0014
    gPool1p29_pool29Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0031 : BasePool := (.leaf ⟨((2363, 3400, -2516), (-4216,
    2125, -1088), (340, 2720, 3995)), 4, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0032 : BasePool := (.leaf ⟨((-3995, 1460, 2320), (340,
    -3805, 2980), (2720, 2620, 3035)), 3, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0033 : BasePool := (.node gPool1p29_pool29Part0031
    gPool1p29_pool29Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0034 : BasePool := (.leaf ⟨((-1445, -2720, 3740), (-4352,
    2125, -136), (-1564, -3400, -3077)), 2, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0035 : BasePool := (.leaf ⟨((5,
    -220, 4840), (4004, -2725, -128), (2728, 4000, 179)), 2, 2, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0036 : BasePool := (.node gPool1p29_pool29Part0034
    gPool1p29_pool29Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0037 : BasePool := (.node gPool1p29_pool29Part0033
    gPool1p29_pool29Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0038 : BasePool := (.leaf ⟨((4795, 520, -460), (520,
    -563,
    4784), (460, -4784, -613)), 2, 6, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0039 : BasePool := (.leaf ⟨((-4147,
    -2504, 80), (-2104, 3397, -2740), (1360, -2380, -3995)), 3, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0040 : BasePool := (.node gPool1p29_pool29Part0038
    gPool1p29_pool29Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0041 : BasePool := (.leaf ⟨((4429,
    -1960, 128), (872, 2245, 4204), (-1760, -3820, 2405)), 4, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0042 : BasePool := (.leaf ⟨((187, 2380,
    4216), (884, -4165, 2312), (4760, 680, -595)), 1, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0043 : BasePool := (.node gPool1p29_pool29Part0041
    gPool1p29_pool29Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0044 : BasePool := (.node gPool1p29_pool29Part0040
    gPool1p29_pool29Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0045 : BasePool := (.node gPool1p29_pool29Part0037
    gPool1p29_pool29Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0046 : BasePool := (.leaf ⟨((-1285, -4520, 1180), (920,
    955,
    4660), (-4580, 1460, 605)), 4, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0047 : BasePool := (.leaf ⟨((-3087,
    1566, -3390), (-2310, 2655, 3330), (2934, 3738, -945)), 0, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0048 : BasePool := (.node gPool1p29_pool29Part0046
    gPool1p29_pool29Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0049 : BasePool := (.leaf ⟨((-1503, 4554, -690), (-690,
    495,
    4770), (4554, 1578, 495)), 0, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0050 : BasePool := (.leaf ⟨((-3825,
    150, -2970), (-2754, 1647, 3630), (1122, 4554, -1215)), 0, 4, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0051 : BasePool := (.node gPool1p29_pool29Part0049
    gPool1p29_pool29Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0052 : BasePool := (.node gPool1p29_pool29Part0048
    gPool1p29_pool29Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0053 : BasePool := (.leaf ⟨((3155, -3160, 1880), (-2872,
    -571, 3860), (-2296, -3628, -2245)), 1, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0054 : BasePool := (.leaf ⟨((-1507, 4580, 476), (-3020,
    -605, -3740), (-3476, -1460, 3043)), 1, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0055 : BasePool := (.node gPool1p29_pool29Part0053
    gPool1p29_pool29Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0056 : BasePool := (.leaf ⟨((-2387, 40, 4216), (520,
    -4805,
    340), (4184, 620, 2363)), 1, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0057 : BasePool := (.leaf ⟨((-3875,
    1780, -2300), (-1916, -4445, -212), (-2188, 740, 4259)), 1, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0058 : BasePool := (.node gPool1p29_pool29Part0056
    gPool1p29_pool29Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0059 : BasePool := (.node gPool1p29_pool29Part0055
    gPool1p29_pool29Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0060 : BasePool := (.node gPool1p29_pool29Part0052
    gPool1p29_pool29Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0061 : BasePool := (.node gPool1p29_pool29Part0045
    gPool1p29_pool29Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0062 : BasePool := (.node gPool1p29_pool29Part0030
    gPool1p29_pool29Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0063 : BasePool := (.leaf ⟨((1253, -1300, 4496), (-3820,
    2405, 1760), (-2704, -4000, -403)),
    1, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0064 : BasePool := (.leaf ⟨((635, 4664, 1148), (-4280,
    1075,
    -2000), (-2180, -752, 4261)), 1, 6,
    11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0065 : BasePool := (.node gPool1p29_pool29Part0063
    gPool1p29_pool29Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0066 : BasePool := (.leaf ⟨((3077, 3236, -1880), (1564,
    -3323, -3160), (-3400, 1400, -3155)), 2,
    1, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0067 : BasePool := (.leaf ⟨((2611, 1360, 3848), (-4048,
    1445, 2236), (-520, -4420, 1915)), 2, 2, 3,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0068 : BasePool := (.node gPool1p29_pool29Part0066
    gPool1p29_pool29Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0069 : BasePool := (.node gPool1p29_pool29Part0065
    gPool1p29_pool29Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0070 : BasePool := (.leaf ⟨((-3043, -2380, -2924),
    (-2180,
    -1955, 3860), (-3076, 3740, 157)),
    2, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0071 : BasePool := (.leaf ⟨((-3475, 2720, -2000), (-3104,
    -1445, 3428), (1328, 3740, 2779)), 2, 2,
    3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0072 : BasePool := (.node gPool1p29_pool29Part0070
    gPool1p29_pool29Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0073 : BasePool := (.leaf ⟨((-157, 4324, 2180), (3124,
    1757,
    -3260), (-3700, 1300, -2845)), 3, 1,
    16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0074 : BasePool := (.leaf ⟨((3043, 3524, 1340), (2924,
    -3293, 2020), (2380, -460, -4195)), 4, 1, 17,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0075 : BasePool := (.node gPool1p29_pool29Part0073
    gPool1p29_pool29Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0076 : BasePool := (.node gPool1p29_pool29Part0072
    gPool1p29_pool29Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0077 : BasePool := (.node gPool1p29_pool29Part0069
    gPool1p29_pool29Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0078 : BasePool := (.leaf ⟨((-1983, 3906, 2070), (-4410,
    -1905, -630), (306, -2142,
    4335)), 0, 1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0079 : BasePool := (.leaf ⟨((-667, -2420, 4144), (-3700,
    -2405, -2000), (3056, -3440,
    -1517)), 4, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0080 : BasePool := (.node gPool1p29_pool29Part0078
    gPool1p29_pool29Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0081 : BasePool := (.leaf ⟨((-2587, -884, 4000), (-4084,
    187, -2600), (320, -4760,
    -845)), 4, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0082 : BasePool := (.leaf ⟨((-2125, -3400, 2720), (136,
    -3077, -3740), (4352, -1564,
    1445)), 1, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0083 : BasePool := (.node gPool1p29_pool29Part0081
    gPool1p29_pool29Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0084 : BasePool := (.node gPool1p29_pool29Part0080
    gPool1p29_pool29Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0085 : BasePool := (.leaf ⟨((2641, -1330, -3838), (-1862,
    -4465, 266),
    (-3610, 1330, -2945)), 4, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0086 : BasePool := (.leaf ⟨((-1615, -3230, 3230), (-3686,
    2945, 1102),
    (-2698, -2090, -3439)), 3, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0087 : BasePool := (.node gPool1p29_pool29Part0085
    gPool1p29_pool29Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0088 : BasePool := (.leaf ⟨((817, 4294, -2090), (494,
    2033,
    4370),
    (4750, -950, -95)), 1, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0089 : BasePool := (.leaf ⟨((-3077, 136, -3740), (-3400,
    -2125, 2720), (-1564,
    4352, 1445)), 1, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0090 : BasePool := (.node gPool1p29_pool29Part0088
    gPool1p29_pool29Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0091 : BasePool := (.node gPool1p29_pool29Part0087
    gPool1p29_pool29Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0092 : BasePool := (.node gPool1p29_pool29Part0084
    gPool1p29_pool29Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0093 : BasePool := (.node gPool1p29_pool29Part0077
    gPool1p29_pool29Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0094 : BasePool := (.leaf ⟨((1309, 2788, -3740),
    (-4012, -1309, -2380), (-2380, 3740, 1955)), 1, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0095 : BasePool := (.leaf ⟨((-3995, -2720, 340),
    (2720, -3859, 1088), (-340, 1088, 4709)), 1, 5, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0096 : BasePool := (.node gPool1p29_pool29Part0094
    gPool1p29_pool29Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0097 : BasePool := (.leaf ⟨((3035, 2620, -2720),
    (-2980, 3805, 340), (2320, 1460, 3995)), 4, 0, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0098 : BasePool := (.leaf ⟨((1955, -340, -4420), (-340,
    4805, -520), (4420, 520, 1915)), 1, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0099 : BasePool := (.node gPool1p29_pool29Part0097
    gPool1p29_pool29Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0100 : BasePool := (.node gPool1p29_pool29Part0096
    gPool1p29_pool29Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0101 : BasePool := (.leaf ⟨((1445, 4420, -1360),
    (4580, -1565, -220), (-640, -1220, -4645)), 3, 0, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0102 : BasePool := (.leaf ⟨((-3245, -3160, 1720),
    (-3560, 3155, -920), (-520, -1880, -4435)), 3, 0, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0103 : BasePool := (.node gPool1p29_pool29Part0101
    gPool1p29_pool29Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0104 : BasePool := (.leaf ⟨((-3365, -3280,
    1180), (-2720, 1445, -3740), (2180, -3260, -2845)), 3, 0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0105 : BasePool := (.leaf ⟨((1713, -1530,
    -4266), (-2034, -4335, 738), (-4050, 1530, -2175)), 0, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0106 : BasePool := (.node gPool1p29_pool29Part0104
    gPool1p29_pool29Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0107 : BasePool := (.node gPool1p29_pool29Part0103
    gPool1p29_pool29Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0108 : BasePool := (.node gPool1p29_pool29Part0100
    gPool1p29_pool29Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0109 : BasePool := (.leaf ⟨((1071, -1170, 4578), (-2550,
    -4095, -450), (3978, -2310, -1521)), 0, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0110 : BasePool := (.leaf ⟨((-3825, -1530, 2550), (-2958,
    2385, -3006), (-306, -3930, -2817)), 0, 3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0111 : BasePool := (.node gPool1p29_pool29Part0109
    gPool1p29_pool29Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0112 : BasePool := (.leaf ⟨((2075, 2900, -3280), (-1780,
    3875, 2300), (4000, 220, 2725)), 1, 0, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0113 : BasePool := (.leaf ⟨((2555, 1720, 3740), (-680,
    -4165, 2380), (4060, -1780, -1955)), 3, 0, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0114 : BasePool := (.node gPool1p29_pool29Part0112
    gPool1p29_pool29Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0115 : BasePool := (.node gPool1p29_pool29Part0111
    gPool1p29_pool29Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0116 : BasePool := (.leaf ⟨((-805, -4220, 2240), (-4580,
    35,
    -1580), (1360, -2380, -3995)), 3, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0117 : BasePool := (.leaf ⟨((-605, -1180, 4660), (-4580,
    -1285, -920), (1460, -4520, -955)), 3, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0118 : BasePool := (.node gPool1p29_pool29Part0116
    gPool1p29_pool29Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0119 : BasePool := (.leaf ⟨((-1885, 2020, 3980), (4420,
    1445, 1360), (-620, 4160, -2405)), 3, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0120 : BasePool := (.leaf ⟨((1445, 640, 4580), (1360,
    -4645,
    220), (4420, 1220, -1565)), 3, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0121 : BasePool := (.node gPool1p29_pool29Part0119
    gPool1p29_pool29Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0122 : BasePool := (.node gPool1p29_pool29Part0118
    gPool1p29_pool29Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0123 : BasePool := (.node gPool1p29_pool29Part0115
    gPool1p29_pool29Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0124 : BasePool := (.node gPool1p29_pool29Part0108
    gPool1p29_pool29Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0125 : BasePool := (.node gPool1p29_pool29Part0093
    gPool1p29_pool29Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0126 : BasePool := (.node gPool1p29_pool29Part0062
    gPool1p29_pool29Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0127 : BasePool := (.leaf ⟨((-1071, 1122, 4590), (4122,
    -2079, 1470),
    (2310, 4230, -495)), 0, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0128 : BasePool := (.leaf ⟨((849, -1530, -4518), (-4770,
    -255, -810), (18,
    4590, -1551)), 0, 2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0129 : BasePool := (.node gPool1p29_pool29Part0127
    gPool1p29_pool29Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0130 : BasePool := (.leaf ⟨((-4113, -2550, -234), (-2466,
    3825, 1662),
    (-690, 1530, -4545)), 0, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0131 : BasePool := (.leaf ⟨((-639, 4410, -1902), (-3390,
    945, 3330), (3402,
    1770, 2961)), 0, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0132 : BasePool := (.node gPool1p29_pool29Part0130
    gPool1p29_pool29Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0133 : BasePool := (.node gPool1p29_pool29Part0129
    gPool1p29_pool29Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0134 : BasePool := (.leaf ⟨((-417, 450, -4806), (1494,
    -4575, -558),
    (-4590, -1530, 255)), 0, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0135 : BasePool := (.leaf ⟨((-3105, -1530, 3390), (-1122,
    -3825, -2754),
    (3546, -2550, 2097)), 0, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0136 : BasePool := (.node gPool1p29_pool29Part0134
    gPool1p29_pool29Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0137 : BasePool := (.leaf ⟨((945, 1230, 4590), (-4698,
    945,
    714),
    (-714, -4590, 1377)), 0, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0138 : BasePool := (.leaf ⟨((-1647, -150, -4554), (2754,
    3825, -1122), (3630,
    -2970, -1215)), 0, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0139 : BasePool := (.node gPool1p29_pool29Part0137
    gPool1p29_pool29Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0140 : BasePool := (.node gPool1p29_pool29Part0136
    gPool1p29_pool29Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0141 : BasePool := (.node gPool1p29_pool29Part0133
    gPool1p29_pool29Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0142 : BasePool := (.leaf ⟨((-4239, 810, 2202), (-1230,
    3105, -3510), (-1998, -3630, -2511)), 0, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0143 : BasePool := (.leaf ⟨((-2847, -3510, 1746), (-2754,
    255, -3978), (2790, -3330, -2145)), 0, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0144 : BasePool := (.node gPool1p29_pool29Part0142
    gPool1p29_pool29Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0145 : BasePool := (.leaf ⟨((609, -4662, 1170),
    (-4338, -1041, -1890), (2070, -810, -4305)), 0, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0146 : BasePool := (.leaf ⟨((255, 3510, -3330),
    (2754, -2847, -2790), (-3978, -1746, -2145)), 0, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0147 : BasePool := (.node gPool1p29_pool29Part0145
    gPool1p29_pool29Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0148 : BasePool := (.node gPool1p29_pool29Part0144
    gPool1p29_pool29Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0149 : BasePool := (.leaf ⟨((3825,
    2958, -306), (2970, -3825, 150), (-150, -306, -4833)), 0, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0150 : BasePool := (.leaf ⟨((2145, -2790,
    -3330), (3330, 3441, -738), (2790, -1962, 3441)), 0, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0151 : BasePool := (.node gPool1p29_pool29Part0149
    gPool1p29_pool29Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0152 : BasePool := (.leaf ⟨((-1075,
    -4280, 2000), (-3400, 2125, 2720), (-3280, -800, -3475)), 3, 0, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0153 : BasePool := (.leaf ⟨((-3681, 42,
    3150), (-2142, 3519, -2550), (-2310, -3330, -2655)), 0, 1, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0154 : BasePool := (.node gPool1p29_pool29Part0152
    gPool1p29_pool29Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0155 : BasePool := (.node gPool1p29_pool29Part0151
    gPool1p29_pool29Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0156 : BasePool := (.node gPool1p29_pool29Part0148
    gPool1p29_pool29Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0157 : BasePool := (.node gPool1p29_pool29Part0141
    gPool1p29_pool29Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0158 : BasePool := (.leaf ⟨((-1935, -3930, 2070), (-3726,
    207, -3090), (2418, -2826, -3105)), 0, 1, 13,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0159 : BasePool := (.leaf ⟨((-63, 2466, 4170), (4710,
    -945,
    630), (1134, 4062, -2385)), 0, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0160 : BasePool := (.node gPool1p29_pool29Part0158
    gPool1p29_pool29Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0161 : BasePool := (.leaf ⟨((-3087, -1566, -3390), (2310,
    2655, -3330), (2934, -3738, -945)), 0, 1, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0162 : BasePool := (.leaf ⟨((255, -3510, 3330), (-2754,
    -2847, -2790), (3978, -1746, -2145)), 0, 1, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0163 : BasePool := (.node gPool1p29_pool29Part0161
    gPool1p29_pool29Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0164 : BasePool := (.node gPool1p29_pool29Part0160
    gPool1p29_pool29Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0165 : BasePool := (.leaf ⟨((2175, -4158, 1206), (2970,
    2415, 2970), (-3150, -594, 3633)), 0, 5, 9,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0166 : BasePool := (.leaf ⟨((2145, 2790, 3330), (-3330,
    3441, -738), (-2790, -1962, 3441)), 0, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0167 : BasePool := (.node gPool1p29_pool29Part0165
    gPool1p29_pool29Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0168 : BasePool := (.leaf ⟨((-1915, -520, -4420), (3224,
    3155, -1768), (3068, -3640, -901)), 1, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0169 : BasePool := (.leaf ⟨((-163, -4660, 1316), (4540,
    -605, -1580), (1684, 1180, 4387)), 1, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0170 : BasePool := (.node gPool1p29_pool29Part0168
    gPool1p29_pool29Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0171 : BasePool := (.node gPool1p29_pool29Part0167
    gPool1p29_pool29Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0172 : BasePool := (.node gPool1p29_pool29Part0164
    gPool1p29_pool29Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0173 : BasePool := (.leaf ⟨((2245, 3220, -2840), (724,
    2875,
    3832), (4232, -2200, 851)), 1,
    2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0174 : BasePool := (.leaf ⟨((-845, 4480, -1640), (-3616,
    485, 3188), (3112, 1780, 3259)), 1, 3, 5,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0175 : BasePool := (.node gPool1p29_pool29Part0173
    gPool1p29_pool29Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0176 : BasePool := (.leaf ⟨((-1883, 1660, 4144), (-4220,
    805, -2240), (-1456, -4480, 1133)), 1, 3,
    16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0177 : BasePool := (.leaf ⟨((4165, 520, -2420), (-1496,
    -3245, -3272), (-1972, 3560, -2629)), 1, 3, 17,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0178 : BasePool := (.node gPool1p29_pool29Part0176
    gPool1p29_pool29Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0179 : BasePool := (.node gPool1p29_pool29Part0175
    gPool1p29_pool29Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0180 : BasePool := (.leaf ⟨((-1565, -4580, 220), (3628,
    -1379, -2900), (2804, -772, 3875)),
    1, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0181 : BasePool := (.leaf ⟨((-4429, 872, 1760), (1960,
    2245,
    3820), (-128, 4204, -2405)), 1, 4,
    16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0182 : BasePool := (.node gPool1p29_pool29Part0180
    gPool1p29_pool29Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0183 : BasePool := (.leaf ⟨((4403, 1496, -1360), (1496,
    -4603, -220), (-1360, -220, -4645)), 1,
    4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0184 : BasePool := (.leaf ⟨((-1075, 3656, -2992), (1720,
    -2555, -3740), (-4400, -1892, -731)), 1, 5,
    4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0185 : BasePool := (.node gPool1p29_pool29Part0183
    gPool1p29_pool29Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0186 : BasePool := (.node gPool1p29_pool29Part0182
    gPool1p29_pool29Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0187 : BasePool := (.node gPool1p29_pool29Part0179
    gPool1p29_pool29Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0188 : BasePool := (.node gPool1p29_pool29Part0172
    gPool1p29_pool29Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0189 : BasePool := (.node gPool1p29_pool29Part0157
    gPool1p29_pool29Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0190 : BasePool := (.leaf ⟨((635, -2116, -4312), (4420,
    -1445,
    1360), (-1880, -4112, 1741)), 1, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0191 : BasePool := (.leaf ⟨((-1955, -2180, -3860),
    (-2380,
    -3043,
    2924), (-3740, 3076, 157)), 1, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0192 : BasePool := (.node gPool1p29_pool29Part0190
    gPool1p29_pool29Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0193 : BasePool := (.leaf ⟨((989, -4148, 2300), (-4060,
    -1955,
    -1780), (2452, -1564, -3875)), 3, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0194 : BasePool := (.leaf ⟨((773, 1564, 4520), (-3364,
    -3077, 1640),
    (3400, -3400, 595)), 3, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0195 : BasePool := (.node gPool1p29_pool29Part0193
    gPool1p29_pool29Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0196 : BasePool := (.node gPool1p29_pool29Part0192
    gPool1p29_pool29Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0197 : BasePool := (.leaf ⟨((-4379, -1972, 640), (-1460,
    3995,
    2320), (-1472, 1904, -4205)), 3, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0198 : BasePool := (.leaf ⟨((-2275, -4100, 1220), (-1972,
    -221,
    -4420), (3796, -2572, -1565)), 3, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0199 : BasePool := (.node gPool1p29_pool29Part0197
    gPool1p29_pool29Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0200 : BasePool := (.leaf ⟨((-2989, 2248, 3080), (-680,
    -4165, 2380), (3752, 1036, 2885)), 3, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0201 : BasePool := (.leaf ⟨((-2011, 1852, -4000), (-700,
    -4475,
    -1720), (-4352, -136, 2125)), 3, 1, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0202 : BasePool := (.node gPool1p29_pool29Part0200
    gPool1p29_pool29Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0203 : BasePool := (.node gPool1p29_pool29Part0199
    gPool1p29_pool29Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0204 : BasePool := (.node gPool1p29_pool29Part0196
    gPool1p29_pool29Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0205 : BasePool := (.leaf ⟨((37, -4420,
    1984), (3260, -1445, -3280), (3584, 1360, 2963)), 3, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0206 : BasePool := (.leaf ⟨((-1915, -4280, 1220),
    (584, 1075, 4688), (-4412, 2000, 91)), 3, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0207 : BasePool := (.node gPool1p29_pool29Part0205
    gPool1p29_pool29Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0208 : BasePool := (.leaf ⟨((-2483, -4000, 1144),
    (4160, -2405, 620), (56, 1300, 4667)), 3, 3, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0209 : BasePool := (.leaf ⟨((4091, -740, -2488), (2588,
    805,
    4016), (-200, -4720, 1075)), 3, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0210 : BasePool := (.node gPool1p29_pool29Part0208
    gPool1p29_pool29Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0211 : BasePool := (.node gPool1p29_pool29Part0207
    gPool1p29_pool29Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0212 : BasePool := (.leaf ⟨((1459, -1720, 4288),
    (2312, 4165, 884), (-4000, 1780, 2075)), 3, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0213 : BasePool := (.leaf ⟨((-35, -3220, -3620), (4676,
    925, -868), (1268, -3500, 3101)), 3, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0214 : BasePool := (.node gPool1p29_pool29Part0212
    gPool1p29_pool29Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0215 : BasePool := (.leaf ⟨((-1715, 680, -4480), (2968,
    -3451, -1660), (-3424, -3332, 805)), 4, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0216 : BasePool := (.leaf ⟨((2893, 224, -3880), (3776,
    -1307,
    2740), (-920, -4660, -955)), 4, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0217 : BasePool := (.node gPool1p29_pool29Part0215
    gPool1p29_pool29Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0218 : BasePool := (.node gPool1p29_pool29Part0214
    gPool1p29_pool29Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0219 : BasePool := (.node gPool1p29_pool29Part0211
    gPool1p29_pool29Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0220 : BasePool := (.node gPool1p29_pool29Part0204
    gPool1p29_pool29Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0221 : BasePool := (.leaf ⟨((-3227,
    -2836, 2240), (-3436, 1477, -3080), (1120, -3640, -2995)), 4, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0222 : BasePool := (.leaf ⟨((-605,
    1460, 4580), (-1852, 4189, -1580), (-4436, -1948, 35)), 4, 1, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0223 : BasePool := (.node gPool1p29_pool29Part0221
    gPool1p29_pool29Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0224 : BasePool := (.leaf ⟨((-4165,
    1780, 1720), (1972, 4421, 200), (-1496, 872, -4525)), 4, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0225 : BasePool := (.leaf ⟨((2597, 4060,
    496), (-3620, 2555, -1960), (-1904, 680, 4403)), 4, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0226 : BasePool := (.node gPool1p29_pool29Part0224
    gPool1p29_pool29Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0227 : BasePool := (.node gPool1p29_pool29Part0223
    gPool1p29_pool29Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0228 : BasePool := (.leaf ⟨((-2629,
    -3020, 2728), (1228, -3685, -2896), (3880, -880, 2765)), 4, 2, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0229 : BasePool := (.leaf ⟨((3043, -2380,
    2924), (1340, 4195, 2020), (-3524, -460, 3293)), 4, 2, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0230 : BasePool := (.node gPool1p29_pool29Part0228
    gPool1p29_pool29Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0231 : BasePool := (.leaf ⟨((-1915, 3880,
    -2180), (-3544, -2765, -1808), (-2692, 880, 3931)), 4, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0232 : BasePool := (.leaf ⟨((4403, -680, -1904),
    (-680, -4795, 140), (-1904, 140, -4453)), 4, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0233 : BasePool := (.node gPool1p29_pool29Part0231
    gPool1p29_pool29Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0234 : BasePool := (.node gPool1p29_pool29Part0230
    gPool1p29_pool29Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0235 : BasePool := (.node gPool1p29_pool29Part0227
    gPool1p29_pool29Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0236 : BasePool := (.leaf ⟨((109, 1088, -4720), (2560,
    3995,
    980), (4112, -2516, -485)), 4, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0237 : BasePool := (.leaf ⟨((-731,
    -2992, 3740), (-880, -3635, -3080), (4708, -1144, 5)), 4, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0238 : BasePool := (.node gPool1p29_pool29Part0236
    gPool1p29_pool29Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0239 : BasePool := (.leaf ⟨((221,
    2572, -4100), (4420, 1565, 1220), (1972, -3796, -2275)), 4, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0240 : BasePool := (.leaf ⟨((-275, 1568,
    -4576), (-4000, -2651, -668), (-2720, 3740, 1445)), 4, 5, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0241 : BasePool := (.node gPool1p29_pool29Part0239
    gPool1p29_pool29Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0242 : BasePool := (.node gPool1p29_pool29Part0238
    gPool1p29_pool29Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0243 : BasePool := (.leaf ⟨((595, 1400, -4600), (-4760,
    827,
    -364), (680, 4564, 1477)), 4, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0244 : BasePool := (.leaf ⟨((3875,
    2908, -44), (-2900, 3869, 308), (220, -220, 4835)), 4, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0245 : BasePool := (.node gPool1p29_pool29Part0243
    gPool1p29_pool29Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0246 : BasePool := (.leaf ⟨((-605,
    -172, -4804), (4540, 1571, -628), (1580, -4580, -35)), 4, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0247 : BasePool := (.leaf ⟨((-2033, -4294,
    -950), (494, 817, -4750), (4370, -2090, 95)), 3, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0248 : BasePool := (.node gPool1p29_pool29Part0246
    gPool1p29_pool29Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0249 : BasePool := (.node gPool1p29_pool29Part0245
    gPool1p29_pool29Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0250 : BasePool := (.node gPool1p29_pool29Part0242
    gPool1p29_pool29Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0251 : BasePool := (.node gPool1p29_pool29Part0235
    gPool1p29_pool29Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0252 : BasePool := (.node gPool1p29_pool29Part0220
    gPool1p29_pool29Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0253 : BasePool := (.node gPool1p29_pool29Part0189
    gPool1p29_pool29Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0254 : BasePool := (.node gPool1p29_pool29Part0126
    gPool1p29_pool29Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0255 : BasePool := (.leaf ⟨((817, 4750, -494), (-2090,
    -95,
    -4370), (-4294, 950, 2033)), 1,
    2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0256 : BasePool := (.leaf ⟨((3485, 2380, -2380), (-476,
    -3043, -3740), (-3332, 2924, -1955)), 3, 1, 0,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0257 : BasePool := (.node gPool1p29_pool29Part0255
    gPool1p29_pool29Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0258 : BasePool := (.leaf ⟨((-901, 3400, -3332), (4760,
    595,
    -680), (-68, -3400, -3451)), 4, 3, 0,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0259 : BasePool := (.leaf ⟨((-1955, 3740, -2380), (4060,
    2555, 680), (1780, -1720, -4165)), 4, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0260 : BasePool := (.node gPool1p29_pool29Part0258
    gPool1p29_pool29Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0261 : BasePool := (.node gPool1p29_pool29Part0257
    gPool1p29_pool29Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0262 : BasePool := (.leaf ⟨((-1551, 4590, 18), (-810,
    -255,
    -4770), (-4518, -1530, 849)), 0, 3, 3,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0263 : BasePool := (.leaf ⟨((-3743, 950, 2926), (1330,
    4655,
    190), (-2774, 950, -3857)), 3, 2, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0264 : BasePool := (.node gPool1p29_pool29Part0262
    gPool1p29_pool29Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0265 : BasePool := (.leaf ⟨((3355, 1760, -3020), (3440,
    -2405, 2420), (-620, -3820, -2915)), 3, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0266 : BasePool := (.leaf ⟨((-3663, 3066, 810), (3150,
    3375,
    1470), (366, 1638, -4545)), 0, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0267 : BasePool := (.node gPool1p29_pool29Part0265
    gPool1p29_pool29Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0268 : BasePool := (.node gPool1p29_pool29Part0264
    gPool1p29_pool29Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0269 : BasePool := (.node gPool1p29_pool29Part0261
    gPool1p29_pool29Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0270 : BasePool := (.leaf ⟨((-3441, -3330, 738), (2790,
    -2145, 3330), (-1962, 2790, 3441)), 0, 3,
    16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0271 : BasePool := (.leaf ⟨((-1935, 3930, -2070), (3726,
    207, -3090), (-2418, -2826, -3105)), 0, 4, 12,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0272 : BasePool := (.node gPool1p29_pool29Part0270
    gPool1p29_pool29Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0273 : BasePool := (.leaf ⟨((-3035, 2980, 2320), (604,
    -2555, 4072), (3728, 2840, 1229)), 1, 2, 15,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0274 : BasePool := (.leaf ⟨((2245, 340, -4280), (-3820,
    2363, -1816), (1960, 4216, 1363)), 1, 5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0275 : BasePool := (.node gPool1p29_pool29Part0273
    gPool1p29_pool29Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0276 : BasePool := (.node gPool1p29_pool29Part0272
    gPool1p29_pool29Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0277 : BasePool := (.leaf ⟨((-2765, 2728, 2896), (-3880,
    -2629, -1228), (880, -3020, 3685)), 1, 6,
    15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0278 : BasePool := (.leaf ⟨((-275, -4832, -224), (4000,
    -101, -2732), (2720, -340, 3995)), 1, 6, 15,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0279 : BasePool := (.node gPool1p29_pool29Part0277
    gPool1p29_pool29Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0280 : BasePool := (.leaf ⟨((-1445, 3740, -2720), (-3428,
    -2779, -2000), (-3104, 1328, 3475)), 3, 1,
    9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0281 : BasePool := (.leaf ⟨((-4763, 116, 880), (884, 187,
    4760), (80, 4840, -205)), 3, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0282 : BasePool := (.node gPool1p29_pool29Part0280
    gPool1p29_pool29Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0283 : BasePool := (.node gPool1p29_pool29Part0279
    gPool1p29_pool29Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0284 : BasePool := (.node gPool1p29_pool29Part0276
    gPool1p29_pool29Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0285 : BasePool := (.node gPool1p29_pool29Part0269
    gPool1p29_pool29Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0286 : BasePool := (.leaf ⟨((3763, 2720, 1384), (640,
    1445,
    -4580), (-2984, 3740,
    763)), 3, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0287 : BasePool := (.leaf ⟨((2845, 2180, -3260), (2284,
    -4195, -812), (-3188, -1060,
    -3491)), 3, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0288 : BasePool := (.node gPool1p29_pool29Part0286
    gPool1p29_pool29Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0289 : BasePool := (.leaf ⟨((-4709, -340, 1088), (-812,
    -2245, -4216), (800, -4280,
    2125)), 4, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0290 : BasePool := (.leaf ⟨((4261, 2240, 548), (-2048,
    4205,
    -1264), (-1060, 880, 4645)),
    4, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0291 : BasePool := (.node gPool1p29_pool29Part0289
    gPool1p29_pool29Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0292 : BasePool := (.node gPool1p29_pool29Part0288
    gPool1p29_pool29Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0293 : BasePool := (.leaf ⟨((2845, 3740, -1180), (212,
    1309,
    4660), (3916, -2788,
    605)), 4, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0294 : BasePool := (.leaf ⟨((901, -1768, -4420), (3640,
    3155, -520), (3068, -3224, 1915)),
    4, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0295 : BasePool := (.node gPool1p29_pool29Part0293
    gPool1p29_pool29Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0296 : BasePool := (.leaf ⟨((4429, 128, -1960), (-1760,
    2405, -3820), (872, 4204, 2245)),
    4, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0297 : BasePool := (.leaf ⟨((1445, 2020, -4160), (3740,
    2053, 2296), (2720, -3896, -947)), 4, 6,
    18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0298 : BasePool := (.node gPool1p29_pool29Part0296
    gPool1p29_pool29Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0299 : BasePool := (.node gPool1p29_pool29Part0295
    gPool1p29_pool29Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0300 : BasePool := (.node gPool1p29_pool29Part0292
    gPool1p29_pool29Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0301 : BasePool := (.leaf ⟨((-95, -3610, 3230), (2090,
    -2945, -3230), (4370,
    1330, 1615)), 4, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0302 : BasePool := (.leaf ⟨((2565, -1368, 3876), (-2280,
    -4275, 0), (3420, -1824,
    -2907)), 0, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0303 : BasePool := (.node gPool1p29_pool29Part0301
    gPool1p29_pool29Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0304 : BasePool := (.leaf ⟨((3035, -2980, -2320), (-2620,
    -3805, 1460), (-2720,
    340, -3995)), 1, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0305 : BasePool := (.leaf ⟨((3969, -2142, 1770), (-2742,
    -3519, 1890), (450, -2550,
    -4095)), 0, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0306 : BasePool := (.node gPool1p29_pool29Part0304
    gPool1p29_pool29Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0307 : BasePool := (.node gPool1p29_pool29Part0303
    gPool1p29_pool29Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0308 : BasePool := (.leaf ⟨((-2075, -4364, 352), (1780,
    -485, 4480),
    (-4000, 2048, 1811)), 1, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0309 : BasePool := (.leaf ⟨((-3245, -1720, -3160), (2536,
    1925, -3652),
    (2552, -4100, -389)), 4, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0310 : BasePool := (.node gPool1p29_pool29Part0308
    gPool1p29_pool29Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0311 : BasePool := (.leaf ⟨((2817, -3930, 306), (3006,
    2385,
    2958),
    (-2550, -1530, 3825)), 0, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0312 : BasePool := (.leaf ⟨((-3441, 3330, -738), (-2790,
    -2145, 3330),
    (1962, 2790, 3441)), 0, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0313 : BasePool := (.node gPool1p29_pool29Part0311
    gPool1p29_pool29Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0314 : BasePool := (.node gPool1p29_pool29Part0310
    gPool1p29_pool29Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0315 : BasePool := (.node gPool1p29_pool29Part0307
    gPool1p29_pool29Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0316 : BasePool := (.node gPool1p29_pool29Part0300
    gPool1p29_pool29Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0317 : BasePool := (.node gPool1p29_pool29Part0285
    gPool1p29_pool29Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0318 : BasePool := (.leaf ⟨((4767,
    810, -306), (594, -4305, -2142), (-630, 2070, -4335)), 0, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0319 : BasePool := (.leaf ⟨((-3087, -2934,
    2310), (-3390, 945, -3330), (1566, -3738, -2655)), 0, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0320 : BasePool := (.node gPool1p29_pool29Part0318
    gPool1p29_pool29Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0321 : BasePool := (.leaf ⟨((-4671,
    -822, 990), (-1278, 2529, -3930), (150, -4050, -2655)), 0, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0322 : BasePool := (.leaf ⟨((-4095, 2574,
    282), (2310, 3393, 2574), (1170, 2310, -4095)), 0, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0323 : BasePool := (.node gPool1p29_pool29Part0321
    gPool1p29_pool29Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0324 : BasePool := (.node gPool1p29_pool29Part0320
    gPool1p29_pool29Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0325 : BasePool := (.leaf ⟨((-4575,
    1494, -558), (-450, 417, 4806), (1530, 4590, -255)), 0, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0326 : BasePool := (.leaf ⟨((4685, -1120,
    -520), (256, -1115, 4708), (-1208, -4580, -1019)), 1, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0327 : BasePool := (.node gPool1p29_pool29Part0325
    gPool1p29_pool29Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0328 : BasePool := (.leaf ⟨((-4061,
    -700, 2548), (2548, -2275, 3436), (700, 4220, 2275)), 3, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0329 : BasePool := (.leaf ⟨((-4771, 772,
    340), (-620, -1885, -4420), (-572, -4396, 1955)), 4, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0330 : BasePool := (.node gPool1p29_pool29Part0328
    gPool1p29_pool29Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0331 : BasePool := (.node gPool1p29_pool29Part0327
    gPool1p29_pool29Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0332 : BasePool := (.node gPool1p29_pool29Part0324
    gPool1p29_pool29Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0333 : BasePool := (.leaf ⟨((-2125, -2720, 3400), (1024,
    3365, 3332), (-4232, 2180, -901)), 4, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0334 : BasePool := (.leaf ⟨((2845,
    2180, 3260), (2284, -4195, 812), (3188, 1060, -3491)), 4, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0335 : BasePool := (.node gPool1p29_pool29Part0333
    gPool1p29_pool29Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0336 : BasePool := (.leaf ⟨((-493,
    1360, 4624), (-4720, 805, -740), (-976, -4580, 1243)), 4, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0337 : BasePool := (.leaf ⟨((1955, 4420,
    340), (-1780, 1123, -4364), (-4060, 1636, 2077)), 4, 6, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0338 : BasePool := (.node gPool1p29_pool29Part0336
    gPool1p29_pool29Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0339 : BasePool := (.node gPool1p29_pool29Part0335
    gPool1p29_pool29Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0340 : BasePool := (.leaf ⟨((-3245, -3160, -1720),
    (-3560,
    3155, 920), (520, 1880, -4435)), 4, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0341 : BasePool := (.leaf ⟨((605, -4436, 1852), (4580,
    -35,
    -1580), (1460, 1948, 4189)), 4, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0342 : BasePool := (.node gPool1p29_pool29Part0340
    gPool1p29_pool29Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0343 : BasePool := (.leaf ⟨((-2011, -700, 4352), (1852,
    -4475, 136), (4000, 1720, 2125)), 1, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0344 : BasePool := (.leaf ⟨((2963,
    3280, -1984), (-1360, -1445, -4420), (-3584, 3260, 37)), 3, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0345 : BasePool := (.node gPool1p29_pool29Part0343
    gPool1p29_pool29Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0346 : BasePool := (.node gPool1p29_pool29Part0342
    gPool1p29_pool29Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0347 : BasePool := (.node gPool1p29_pool29Part0339
    gPool1p29_pool29Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0348 : BasePool := (.node gPool1p29_pool29Part0332
    gPool1p29_pool29Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0349 : BasePool := (.leaf ⟨((805, 4220, 2240), (-3836,
    1925,
    -2248), (-2848, -1400, 3661)), 4, 2,
    6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0350 : BasePool := (.leaf ⟨((-4195, 1060, 2180), (-1340,
    -4645, -320), (2020, -880, 4315)), 3, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0351 : BasePool := (.node gPool1p29_pool29Part0349
    gPool1p29_pool29Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0352 : BasePool := (.leaf ⟨((-4645, 640, 1220), (1360,
    1445,
    4420), (220, 4580, -1565)), 3, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0353 : BasePool := (.leaf ⟨((-35, 4580, 1580), (-4220,
    -805,
    2240), (2380, -1360, 3995)), 4, 0, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0354 : BasePool := (.node gPool1p29_pool29Part0352
    gPool1p29_pool29Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0355 : BasePool := (.node gPool1p29_pool29Part0351
    gPool1p29_pool29Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0356 : BasePool := (.leaf ⟨((-605, 4580, -1460), (-4436,
    35,
    1948), (1852, 1580, 4189)), 3, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0357 : BasePool := (.leaf ⟨((-901, 4420, 1768), (4732,
    635,
    824), (520, 1880, -4435)), 4, 3, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0358 : BasePool := (.node gPool1p29_pool29Part0356
    gPool1p29_pool29Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0359 : BasePool := (.leaf ⟨((-1445, -2236, -4048), (4420,
    -1915, -520), (-1360, -3848, 2611)), 4, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0360 : BasePool := (.leaf ⟨((4465, -1330, 1330), (266,
    -2945, -3838), (1862, 3610, -2641)), 3, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0361 : BasePool := (.node gPool1p29_pool29Part0359
    gPool1p29_pool29Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0362 : BasePool := (.node gPool1p29_pool29Part0358
    gPool1p29_pool29Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0363 : BasePool := (.node gPool1p29_pool29Part0355
    gPool1p29_pool29Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0364 : BasePool := (.leaf ⟨((-3077, -136, 3740), (3400,
    -2125, 2720), (1564, 4352, 1445)),
    4, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0365 : BasePool := (.leaf ⟨((741, -4788, 0), (4788, 741,
    0),
    (0, 0, 4845)), 0, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0366 : BasePool := (.node gPool1p29_pool29Part0364
    gPool1p29_pool29Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0367 : BasePool := (.leaf ⟨((2641, 1330, 3838), (1862,
    -4465, 266), (3610, 1330, -2945)), 1, 2, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0368 : BasePool := (.leaf ⟨((-3355, 2380, -2560), (-3220,
    -3485, 980), (-1360, 2380, 3995)), 3, 0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0369 : BasePool := (.node gPool1p29_pool29Part0367
    gPool1p29_pool29Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0370 : BasePool := (.node gPool1p29_pool29Part0366
    gPool1p29_pool29Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0371 : BasePool := (.leaf ⟨((-4205, -2320, 640), (-2320,
    3565, -2320), (640, -2320, -4205)), 3, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0372 : BasePool := (.leaf ⟨((2275, 4220, -700), (-4100,
    1925, -1720), (-1220, 1400, 4475)), 4, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0373 : BasePool := (.node gPool1p29_pool29Part0371
    gPool1p29_pool29Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0374 : BasePool := (.leaf ⟨((2995, 3080, -2240), (-3080,
    3635, 880), (2240, 880, 4205)), 3, 0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0375 : BasePool := (.leaf ⟨((1955, -3860, 2180), (340,
    -2245, -4280), (4420, 1880, -635)), 3, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0376 : BasePool := (.node gPool1p29_pool29Part0374
    gPool1p29_pool29Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0377 : BasePool := (.node gPool1p29_pool29Part0373
    gPool1p29_pool29Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0378 : BasePool := (.node gPool1p29_pool29Part0370
    gPool1p29_pool29Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0379 : BasePool := (.node gPool1p29_pool29Part0363
    gPool1p29_pool29Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0380 : BasePool := (.node gPool1p29_pool29Part0348
    gPool1p29_pool29Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0381 : BasePool := (.node gPool1p29_pool29Part0317
    gPool1p29_pool29Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0382 : BasePool := (.leaf ⟨((-3105, 1530, -3390), (1122,
    -3825, -2754),
    (-3546, -2550, 2097)), 0, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0383 : BasePool := (.leaf ⟨((-1377, -2790, 3714), (-4386,
    -495, -1998),
    (1530, -3930, -2385)), 0, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0384 : BasePool := (.node gPool1p29_pool29Part0382
    gPool1p29_pool29Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0385 : BasePool := (.leaf ⟨((849, 1530, 4518), (4770,
    -255,
    -810),
    (-18, 4590, -1551)), 0, 3, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0386 : BasePool := (.leaf ⟨((1445, 1360, -4420), (-4048,
    2611, -520), (2236,
    3848, 1915)), 3, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0387 : BasePool := (.node gPool1p29_pool29Part0385
    gPool1p29_pool29Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0388 : BasePool := (.node gPool1p29_pool29Part0384
    gPool1p29_pool29Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0389 : BasePool := (.leaf ⟨((-805, -4580, -1360), (-4324,
    1285,
    -1768), (2032, 920, -4301)), 3, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0390 : BasePool := (.leaf ⟨((485, -80, 4820), (4816,
    -205,
    -488),
    (212, 4840, 59)), 3, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0391 : BasePool := (.node gPool1p29_pool29Part0389
    gPool1p29_pool29Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0392 : BasePool := (.leaf ⟨((851, -4232, 2200), (-2840,
    -2245, -3220),
    (3832, -724, -2875)), 4, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0393 : BasePool := (.leaf ⟨((-3421, -3428, -140), (3020,
    -2915, -2420),
    (1628, -1796, 4195)), 4, 1, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0394 : BasePool := (.node gPool1p29_pool29Part0392
    gPool1p29_pool29Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0395 : BasePool := (.node gPool1p29_pool29Part0391
    gPool1p29_pool29Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0396 : BasePool := (.node gPool1p29_pool29Part0388
    gPool1p29_pool29Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0397 : BasePool := (.leaf ⟨((59, -4820, -488),
    (-212, 485, -4816), (4840, 80, -205)), 4, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0398 : BasePool := (.leaf ⟨((-1427, 3920, -2464), (-3920,
    -2395, -1540), (-2464, 1540, 3877)), 4, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0399 : BasePool := (.node gPool1p29_pool29Part0397
    gPool1p29_pool29Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0400 : BasePool := (.leaf ⟨((4165, 2444, 392), (2380,
    -4165, 680), (680, -392, -4781)), 4, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0401 : BasePool := (.leaf ⟨((3805, 2972, 404), (-340,
    -221,
    4828), (2980, -3820, 35)), 4, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0402 : BasePool := (.node gPool1p29_pool29Part0400
    gPool1p29_pool29Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0403 : BasePool := (.node gPool1p29_pool29Part0399
    gPool1p29_pool29Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0404 : BasePool := (.leaf ⟨((-4315, -880, -2020), (1936,
    -3635, -2552), (-1052, -3080, 3589)), 1, 2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0405 : BasePool := (.leaf ⟨((-1427, -3920, 2464), (3920,
    -2395, -1540), (2464, 1540, 3877)), 1, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0406 : BasePool := (.node gPool1p29_pool29Part0404
    gPool1p29_pool29Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0407 : BasePool := (.leaf ⟨((1285, 4520, -1180), (4216,
    -595, 2312), (2012, -1640, -4091)), 4, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0408 : BasePool := (.leaf ⟨((1309, -2380, 4012), (-1988,
    3485,
    2716), (-4220, -2380, -35)), 3, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0409 : BasePool := (.node gPool1p29_pool29Part0407
    gPool1p29_pool29Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0410 : BasePool := (.node gPool1p29_pool29Part0406
    gPool1p29_pool29Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0411 : BasePool := (.node gPool1p29_pool29Part0403
    gPool1p29_pool29Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0412 : BasePool := (.node gPool1p29_pool29Part0396
    gPool1p29_pool29Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0413 : BasePool := (.leaf ⟨((-2125,
    -2720, -3400), (3904, 485, -2828), (1928, -3980, 1979)), 3, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0414 : BasePool := (.leaf ⟨((4709, 340,
    -1088), (-212, 4805, 584), (1120, -520, 4685)), 4, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0415 : BasePool := (.node gPool1p29_pool29Part0413
    gPool1p29_pool29Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0416 : BasePool := (.leaf ⟨((-95, 3230,
    -3610), (-950, -3553, -3154), (-4750, 646, 703)), 4, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0417 : BasePool := (.leaf ⟨((1713, 1530, 4266),
    (2034, -4335, 738), (4050, 1530, -2175)), 0, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0418 : BasePool := (.node gPool1p29_pool29Part0416
    gPool1p29_pool29Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0419 : BasePool := (.node gPool1p29_pool29Part0415
    gPool1p29_pool29Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0420 : BasePool := (.leaf ⟨((-1885, 4420,
    620), (-4396, -1955, 572), (772, -340, 4771)), 3, 2, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0421 : BasePool := (.leaf ⟨((635, 4420, -1880),
    (2116, 1445, 4112), (4312, -1360, -1741)), 4, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0422 : BasePool := (.node gPool1p29_pool29Part0420
    gPool1p29_pool29Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0423 : BasePool := (.leaf ⟨((2945, 3838, -266),
    (3610, -2641, 1862), (1330, -1330, -4465)), 4, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0424 : BasePool := (.leaf ⟨((1955, 340, 4420), (340,
    4805, -520), (-4420, 520, 1915)), 4, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0425 : BasePool := (.node gPool1p29_pool29Part0423
    gPool1p29_pool29Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0426 : BasePool := (.node gPool1p29_pool29Part0422
    gPool1p29_pool29Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0427 : BasePool := (.node gPool1p29_pool29Part0419
    gPool1p29_pool29Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0428 : BasePool := (.leaf ⟨((355, 2740,
    -3980), (340, -3995, -2720), (-4820, -80, -485)), 1, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0429 : BasePool := (.leaf ⟨((-1071, -3978,
    2550), (-3522, -1071, -3150), (3150, -2550, -2655)), 0, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0430 : BasePool := (.node gPool1p29_pool29Part0428
    gPool1p29_pool29Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0431 : BasePool := (.leaf ⟨((3969,
    2142, -1770), (2742, -3519, 1890), (-450, -2550, -4095)), 0, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0432 : BasePool := (.leaf ⟨((-1935,
    -4386, 702), (1530, -1377, -4386), (4170, -1530, 1935)), 0, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0433 : BasePool := (.node gPool1p29_pool29Part0431
    gPool1p29_pool29Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0434 : BasePool := (.node gPool1p29_pool29Part0430
    gPool1p29_pool29Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0435 : BasePool := (.leaf ⟨((2655, -3930, -990), (4050,
    2529, 822), (-150, -1278, 4671)), 0, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0436 : BasePool := (.leaf ⟨((4315,
    -2180, -320), (1916, 3365, 2912), (-1088, -2720, 3859)), 1, 3, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0437 : BasePool := (.node gPool1p29_pool29Part0435
    gPool1p29_pool29Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0438 : BasePool := (.leaf ⟨((3043, -2924, 2380), (3524,
    3293, -460), (-1340, 2020, 4195)), 1, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0439 : BasePool := (.leaf ⟨((-4435, 824, -1768), (1880,
    635,
    -4420), (-520, -4732, -901)), 1, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0440 : BasePool := (.node gPool1p29_pool29Part0438
    gPool1p29_pool29Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0441 : BasePool := (.node gPool1p29_pool29Part0437
    gPool1p29_pool29Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0442 : BasePool := (.node gPool1p29_pool29Part0434
    gPool1p29_pool29Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0443 : BasePool := (.node gPool1p29_pool29Part0427
    gPool1p29_pool29Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0444 : BasePool := (.node gPool1p29_pool29Part0412
    gPool1p29_pool29Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0445 : BasePool := (.leaf ⟨((1955, -340, -4420), (4060,
    2077, 1636), (1780, -4364,
    1123)), 1, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0446 : BasePool := (.leaf ⟨((3805, 340, 2980), (-1220,
    4573,
    1036), (-2740, -1564, 3677)),
    1, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0447 : BasePool := (.node gPool1p29_pool29Part0445
    gPool1p29_pool29Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0448 : BasePool := (.leaf ⟨((-3875, 2452, 1564), (-2300,
    -989, -4148), (-1780, -4060,
    1955)), 1, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0449 : BasePool := (.leaf ⟨((-2915, -3820, -620), (3868,
    -2851, -620), (124, -868, 4765)),
    3, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0450 : BasePool := (.node gPool1p29_pool29Part0448
    gPool1p29_pool29Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0451 : BasePool := (.node gPool1p29_pool29Part0447
    gPool1p29_pool29Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0452 : BasePool := (.leaf ⟨((3635, 880, 3080), (2992,
    731,
    -3740), (-1144, 4708,
    5)), 3, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0453 : BasePool := (.leaf ⟨((-3131, 3500, 1192), (-3692,
    -2875, -1256), (-200, -1720, 4525)),
    3, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0454 : BasePool := (.node gPool1p29_pool29Part0452
    gPool1p29_pool29Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0455 : BasePool := (.leaf ⟨((1915, 1220, -4280), (1796,
    -4475, -472), (-4072, -1400,
    -2221)), 3, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0456 : BasePool := (.leaf ⟨((-221, -340, 4828), (-2972,
    -3805, -404), (3820, -2980, -35)),
    3, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0457 : BasePool := (.node gPool1p29_pool29Part0455
    gPool1p29_pool29Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0458 : BasePool := (.node gPool1p29_pool29Part0454
    gPool1p29_pool29Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0459 : BasePool := (.node gPool1p29_pool29Part0451
    gPool1p29_pool29Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0460 : BasePool := (.leaf ⟨((389, 3160, -3652), (2552,
    -3245, -2536),
    (-4100, -1720, -1925)), 3, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0461 : BasePool := (.leaf ⟨((4403, -1496, 1360), (-1496,
    -4603, -220),
    (1360, -220, -4645)), 4, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0462 : BasePool := (.node gPool1p29_pool29Part0460
    gPool1p29_pool29Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0463 : BasePool := (.leaf ⟨((-1883, -1660, -4144), (4220,
    805,
    -2240), (1456, -4480, 1133)), 4, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0464 : BasePool := (.leaf ⟨((805, 3332, -3424), (-1660,
    3451, 2968),
    (4480, 680, 1715)), 4, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0465 : BasePool := (.node gPool1p29_pool29Part0463
    gPool1p29_pool29Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0466 : BasePool := (.node gPool1p29_pool29Part0462
    gPool1p29_pool29Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0467 : BasePool := (.leaf ⟨((-2765, -3544, 1808), (3880,
    -1915,
    2180), (-880, 2692, 3931)), 4, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0468 : BasePool := (.leaf ⟨((1955, 340, 4420), (-4060,
    2077,
    1636),
    (-1780, -4364, 1123)), 4, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0469 : BasePool := (.node gPool1p29_pool29Part0467
    gPool1p29_pool29Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0470 : BasePool := (.leaf ⟨((-3245, -2536, 2552), (-1720,
    -1925,
    -4100), (3160, -3652, 389)), 4, 5, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0471 : BasePool := (.leaf ⟨((-2075, 4364, -352), (-1780,
    -485, 4480),
    (4000, 2048, 1811)), 4, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0472 : BasePool := (.node gPool1p29_pool29Part0470
    gPool1p29_pool29Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0473 : BasePool := (.node gPool1p29_pool29Part0469
    gPool1p29_pool29Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0474 : BasePool := (.node gPool1p29_pool29Part0466
    gPool1p29_pool29Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0475 : BasePool := (.node gPool1p29_pool29Part0459
    gPool1p29_pool29Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0476 : BasePool := (.leaf ⟨((-1445, 4352,
    -1564), (-2720, -2125, -3400), (-3740, -136, 3077)), 4, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0477 : BasePool := (.leaf ⟨((-1445, 4540, 880),
    (3740, 605, 3020), (2720, 1580, -3685)), 1, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0478 : BasePool := (.node gPool1p29_pool29Part0476
    gPool1p29_pool29Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0479 : BasePool := (.leaf ⟨((-3485, 980, 3220),
    (2380, 3995, 1360), (-2380, 2560, -3355)), 3, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0480 : BasePool := (.leaf ⟨((-3365, -1180, -3280),
    (-2180, -2845, 3260), (-2720, 3740, 1445)), 4, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0481 : BasePool := (.node gPool1p29_pool29Part0479
    gPool1p29_pool29Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0482 : BasePool := (.node gPool1p29_pool29Part0478
    gPool1p29_pool29Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0483 : BasePool := (.leaf ⟨((-4239,
    1998, -1230), (2202, 2511, -3510), (-810, -3630, -3105)), 0, 1, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0484 : BasePool := (.leaf ⟨((-1307,
    -224, 4660), (-3776, 2893, -920), (-2740, -3880, -955)), 1, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0485 : BasePool := (.node gPool1p29_pool29Part0483
    gPool1p29_pool29Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0486 : BasePool := (.leaf ⟨((-1075, 4720, 200), (-1264,
    -485, 4652), (4552, 980, 1339)), 3, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0487 : BasePool := (.leaf ⟨((955,
    4280, 2060), (3880, -1915, 2180), (2740, 1220, -3805)), 4, 0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0488 : BasePool := (.node gPool1p29_pool29Part0486
    gPool1p29_pool29Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0489 : BasePool := (.node gPool1p29_pool29Part0485
    gPool1p29_pool29Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0490 : BasePool := (.node gPool1p29_pool29Part0482
    gPool1p29_pool29Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0491 : BasePool := (.leaf ⟨((-2765, 3544, -1808), (-3880,
    -1915, 2180), (880, 2692, 3931)), 1, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0492 : BasePool := (.leaf ⟨((-221, 340, -4828), (4420,
    -1955, -340), (-1972, -4420, -221)), 2, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0493 : BasePool := (.node gPool1p29_pool29Part0491
    gPool1p29_pool29Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0494 : BasePool := (.leaf ⟨((2945, -266, -3838), (1330,
    -4465, 1330), (-3610, -1862, -2641)), 3, 5, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0495 : BasePool := (.leaf ⟨((-1885, -2020, 3980), (-4420,
    1445, -1360), (-620, -4160, -2405)), 1, 0, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0496 : BasePool := (.node gPool1p29_pool29Part0494
    gPool1p29_pool29Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0497 : BasePool := (.node gPool1p29_pool29Part0493
    gPool1p29_pool29Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0498 : BasePool := (.leaf ⟨((-1075, 4400, 1720), (4720,
    1075, 200), (-200, 1720, -4525)), 2, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0499 : BasePool := (.leaf ⟨((-205, 2840, -3920), (4760,
    -595, -680), (-880, -3880, -2765)), 2, 0, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0500 : BasePool := (.node gPool1p29_pool29Part0498
    gPool1p29_pool29Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0501 : BasePool := (.leaf ⟨((355, 2620, 4060), (4580,
    1115,
    -1120), (-1540, 3920, -2395)), 1, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0502 : BasePool := (.leaf ⟨((2275, 1220, 4100), (700,
    4475,
    -1720), (-4220, 1400, 1925)), 4, 0, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0503 : BasePool := (.node gPool1p29_pool29Part0501
    gPool1p29_pool29Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0504 : BasePool := (.node gPool1p29_pool29Part0500
    gPool1p29_pool29Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0505 : BasePool := (.node gPool1p29_pool29Part0497
    gPool1p29_pool29Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0506 : BasePool := (.node gPool1p29_pool29Part0490
    gPool1p29_pool29Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0507 : BasePool := (.node gPool1p29_pool29Part0475
    gPool1p29_pool29Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0508 : BasePool := (.node gPool1p29_pool29Part0444
    gPool1p29_pool29Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0509 : BasePool := (.node gPool1p29_pool29Part0381
    gPool1p29_pool29Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p29_pool29Part0510 : BasePool := (.node gPool1p29_pool29Part0254
    gPool1p29_pool29Part0509)

/-- Generated certificate root. -/
noncomputable def pool29 : BasePool := gPool1p29_pool29Part0510

theorem pool29_ok : poolValid 17 19 dirs17 dirs19 pool29 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
