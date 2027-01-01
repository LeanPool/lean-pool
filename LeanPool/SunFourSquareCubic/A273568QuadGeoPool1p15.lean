/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p15 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool15` for the quad geo pool1p15 case. -/
noncomputable abbrev gPool1p15_pool15_part_0000 : BasePool := (.leaf ⟨((-1885, -620, 4420), (3980,
    -2405, 1360), (2020, 4160, 1445)), 4, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0001 : BasePool := (.leaf ⟨((4239, 2202, 810), (-1998,
    2511,
    3630), (1230, -3510, 3105)), 0, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0002 : BasePool := (.node gPool1p15_pool15_part_0000
    gPool1p15_pool15_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0003 : BasePool := (.leaf ⟨((1071, -1122, 4590), (-4122,
    2079,
    1470), (-2310, -4230, -495)), 0, 1, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0004 : BasePool := (.leaf ⟨((-1551, 990, 4482), (-4230,
    -2145,
    -990), (1782, -4230, 1551)), 0, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0005 : BasePool := (.node gPool1p15_pool15_part_0003
    gPool1p15_pool15_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0006 : BasePool := (.node gPool1p15_pool15_part_0002
    gPool1p15_pool15_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0007 : BasePool := (.leaf ⟨((2175, -2970, -3150),
    (2322, -2175, 3654), (-3654, -3150, 447)), 0, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0008 : BasePool := (.leaf ⟨((255, -1530, -4590), (-558,
    -4575, 1494), (-4806, 450, -417)), 0, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0009 : BasePool := (.node gPool1p15_pool15_part_0007
    gPool1p15_pool15_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0010 : BasePool := (.leaf ⟨((-3825, -306, -2958), (2550,
    -2817, -3006), (-1530, -3930, 2385)), 0, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0011 : BasePool := (.leaf ⟨((-945, -4062, 2466), (-630,
    -2385, -4170), (4710, -1134, -63)), 0, 6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0012 : BasePool := (.node gPool1p15_pool15_part_0010
    gPool1p15_pool15_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0013 : BasePool := (.node gPool1p15_pool15_part_0009
    gPool1p15_pool15_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0014 : BasePool := (.node gPool1p15_pool15_part_0006
    gPool1p15_pool15_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0015 : BasePool := (.leaf ⟨((945,
    -1770, 4410), (-3330, 2961, 1902), (-3390, -3402, -639)), 0, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0016 : BasePool := (.leaf ⟨((945, -2934,
    -3738), (3390, 3087, -1566), (3330, -2310, 2655)), 0, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0017 : BasePool := (.node gPool1p15_pool15_part_0015
    gPool1p15_pool15_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0018 : BasePool := (.leaf ⟨((581, -4492,
    -1720), (-4660, -955, 920), (-1192, 1544, -4435)), 1, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0019 : BasePool := (.leaf ⟨((1285, 1180, -4520),
    (2012, 4091, 1640), (4216, -2312, 595)), 1, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0020 : BasePool := (.node gPool1p15_pool15_part_0018
    gPool1p15_pool15_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0021 : BasePool := (.node gPool1p15_pool15_part_0017
    gPool1p15_pool15_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0022 : BasePool := (.leaf ⟨((-1955,
    -3740, 2380), (340, 2467, 4156), (-4420, 1844, -733)), 1, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0023 : BasePool := (.leaf ⟨((4645, -68,
    -1376), (1340, -901, 4568), (-320, -4760, -845)), 1, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0024 : BasePool := (.node gPool1p15_pool15_part_0022
    gPool1p15_pool15_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0025 : BasePool := (.leaf ⟨((3485, -2380,
    2380), (2716, -35, -4012), (1988, 4220, 1309)), 2, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0026 : BasePool := (.leaf ⟨((-1363, -1960, 4216),
    (4280, -2245, 340), (1816, 3820, 2363)), 2, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0027 : BasePool := (.node gPool1p15_pool15_part_0025
    gPool1p15_pool15_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0028 : BasePool := (.node gPool1p15_pool15_part_0024
    gPool1p15_pool15_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0029 : BasePool := (.node gPool1p15_pool15_part_0021
    gPool1p15_pool15_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0030 : BasePool := (.node gPool1p15_pool15_part_0014
    gPool1p15_pool15_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0031 : BasePool := (.leaf ⟨((4435, -1880, -520), (-824,
    -635, -4732), (1768, 4420, -901)), 2, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0032 : BasePool := (.leaf ⟨((-3859, 1888, -2240), (2720,
    3685, -1580), (1088, -2516, -3995)), 4, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0033 : BasePool := (.node gPool1p15_pool15_part_0031
    gPool1p15_pool15_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0034 : BasePool := (.leaf ⟨((-3461, 2840, -1852), (2152,
    -205, -4336), (-2620, -3920, -1115)), 4, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0035 : BasePool := (.leaf ⟨((-355, -4580, 1540), (-4820,
    227, -436), (340, -1564, -4573)), 4, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0036 : BasePool := (.node gPool1p15_pool15_part_0034
    gPool1p15_pool15_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0037 : BasePool := (.node gPool1p15_pool15_part_0033
    gPool1p15_pool15_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0038 : BasePool := (.leaf ⟨((1615, 646, -4522), (-3230,
    3553, -646), (3230, 3230, 1615)), 2, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0039 : BasePool := (.leaf ⟨((-3355, 3440, 620), (-1760,
    -2405, 3820), (3020, 2420, 2915)), 1, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0040 : BasePool := (.node gPool1p15_pool15_part_0038
    gPool1p15_pool15_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0041 : BasePool := (.leaf ⟨((-3375, 3402, -714), (-1470,
    -495, 4590), (3150, 3414, 1377)), 0, 5, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0042 : BasePool := (.leaf ⟨((-255, -558, 4806), (1530,
    -4575, -450), (4590, 1494, 417)), 0, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0043 : BasePool := (.node gPool1p15_pool15_part_0041
    gPool1p15_pool15_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0044 : BasePool := (.node gPool1p15_pool15_part_0040
    gPool1p15_pool15_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0045 : BasePool := (.node gPool1p15_pool15_part_0037
    gPool1p15_pool15_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0046 : BasePool := (.leaf ⟨((2203, 1804, -3920), (-2804,
    -2747, -2840), (-3280, 3560, -205)), 1, 1, 16,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0047 : BasePool := (.leaf ⟨((-955, 920, 4660), (1544,
    -4435,
    1192), (4492, 1720, 581)), 2, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0048 : BasePool := (.node gPool1p15_pool15_part_0046
    gPool1p15_pool15_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0049 : BasePool := (.leaf ⟨((1445, -1360, -4420), (-2720,
    -3995, 340), (-3740, 2380, -1955)), 1, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0050 : BasePool := (.leaf ⟨((-1955, 2380, -3740), (-3740,
    1309, 2788), (2380, 4012, 1309)), 1, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0051 : BasePool := (.node gPool1p15_pool15_part_0049
    gPool1p15_pool15_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0052 : BasePool := (.node gPool1p15_pool15_part_0048
    gPool1p15_pool15_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0053 : BasePool := (.leaf ⟨((-1445, 2720, 3740), (-2720,
    2669, -2992), (-3740, -2992, 731)), 4, 6,
    0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0054 : BasePool := (.leaf ⟨((4497, -1530, -954), (-1746,
    -4335, -1278), (-450, 1530, -4575)), 0, 2, 2,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0055 : BasePool := (.node gPool1p15_pool15_part_0053
    gPool1p15_pool15_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0056 : BasePool := (.leaf ⟨((-2527, 3914, 1330), (2014,
    2527, -3610), (-3610, -1330, -2945)), 2, 1,
    5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0057 : BasePool := (.leaf ⟨((-1551, 810, -4518), (4590,
    255,
    -1530), (-18, -4770, -849)), 0, 2, 10,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0058 : BasePool := (.node gPool1p15_pool15_part_0056
    gPool1p15_pool15_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0059 : BasePool := (.node gPool1p15_pool15_part_0055
    gPool1p15_pool15_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0060 : BasePool := (.node gPool1p15_pool15_part_0052
    gPool1p15_pool15_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0061 : BasePool := (.node gPool1p15_pool15_part_0045
    gPool1p15_pool15_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0062 : BasePool := (.node gPool1p15_pool15_part_0030
    gPool1p15_pool15_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0063 : BasePool := (.leaf ⟨((-3519, -690, 3258), (1530,
    -4545, 690),
    (2958, 1530, 3519)), 0, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0064 : BasePool := (.leaf ⟨((2405, -3820, 1760), (-2420,
    -2915, -3020),
    (3440, 620, -3355)), 1, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0065 : BasePool := (.node gPool1p15_pool15_part_0063
    gPool1p15_pool15_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0066 : BasePool := (.leaf ⟨((-2075, -2900, -3280), (1780,
    -3875,
    2300), (-4000, -220, 2725)), 2, 0, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0067 : BasePool := (.leaf ⟨((2555, -3620, -1960), (2980,
    35,
    3820),
    (-2840, -3220, 2245)), 3, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0068 : BasePool := (.node gPool1p15_pool15_part_0066
    gPool1p15_pool15_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0069 : BasePool := (.node gPool1p15_pool15_part_0065
    gPool1p15_pool15_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0070 : BasePool := (.leaf ⟨((3201, -3150, 1818), (630,
    -1905, -4410), (3582, 3150, -849)), 0, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0071 : BasePool := (.leaf ⟨((495, -4590, -1470), (4770,
    255,
    810), (-690, -1530, 4545)), 0, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0072 : BasePool := (.node gPool1p15_pool15_part_0070
    gPool1p15_pool15_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0073 : BasePool := (.leaf ⟨((1445, -1360, -4420), (-640,
    -4645,
    1220), (-4580, 220, -1565)), 1, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0074 : BasePool := (.leaf ⟨((1955, -340, -4420), (-3860,
    2245, -1880),
    (2180, 4280, 635)), 1, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0075 : BasePool := (.node gPool1p15_pool15_part_0073
    gPool1p15_pool15_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0076 : BasePool := (.node gPool1p15_pool15_part_0072
    gPool1p15_pool15_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0077 : BasePool := (.node gPool1p15_pool15_part_0069
    gPool1p15_pool15_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0078 : BasePool := (.leaf ⟨((-3155, 520, 3640), (-520,
    4685, -1120), (-3640, -1120, -2995)), 1, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0079 : BasePool := (.leaf ⟨((3875, 2900, -220), (1780,
    -2075, 4000), (2300, -3280, -2725)), 1, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0080 : BasePool := (.node gPool1p15_pool15_part_0078
    gPool1p15_pool15_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0081 : BasePool := (.leaf ⟨((-3995, 2380, -1360),
    (-1580, -35, 4580), (2240, 4220, 805)), 2, 0, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0082 : BasePool := (.leaf ⟨((4165, -2380, -680), (1780,
    1955, 4060), (-1720, -3740, 2555)), 3, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0083 : BasePool := (.node gPool1p15_pool15_part_0081
    gPool1p15_pool15_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0084 : BasePool := (.node gPool1p15_pool15_part_0080
    gPool1p15_pool15_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0085 : BasePool := (.leaf ⟨((-2845, -3740,
    -1180), (3260, -1445, -3280), (2180, -2720, 3365)), 3, 0, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0086 : BasePool := (.leaf ⟨((2961, -3402,
    -1770), (1902, -639, 4410), (-3330, -3390, 945)), 0, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0087 : BasePool := (.node gPool1p15_pool15_part_0085
    gPool1p15_pool15_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0088 : BasePool := (.leaf ⟨((3105, 3714,
    198), (810, -927, 4686), (3630, -2970, -1215)), 0, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0089 : BasePool := (.leaf ⟨((-2765, -2576, -3032),
    (-3920, 2395, 1540), (680, 3332, -3451)), 1, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0090 : BasePool := (.node gPool1p15_pool15_part_0088
    gPool1p15_pool15_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0091 : BasePool := (.node gPool1p15_pool15_part_0087
    gPool1p15_pool15_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0092 : BasePool := (.node gPool1p15_pool15_part_0084
    gPool1p15_pool15_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0093 : BasePool := (.node gPool1p15_pool15_part_0077
    gPool1p15_pool15_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0094 : BasePool := (.leaf ⟨((-355, -340, -4820), (4828,
    -221, -340), (-196, -4828, 355)), 2, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0095 : BasePool := (.leaf ⟨((4165,
    -680, -2380), (-2248, -2989, -3080), (-1036, 3752, -2885)), 2, 1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0096 : BasePool := (.node gPool1p15_pool15_part_0094
    gPool1p15_pool15_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0097 : BasePool := (.leaf ⟨((2555, 2840, 2980), (4072,
    -1229, -2320), (-604, 3728, -3035)), 2, 1, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0098 : BasePool := (.leaf ⟨((-4403, 496, -1960), (1904,
    2597, -3620), (680, -4060, -2555)), 2, 1, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0099 : BasePool := (.node gPool1p15_pool15_part_0097
    gPool1p15_pool15_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0100 : BasePool := (.node gPool1p15_pool15_part_0096
    gPool1p15_pool15_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0101 : BasePool := (.leaf ⟨((3995, -2380, 1360), (2636,
    3995, -752), (-752, 1360, 4589)), 2, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0102 : BasePool := (.leaf ⟨((4205, 640, -2320), (1472,
    -4379, 1460), (-1904, -1972, -3995)), 3, 1, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0103 : BasePool := (.node gPool1p15_pool15_part_0101
    gPool1p15_pool15_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0104 : BasePool := (.leaf ⟨((-4771, -620, 572), (-772,
    1885,
    -4396), (340, -4420, -1955)), 3, 2, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0105 : BasePool := (.leaf ⟨((1715, -320, 4520), (2144,
    4315,
    -508), (-3992, 2180, 1669)), 3, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0106 : BasePool := (.node gPool1p15_pool15_part_0104
    gPool1p15_pool15_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0107 : BasePool := (.node gPool1p15_pool15_part_0103
    gPool1p15_pool15_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0108 : BasePool := (.node gPool1p15_pool15_part_0100
    gPool1p15_pool15_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0109 : BasePool := (.leaf ⟨((-1379, 4580, -772), (-3628,
    -1565, -2804), (-2900, -220,
    3875)), 4, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0110 : BasePool := (.leaf ⟨((3805, 2924, 668), (-2180,
    1955,
    3860), (2060, -3332, 2851)),
    4, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0111 : BasePool := (.node gPool1p15_pool15_part_0109
    gPool1p15_pool15_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0112 : BasePool := (.leaf ⟨((3155, -2600, -2600), (-520,
    -3707, 3076), (-3640, -1724,
    -2693)), 4, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0113 : BasePool := (.leaf ⟨((2945, 1102, -3686), (-2090,
    -3439, -2698), (-3230, 3230,
    -1615)), 4, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0114 : BasePool := (.node gPool1p15_pool15_part_0112
    gPool1p15_pool15_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0115 : BasePool := (.node gPool1p15_pool15_part_0111
    gPool1p15_pool15_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0116 : BasePool := (.leaf ⟨((-4575, 1530, 450), (1530,
    3825,
    2550), (450,
    2550, -4095)), 0, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0117 : BasePool := (.leaf ⟨((-2415, 2970, -2970), (-2970,
    1215, 3630), (2970, 3630,
    1215)), 0, 0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0118 : BasePool := (.node gPool1p15_pool15_part_0116
    gPool1p15_pool15_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0119 : BasePool := (.leaf ⟨((605, 4540, -1580), (3740,
    -1445, -2720), (-3020, -880,
    -3685)), 4, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0120 : BasePool := (.leaf ⟨((495, -3402, -3414), (1470,
    3375, -3150), (4590, -714, 1377)),
    0, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0121 : BasePool := (.node gPool1p15_pool15_part_0119
    gPool1p15_pool15_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0122 : BasePool := (.node gPool1p15_pool15_part_0118
    gPool1p15_pool15_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0123 : BasePool := (.node gPool1p15_pool15_part_0115
    gPool1p15_pool15_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0124 : BasePool := (.node gPool1p15_pool15_part_0108
    gPool1p15_pool15_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0125 : BasePool := (.node gPool1p15_pool15_part_0093
    gPool1p15_pool15_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0126 : BasePool := (.node gPool1p15_pool15_part_0062
    gPool1p15_pool15_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0127 : BasePool := (.leaf ⟨((-1379, -772, -4580),
    (-2900, 3875, 220), (3628, 2804, -1565)), 3, 1, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0128 : BasePool := (.leaf ⟨((-605, 1580, -4540), (1180,
    -4387, -1684), (-4660, -1316, 163)), 4, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0129 : BasePool := (.node gPool1p15_pool15_part_0127
    gPool1p15_pool15_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0130 : BasePool := (.leaf ⟨((1445, 1360, 4420), (-3280,
    -2963, 1984), (3260, -3584, 37)), 4, 6, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0131 : BasePool := (.leaf ⟨((-4165, 1972, -1496), (-2420,
    -2629,
    3272), (520, 3560, 3245)), 4, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0132 : BasePool := (.node gPool1p15_pool15_part_0130
    gPool1p15_pool15_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0133 : BasePool := (.node gPool1p15_pool15_part_0129
    gPool1p15_pool15_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0134 : BasePool := (.leaf ⟨((4165, 680, 2380), (680,
    4165, -2380), (-2380, 2380, 3485)), 3, 0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0135 : BasePool := (.leaf ⟨((-1445, 1564, -4352), (3740,
    3077,
    -136), (2720, -3400, -2125)), 1, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0136 : BasePool := (.node gPool1p15_pool15_part_0134
    gPool1p15_pool15_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0137 : BasePool := (.leaf ⟨((3043, 2924, 2380), (-3740,
    1955,
    2380), (476, -3332, 3485)), 3, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0138 : BasePool := (.leaf ⟨((-2363, 3880, -1684), (-3400,
    -595, 3400),
    (2516, 2840, 3013)), 2, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0139 : BasePool := (.node gPool1p15_pool15_part_0137
    gPool1p15_pool15_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0140 : BasePool := (.node gPool1p15_pool15_part_0136
    gPool1p15_pool15_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0141 : BasePool := (.node gPool1p15_pool15_part_0133
    gPool1p15_pool15_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0142 : BasePool := (.leaf ⟨((-2011, -3248, -2980),
    (2320, -3565, 2320), (-3748, -464, 3035)), 3, 1, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0143 : BasePool := (.leaf ⟨((-2021, 4400, 172), (-2672,
    -1075, -3896), (-3500, -1720, 2875)), 3, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0144 : BasePool := (.node gPool1p15_pool15_part_0142
    gPool1p15_pool15_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0145 : BasePool := (.leaf ⟨((4305, -1890, 1170),
    (1170, 4095, 2310), (-1890, -1770, 4095)), 0, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0146 : BasePool := (.leaf ⟨((1757, -1300, -4324), (-3260,
    2845, -2180), (3124, 3700, 157)), 1, 2, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0147 : BasePool := (.node gPool1p15_pool15_part_0145
    gPool1p15_pool15_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0148 : BasePool := (.node gPool1p15_pool15_part_0144
    gPool1p15_pool15_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0149 : BasePool := (.leaf ⟨((-3043, -1340,
    -3524), (-2380, 4195, 460), (2924, 2020, -3293)), 4, 2, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0150 : BasePool := (.leaf ⟨((3553, -646, -3230),
    (2546, 3553, 2090), (2090, -3230, 2945)), 3, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0151 : BasePool := (.node gPool1p15_pool15_part_0149
    gPool1p15_pool15_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0152 : BasePool := (.leaf ⟨((-3825, 2550, -1530),
    (150, 2655, 4050), (2970, 3150, -2175)), 0, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0153 : BasePool := (.leaf ⟨((2817, 306, -3930), (-2550,
    3825, -1530), (3006, 2958, 2385)), 0, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0154 : BasePool := (.node gPool1p15_pool15_part_0152
    gPool1p15_pool15_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0155 : BasePool := (.node gPool1p15_pool15_part_0151
    gPool1p15_pool15_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0156 : BasePool := (.node gPool1p15_pool15_part_0148
    gPool1p15_pool15_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0157 : BasePool := (.node gPool1p15_pool15_part_0141
    gPool1p15_pool15_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0158 : BasePool := (.leaf ⟨((1075, 1264, -4552), (-4720,
    485, -980), (200, 4652, 1339)), 2, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0159 : BasePool := (.leaf ⟨((2461,
    4148, 460), (-3740, 1955, 2380), (1852, -1564, 4195)), 3, 1, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0160 : BasePool := (.node gPool1p15_pool15_part_0158
    gPool1p15_pool15_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0161 : BasePool := (.leaf ⟨((-2907,
    3876, 0), (-3420, -2565, 2280), (1824, 1368, 4275)), 0, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0162 : BasePool := (.leaf ⟨((-1071, 3978,
    2550), (4590, 255, 1530), (1122, 2754, -3825)), 0, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0163 : BasePool := (.node gPool1p15_pool15_part_0161
    gPool1p15_pool15_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0164 : BasePool := (.node gPool1p15_pool15_part_0160
    gPool1p15_pool15_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0165 : BasePool := (.leaf ⟨((2641,
    3838, 1330), (-3610, 2945, -1330), (-1862, -266, 4465)), 1, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0166 : BasePool := (.leaf ⟨((3743, 2774,
    -1330), (-2926, 3857, -190), (950, 950, 4655)), 1, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0167 : BasePool := (.node gPool1p15_pool15_part_0165
    gPool1p15_pool15_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0168 : BasePool := (.leaf ⟨((-2831, 3610,
    1558), (2242, -95, 4294), (3230, 3230, -1615)), 1, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0169 : BasePool := (.leaf ⟨((3857, -190, -2926),
    (950, 4655, 950), (2774, -1330, 3743)), 1, 3, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0170 : BasePool := (.node gPool1p15_pool15_part_0168
    gPool1p15_pool15_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0171 : BasePool := (.node gPool1p15_pool15_part_0167
    gPool1p15_pool15_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0172 : BasePool := (.node gPool1p15_pool15_part_0164
    gPool1p15_pool15_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0173 : BasePool := (.leaf ⟨((3825,
    2754, -1122), (-1530, 255, -4590), (-2550, 3978, 1071)), 0, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0174 : BasePool := (.leaf ⟨((1955, 4420,
    340), (4148, -1955, 1564), (1564, -340, -4573)), 4, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0175 : BasePool := (.node gPool1p15_pool15_part_0173
    gPool1p15_pool15_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0176 : BasePool := (.leaf ⟨((3485, 2380,
    2380), (3332, -1955, -2924), (-476, 3740, -3043)), 4, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0177 : BasePool := (.leaf ⟨((495, -2310, 4230),
    (3930, 2655, 990), (-2790, 3330, 2145)), 0, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0178 : BasePool := (.node gPool1p15_pool15_part_0176
    gPool1p15_pool15_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0179 : BasePool := (.node gPool1p15_pool15_part_0175
    gPool1p15_pool15_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0180 : BasePool := (.leaf ⟨((2655, 3930,
    990), (-2310, 495, 4230), (3330, -2790, 2145)), 0, 0, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0181 : BasePool := (.leaf ⟨((495, 2310, -4230),
    (-3930, 2655, 990), (2790, 3330, 2145)), 0, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0182 : BasePool := (.node gPool1p15_pool15_part_0180
    gPool1p15_pool15_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0183 : BasePool := (.leaf ⟨((2655, 990, -3930),
    (3330, 2145, 2790), (2310, -4230, 495)), 0, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0184 : BasePool := (.leaf ⟨((1309, 4012, 2380), (2788,
    1309, -3740), (-3740, 2380, -1955)), 1, 1, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0185 : BasePool := (.node gPool1p15_pool15_part_0183
    gPool1p15_pool15_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0186 : BasePool := (.node gPool1p15_pool15_part_0182
    gPool1p15_pool15_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0187 : BasePool := (.node gPool1p15_pool15_part_0179
    gPool1p15_pool15_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0188 : BasePool := (.node gPool1p15_pool15_part_0172
    gPool1p15_pool15_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0189 : BasePool := (.node gPool1p15_pool15_part_0157
    gPool1p15_pool15_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0190 : BasePool := (.leaf ⟨((2655, -3930, -990), (2310,
    495,
    4230), (-3330, -2790, 2145)), 0, 0, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0191 : BasePool := (.leaf ⟨((-1445, 4420, 1360), (-68,
    -1445, 4624), (4624, 1360, 493)), 1, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0192 : BasePool := (.node gPool1p15_pool15_part_0190
    gPool1p15_pool15_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0193 : BasePool := (.leaf ⟨((35, 4220, -2380), (-4580,
    805,
    1360), (1580, 2240, 3995)), 1, 0, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0194 : BasePool := (.leaf ⟨((-2245,
    -2840, 3220), (1960, 2555, 3620), (-3820, 2980, -35)), 4, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0195 : BasePool := (.node gPool1p15_pool15_part_0193
    gPool1p15_pool15_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0196 : BasePool := (.node gPool1p15_pool15_part_0192
    gPool1p15_pool15_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0197 : BasePool := (.leaf ⟨((-2405, 1760, -3820), (-3440,
    -3355, 620), (-2420, 3020, 2915)), 4, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0198 : BasePool := (.leaf ⟨((-485, 4820, 80), (3980, 355,
    2740), (2720, 340, -3995)), 4, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0199 : BasePool := (.node gPool1p15_pool15_part_0197
    gPool1p15_pool15_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0200 : BasePool := (.leaf ⟨((-4205, -2320, -640), (-2320,
    3565, 2320), (-640, 2320, -4205)), 4, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0201 : BasePool := (.leaf ⟨((4095, 2550, -450), (-2550,
    3825, -1530), (-450, 1530, 4575)), 0, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0202 : BasePool := (.node gPool1p15_pool15_part_0200
    gPool1p15_pool15_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0203 : BasePool := (.node gPool1p15_pool15_part_0199
    gPool1p15_pool15_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0204 : BasePool := (.node gPool1p15_pool15_part_0196
    gPool1p15_pool15_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0205 : BasePool := (.leaf ⟨((845, 1640, -4480), (-4760,
    595,
    -680), (320, 4520, 1715)), 1, 0, 5,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0206 : BasePool := (.leaf ⟨((355, -3980, 2740), (-4820,
    -485, -80), (340, -2720, -3995)), 1, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0207 : BasePool := (.node gPool1p15_pool15_part_0205
    gPool1p15_pool15_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0208 : BasePool := (.leaf ⟨((2555, -1960, 3620), (2840,
    -2245, -3220), (2980, 3820, -35)), 1, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0209 : BasePool := (.leaf ⟨((3155, 3560, 920), (3160,
    -3245,
    1720), (1880, -520, -4435)), 1, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0210 : BasePool := (.node gPool1p15_pool15_part_0208
    gPool1p15_pool15_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0211 : BasePool := (.node gPool1p15_pool15_part_0207
    gPool1p15_pool15_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0212 : BasePool := (.leaf ⟨((1955, 3860, 2180), (-340,
    -2245, 4280), (4420, -1880, -635)), 1, 0, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0213 : BasePool := (.leaf ⟨((-4205, -880, 2240), (880,
    3635,
    3080), (-2240, 3080, -2995)), 4, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0214 : BasePool := (.node gPool1p15_pool15_part_0212
    gPool1p15_pool15_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0215 : BasePool := (.leaf ⟨((845, -1640, 4480), (4760,
    595,
    -680), (-320, 4520, 1715)), 4, 0, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0216 : BasePool := (.leaf ⟨((-805, 4720, -740), (-4480,
    -485, 1780), (1660, 980, 4445)), 4, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0217 : BasePool := (.node gPool1p15_pool15_part_0215
    gPool1p15_pool15_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0218 : BasePool := (.node gPool1p15_pool15_part_0214
    gPool1p15_pool15_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0219 : BasePool := (.node gPool1p15_pool15_part_0211
    gPool1p15_pool15_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0220 : BasePool := (.node gPool1p15_pool15_part_0204
    gPool1p15_pool15_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0221 : BasePool := (.leaf ⟨((2915, 3020, 2420), (620,
    -3355,
    3440), (3820, -1760, -2405)),
    1, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0222 : BasePool := (.leaf ⟨((-2725, -4000, -220), (3280,
    -2075, -2900), (2300, -1780, 3875)), 1, 0,
    11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0223 : BasePool := (.node gPool1p15_pool15_part_0221
    gPool1p15_pool15_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0224 : BasePool := (.leaf ⟨((-5, 4840, 220), (4840, -5,
    220), (220, 220, -4835)), 1, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0225 : BasePool := (.leaf ⟨((1955, -2380, 3740), (2380,
    -2885, -3080), (3740, 3080, 5)), 1, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0226 : BasePool := (.node gPool1p15_pool15_part_0224
    gPool1p15_pool15_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0227 : BasePool := (.node gPool1p15_pool15_part_0223
    gPool1p15_pool15_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0228 : BasePool := (.leaf ⟨((-1955, -2380, 3740), (1780,
    -4165, -1720), (4060, 680, 2555)), 4, 0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0229 : BasePool := (.leaf ⟨((-635, 4420, -1880), (2180,
    1955, 3860), (4280, -340, -2245)), 1, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0230 : BasePool := (.node gPool1p15_pool15_part_0228
    gPool1p15_pool15_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0231 : BasePool := (.leaf ⟨((1445, 4580, -640), (4420,
    -1565, -1220), (-1360, -220, -4645)), 1, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0232 : BasePool := (.leaf ⟨((1445, -4580, 640), (-4420,
    -1565, -1220), (1360, -220, -4645)), 4, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0233 : BasePool := (.node gPool1p15_pool15_part_0231
    gPool1p15_pool15_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0234 : BasePool := (.node gPool1p15_pool15_part_0230
    gPool1p15_pool15_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0235 : BasePool := (.node gPool1p15_pool15_part_0227
    gPool1p15_pool15_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0236 : BasePool := (.leaf ⟨((-1955, -4060, -1780), (3740,
    -2555, 1720), (-2380, -680, 4165)), 4, 0,
    17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0237 : BasePool := (.leaf ⟨((1071, 3978, 2550), (4578,
    -1521, 450), (1170, 2310, -4095)), 0, 1, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0238 : BasePool := (.node gPool1p15_pool15_part_0236
    gPool1p15_pool15_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0239 : BasePool := (.leaf ⟨((-4671, -1278, -150), (-822,
    2529, 4050), (-990, 3930, -2655)), 0, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0240 : BasePool := (.leaf ⟨((-4335, -1530, 1530), (2034,
    -1713, 4050), (-738, 4266, 2175)), 0, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0241 : BasePool := (.node gPool1p15_pool15_part_0239
    gPool1p15_pool15_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0242 : BasePool := (.node gPool1p15_pool15_part_0238
    gPool1p15_pool15_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0243 : BasePool := (.leaf ⟨((-4335, -630, 2070), (306,
    -4767, -810), (2142, -594, 4305)), 0, 1, 18,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0244 : BasePool := (.leaf ⟨((1071, -3522, 3150), (-3978,
    1071, 2550), (-2550, -3150, -2655)), 0, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0245 : BasePool := (.node gPool1p15_pool15_part_0243
    gPool1p15_pool15_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0246 : BasePool := (.leaf ⟨((3519, 2742, 1890), (2142,
    -3969, 1770), (2550, -450, -4095)), 0, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0247 : BasePool := (.leaf ⟨((-4767, -810, -306), (594,
    -4305, 2142), (-630, 2070, 4335)), 0, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0248 : BasePool := (.node gPool1p15_pool15_part_0246
    gPool1p15_pool15_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0249 : BasePool := (.node gPool1p15_pool15_part_0245
    gPool1p15_pool15_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0250 : BasePool := (.node gPool1p15_pool15_part_0242
    gPool1p15_pool15_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0251 : BasePool := (.node gPool1p15_pool15_part_0235
    gPool1p15_pool15_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0252 : BasePool := (.node gPool1p15_pool15_part_0220
    gPool1p15_pool15_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0253 : BasePool := (.node gPool1p15_pool15_part_0189
    gPool1p15_pool15_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0254 : BasePool := (.node gPool1p15_pool15_part_0126
    gPool1p15_pool15_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0255 : BasePool := (.leaf ⟨((3969, 810, -2658), (-1470,
    4545,
    -810), (2358, 1470, 3969)), 0, 2, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0256 : BasePool := (.leaf ⟨((-3633, 3150, -594), (-1206,
    -2175, -4158),
    (-2970, -2970, 2415)), 0, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0257 : BasePool := (.node gPool1p15_pool15_part_0255
    gPool1p15_pool15_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0258 : BasePool := (.leaf ⟨((1071, -4710, 378), (-4590,
    -945, 1230),
    (-1122, -630, -4671)), 0, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0259 : BasePool := (.leaf ⟨((2961, -3330, 1902), (-1770,
    945, 4410),
    (-3402, -3390, -639)), 0, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0260 : BasePool := (.node gPool1p15_pool15_part_0258
    gPool1p15_pool15_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0261 : BasePool := (.node gPool1p15_pool15_part_0257
    gPool1p15_pool15_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0262 : BasePool := (.leaf ⟨((4257, 630, -2226), (-2226,
    2385, -3582), (630, 4170, 2385)), 0, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0263 : BasePool := (.leaf ⟨((-2175, -2970, 3150), (2322,
    2175,
    3654), (-3654, 3150, 447)), 0, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0264 : BasePool := (.node gPool1p15_pool15_part_0262
    gPool1p15_pool15_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0265 : BasePool := (.leaf ⟨((1935, -3930, 2070), (1278,
    2655,
    3846), (-4254, -990, 2097)), 0, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0266 : BasePool := (.leaf ⟨((-3087, -3390, 1566), (2934,
    -945, 3738),
    (-2310, 3330, 2655)), 0, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0267 : BasePool := (.node gPool1p15_pool15_part_0265
    gPool1p15_pool15_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0268 : BasePool := (.node gPool1p15_pool15_part_0264
    gPool1p15_pool15_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0269 : BasePool := (.node gPool1p15_pool15_part_0261
    gPool1p15_pool15_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0270 : BasePool := (.leaf ⟨((-447, 3150, -3654),
    (3654, -2175, -2322), (-3150, -2970, -2175)), 0, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0271 : BasePool := (.leaf ⟨((-207, 3930, 2826),
    (3726, 1935, -2418), (-3090, 2070, -3105)), 0, 3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0272 : BasePool := (.node gPool1p15_pool15_part_0270
    gPool1p15_pool15_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0273 : BasePool := (.leaf ⟨((-2097, -4254,
    -990), (-2070, 1935, -3930), (3846, -1278, -2655)), 0, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0274 : BasePool := (.leaf ⟨((1041, -4338,
    1890), (-4662, -609, 1170), (-810, -2070, -4305)), 0, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0275 : BasePool := (.node gPool1p15_pool15_part_0273
    gPool1p15_pool15_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0276 : BasePool := (.node gPool1p15_pool15_part_0272
    gPool1p15_pool15_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0277 : BasePool := (.leaf ⟨((-4239, -1998, -1230),
    (-2202,
    2511, 3510), (-810, 3630, -3105)), 0, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0278 : BasePool := (.leaf ⟨((-4671, 378, 1230), (1122,
    -1071, 4590), (630, 4710, 945)), 0, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0279 : BasePool := (.node gPool1p15_pool15_part_0277
    gPool1p15_pool15_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0280 : BasePool := (.leaf ⟨((1071, 3522, -3150), (3978,
    1071, 2550), (2550, -3150, -2655)), 0, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0281 : BasePool := (.leaf ⟨((2385, -4062, 1134), (-630,
    945,
    4710), (-4170, -2466, -63)), 0, 5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0282 : BasePool := (.node gPool1p15_pool15_part_0280
    gPool1p15_pool15_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0283 : BasePool := (.node gPool1p15_pool15_part_0279
    gPool1p15_pool15_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0284 : BasePool := (.node gPool1p15_pool15_part_0276
    gPool1p15_pool15_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0285 : BasePool := (.node gPool1p15_pool15_part_0269
    gPool1p15_pool15_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0286 : BasePool := (.leaf ⟨((-255, -810, 4770), (4590,
    -1551, -18), (1530, 4518, 849)), 0,
    5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0287 : BasePool := (.leaf ⟨((-255, 3510, 3330), (4590,
    -879,
    1278), (1530, 3222, -3279)), 0, 5, 18,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0288 : BasePool := (.node gPool1p15_pool15_part_0286
    gPool1p15_pool15_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0289 : BasePool := (.leaf ⟨((-255, 4806, 558), (4590,
    417,
    -1494), (-1530, 450, -4575)), 0, 5, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0290 : BasePool := (.leaf ⟨((945, 4710, -630), (-4590,
    1071,
    1122), (1230, 378, 4671)), 0, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0291 : BasePool := (.node gPool1p15_pool15_part_0289
    gPool1p15_pool15_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0292 : BasePool := (.node gPool1p15_pool15_part_0288
    gPool1p15_pool15_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0293 : BasePool := (.leaf ⟨((2385, -1998, 3714), (3930,
    -495, -2790), (1530, 4386, 1377)), 0, 6, 8,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0294 : BasePool := (.leaf ⟨((255, -4590, -1530), (3510,
    -879, 3222), (-3330, -1278, 3279)), 0, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0295 : BasePool := (.node gPool1p15_pool15_part_0293
    gPool1p15_pool15_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0296 : BasePool := (.leaf ⟨((945, -4590, 1230), (714,
    1377,
    4590), (-4698, -714, 945)), 0, 1, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0297 : BasePool := (.leaf ⟨((2097, -2754, 3390), (2550,
    3825, 1530), (-3546, 1122, 3105)), 0, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0298 : BasePool := (.node gPool1p15_pool15_part_0296
    gPool1p15_pool15_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0299 : BasePool := (.node gPool1p15_pool15_part_0295
    gPool1p15_pool15_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0300 : BasePool := (.node gPool1p15_pool15_part_0292
    gPool1p15_pool15_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0301 : BasePool := (.leaf ⟨((-2415, -2970, 2970), (-594,
    3633, 3150), (-4158, 1206, -2175)),
    0, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0302 : BasePool := (.leaf ⟨((4095, 2310, 1170), (2574,
    -3393, -2310), (-282, 2574, -4095)), 0, 1,
    11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0303 : BasePool := (.node gPool1p15_pool15_part_0301
    gPool1p15_pool15_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0304 : BasePool := (.leaf ⟨((4545, 810, -1470), (-366,
    -3663, -3150), (-1638, 3066, -3375)), 0,
    1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0305 : BasePool := (.leaf ⟨((-639, -3402, -3390), (-1902,
    -2961, 3330), (-4410, 1770, -945)), 0, 1,
    16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0306 : BasePool := (.node gPool1p15_pool15_part_0304
    gPool1p15_pool15_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0307 : BasePool := (.node gPool1p15_pool15_part_0303
    gPool1p15_pool15_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0308 : BasePool := (.leaf ⟨((4305, 2070, -810), (-2142,
    4335, -306), (594, 630, 4767)),
    0, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0309 : BasePool := (.leaf ⟨((927, -2550, 4014), (2286,
    3825,
    1902), (-4170, 1530, 1935)), 0, 3, 3,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0310 : BasePool := (.node gPool1p15_pool15_part_0308
    gPool1p15_pool15_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0311 : BasePool := (.leaf ⟨((4833, -150, 306), (306,
    3825,
    -2958), (-150, 2970, 3825)), 0, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0312 : BasePool := (.leaf ⟨((801, -4770, 282), (-3930,
    -495,
    2790), (-2718, -690, -3951)), 0, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0313 : BasePool := (.node gPool1p15_pool15_part_0311
    gPool1p15_pool15_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0314 : BasePool := (.node gPool1p15_pool15_part_0310
    gPool1p15_pool15_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0315 : BasePool := (.node gPool1p15_pool15_part_0307
    gPool1p15_pool15_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0316 : BasePool := (.node gPool1p15_pool15_part_0300
    gPool1p15_pool15_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0317 : BasePool := (.node gPool1p15_pool15_part_0285
    gPool1p15_pool15_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0318 : BasePool := (.leaf ⟨((3105, 2070, -3090), (-2418,
    -1935, -3726),
    (-2826, 3930, -207)), 0, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0319 : BasePool := (.leaf ⟨((-2529, 3930, -1278), (4050,
    2655, 150), (822,
    -990, -4671)), 0, 3, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0320 : BasePool := (.node gPool1p15_pool15_part_0318
    gPool1p15_pool15_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0321 : BasePool := (.leaf ⟨((3105, -3630, 810), (-198,
    -1215, -4686), (3714,
    2970, -927)), 0, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0322 : BasePool := (.leaf ⟨((-1521, -450, 4578), (2310,
    4095, 1170), (-3978, 2550,
    -1071)), 0, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0323 : BasePool := (.node gPool1p15_pool15_part_0321
    gPool1p15_pool15_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0324 : BasePool := (.node gPool1p15_pool15_part_0320
    gPool1p15_pool15_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0325 : BasePool := (.leaf ⟨((-2529, 4050, 822), (3930,
    2655,
    -990),
    (-1278, 150, -4671)), 0, 3, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0326 : BasePool := (.leaf ⟨((-3951, -690, 2718), (-2790,
    495, -3930), (282,
    -4770, -801)), 0, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0327 : BasePool := (.node gPool1p15_pool15_part_0325
    gPool1p15_pool15_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0328 : BasePool := (.leaf ⟨((-2175, 4050, -1530), (-486,
    1473, 4590), (4302,
    2214, -255)), 0, 4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0329 : BasePool := (.leaf ⟨((-2961, -3402, 1770), (-1902,
    -639, -4410), (3330, -3390,
    -945)), 0, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0330 : BasePool := (.node gPool1p15_pool15_part_0328
    gPool1p15_pool15_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0331 : BasePool := (.node gPool1p15_pool15_part_0327
    gPool1p15_pool15_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0332 : BasePool := (.node gPool1p15_pool15_part_0324
    gPool1p15_pool15_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0333 : BasePool := (.leaf ⟨((-2415, 2970, -2970), (594,
    3633, 3150),
    (4158, 1206, -2175)), 0, 4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0334 : BasePool := (.leaf ⟨((609, 4338, 2070), (-4662,
    1041,
    -810), (-1170,
    -1890, 4305)), 0, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0335 : BasePool := (.node gPool1p15_pool15_part_0333
    gPool1p15_pool15_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0336 : BasePool := (.leaf ⟨((4305, 1170, -1890), (-2070,
    609, -4338), (-810,
    4662, 1041)), 0, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0337 : BasePool := (.leaf ⟨((-1215, -4686, -198), (-2970,
    927, -3714), (3630, -810,
    -3105)), 0, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0338 : BasePool := (.node gPool1p15_pool15_part_0336
    gPool1p15_pool15_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0339 : BasePool := (.node gPool1p15_pool15_part_0335
    gPool1p15_pool15_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0340 : BasePool := (.leaf ⟨((-3375, -1638, 3066), (-1470,
    4545, 810),
    (-3150, -366, -3663)), 0, 5, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0341 : BasePool := (.leaf ⟨((495, 4818, -126), (-4230,
    495,
    2310), (2310,
    -126, 4257)), 0, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0342 : BasePool := (.node gPool1p15_pool15_part_0340
    gPool1p15_pool15_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0343 : BasePool := (.leaf ⟨((-1905, -3150, -3150), (630,
    3201, -3582), (4410,
    -1818, -849)), 0, 5, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0344 : BasePool := (.leaf ⟨((-1215, 4686, 198), (2970,
    927,
    -3714), (-3630, -810,
    -3105)), 0, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0345 : BasePool := (.node gPool1p15_pool15_part_0343
    gPool1p15_pool15_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0346 : BasePool := (.node gPool1p15_pool15_part_0342
    gPool1p15_pool15_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0347 : BasePool := (.node gPool1p15_pool15_part_0339
    gPool1p15_pool15_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0348 : BasePool := (.node gPool1p15_pool15_part_0332
    gPool1p15_pool15_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0349 : BasePool := (.leaf ⟨((945, -4710, -630), (4590,
    1071, -1122), (1230, -378, 4671)), 0, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0350 : BasePool := (.leaf ⟨((-1935, -2418, 3726), (2070,
    3105,
    3090), (-3930, 2826, -207)), 0, 5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0351 : BasePool := (.node gPool1p15_pool15_part_0349
    gPool1p15_pool15_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0352 : BasePool := (.leaf ⟨((2175, -4302, -486), (-1530,
    -255,
    -4590), (4050, 2214, -1473)), 0, 5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0353 : BasePool := (.leaf ⟨((-4305, -2070, -810), (-1170,
    609,
    4662), (-1890, 4338, -1041)), 0, 5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0354 : BasePool := (.node gPool1p15_pool15_part_0352
    gPool1p15_pool15_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0355 : BasePool := (.node gPool1p15_pool15_part_0351
    gPool1p15_pool15_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0356 : BasePool := (.leaf ⟨((945, 4590, 1230),
    (4710, -1071, 378), (630, 1122, -4671)), 0, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0357 : BasePool := (.leaf ⟨((2555, -4060, 680), (-868,
    251,
    4760), (-4024, -2632, -595)), 1, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0358 : BasePool := (.node gPool1p15_pool15_part_0356
    gPool1p15_pool15_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0359 : BasePool := (.leaf ⟨((-1075, 4400, -1720), (-2672,
    -2021, -3500), (-3896, 172, 2875)), 1, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0360 : BasePool := (.leaf ⟨((2405, 3440, 2420), (-4112,
    2509,
    520), (-884, -2312, 4165)), 1, 1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0361 : BasePool := (.node gPool1p15_pool15_part_0359
    gPool1p15_pool15_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0362 : BasePool := (.node gPool1p15_pool15_part_0358
    gPool1p15_pool15_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0363 : BasePool := (.node gPool1p15_pool15_part_0355
    gPool1p15_pool15_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0364 : BasePool := (.leaf ⟨((-2245, 2840,
    -3220), (4232, 851, -2200), (-724, -3832, -2875)), 1, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0365 : BasePool := (.leaf ⟨((1811, 2048,
    -4000), (-4480, 485, -1780), (-352, 4364, 2075)), 1, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0366 : BasePool := (.node gPool1p15_pool15_part_0364
    gPool1p15_pool15_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0367 : BasePool := (.leaf ⟨((-2275,
    -700, 4220), (-2548, 4061, -700), (-3436, -2548, -2275)), 1, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0368 : BasePool := (.leaf ⟨((-4403,
    -1904, -680), (496, -2597, 4060), (-1960, 3620, 2555)), 1, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0369 : BasePool := (.node gPool1p15_pool15_part_0367
    gPool1p15_pool15_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0370 : BasePool := (.node gPool1p15_pool15_part_0366
    gPool1p15_pool15_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0371 : BasePool := (.leaf ⟨((3875, 2900, -220), (-772,
    1379,
    4580), (2804, -3628, 1565)), 1, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0372 : BasePool := (.leaf ⟨((-2845, -1180, 3740), (-3916,
    605, -2788), (212, -4660, -1309)), 1, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0373 : BasePool := (.node gPool1p15_pool15_part_0371
    gPool1p15_pool15_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0374 : BasePool := (.leaf ⟨((3805, 2980, 340), (-404,
    -35,
    4828), (2972, -3820, 221)), 1, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0375 : BasePool := (.leaf ⟨((-955, 4520, 1460), (-3176,
    -1715, 3232), (3532, -320, 3301)), 1, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0376 : BasePool := (.node gPool1p15_pool15_part_0374
    gPool1p15_pool15_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0377 : BasePool := (.node gPool1p15_pool15_part_0373
    gPool1p15_pool15_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0378 : BasePool := (.node gPool1p15_pool15_part_0370
    gPool1p15_pool15_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0379 : BasePool := (.node gPool1p15_pool15_part_0363
    gPool1p15_pool15_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0380 : BasePool := (.node gPool1p15_pool15_part_0348
    gPool1p15_pool15_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0381 : BasePool := (.node gPool1p15_pool15_part_0317
    gPool1p15_pool15_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0382 : BasePool := (.leaf ⟨((731, 3740, -2992), (-4708,
    5,
    -1144), (-880,
    3080, 3635)), 1, 2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0383 : BasePool := (.leaf ⟨((731, 3740, -2992), (-1892,
    -2555, -3656), (-4400, 1720,
    1075)), 1, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0384 : BasePool := (.node gPool1p15_pool15_part_0382
    gPool1p15_pool15_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0385 : BasePool := (.leaf ⟨((3101, -3220, 1868), (-3332,
    -3485, -476), (1660, -980,
    -4445)), 1, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0386 : BasePool := (.leaf ⟨((901, -2300, 4168), (-3332,
    2725, 2224), (-3400, -3280,
    -1075)), 1, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0387 : BasePool := (.node gPool1p15_pool15_part_0385
    gPool1p15_pool15_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0388 : BasePool := (.node gPool1p15_pool15_part_0384
    gPool1p15_pool15_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0389 : BasePool := (.leaf ⟨((3451, 1540, -3032), (3332,
    -2395, 2576),
    (-680, -3920, -2765)), 1, 2, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0390 : BasePool := (.leaf ⟨((-3995, -80, 2740), (1904,
    -3565, 2672), (1972,
    3280, 2971)), 1, 2, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0391 : BasePool := (.node gPool1p15_pool15_part_0389
    gPool1p15_pool15_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0392 : BasePool := (.leaf ⟨((-595, -3880, 2840), (4216,
    955,
    2188), (-2312,
    2740, 3259)), 1, 2, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0393 : BasePool := (.leaf ⟨((-4301, -920, 2032), (-1768,
    -1285, -4324), (1360,
    -4580, 805)), 1, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0394 : BasePool := (.node gPool1p15_pool15_part_0392
    gPool1p15_pool15_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0395 : BasePool := (.node gPool1p15_pool15_part_0391
    gPool1p15_pool15_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0396 : BasePool := (.node gPool1p15_pool15_part_0388
    gPool1p15_pool15_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0397 : BasePool := (.leaf ⟨((251, 4760, -868), (-2632,
    -595,
    -4024), (-4060, 680, 2555)), 1, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0398 : BasePool := (.leaf ⟨((-4253, -1460, 1804), (2180,
    -3805, 2060),
    (796, 2620, 3997)), 1, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0399 : BasePool := (.node gPool1p15_pool15_part_0397
    gPool1p15_pool15_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0400 : BasePool := (.leaf ⟨((4589, 80, -1552), (-1552,
    485,
    -4564), (80,
    4820, 485)), 1, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0401 : BasePool := (.leaf ⟨((-4261, -1060, 2048), (548,
    -4645, -1264), (2240, -880,
    4205)), 1, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0402 : BasePool := (.node gPool1p15_pool15_part_0400
    gPool1p15_pool15_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0403 : BasePool := (.node gPool1p15_pool15_part_0399
    gPool1p15_pool15_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0404 : BasePool := (.leaf ⟨((4709, 1088, -340), (800,
    -2125,
    4280), (812,
    -4216, -2245)), 1, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0405 : BasePool := (.leaf ⟨((-733, -4156, -2380), (-1844,
    2467, -3740), (4420, 340,
    -1955)), 1, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0406 : BasePool := (.node gPool1p15_pool15_part_0404
    gPool1p15_pool15_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0407 : BasePool := (.leaf ⟨((2989, 2248, -3080), (680,
    -4165, -2380), (-3752,
    1036, -2885)), 1, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0408 : BasePool := (.leaf ⟨((485, 4820, 80), (212, 59,
    -4840), (-4816, 488, -205)),
    1, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0409 : BasePool := (.node gPool1p15_pool15_part_0407
    gPool1p15_pool15_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0410 : BasePool := (.node gPool1p15_pool15_part_0406
    gPool1p15_pool15_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0411 : BasePool := (.node gPool1p15_pool15_part_0403
    gPool1p15_pool15_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0412 : BasePool := (.node gPool1p15_pool15_part_0396
    gPool1p15_pool15_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0413 : BasePool := (.leaf ⟨((3565, 3280, -80), (2672,
    -2971,
    -2740), (-1904, 1972, -3995)), 1, 4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0414 : BasePool := (.leaf ⟨((-1619, -2408, 3880), (-4280,
    -635,
    -2180), (1592, -4156, -1915)), 1, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0415 : BasePool := (.node gPool1p15_pool15_part_0413
    gPool1p15_pool15_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0416 : BasePool := (.leaf ⟨((-221, 4828, 340), (3820,
    -35,
    2980), (2972, 404, -3805)), 1, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0417 : BasePool := (.leaf ⟨((805, -740, 4720), (-2588,
    -4091, -200),
    (4016, -2488, -1075)), 1, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0418 : BasePool := (.node gPool1p15_pool15_part_0416
    gPool1p15_pool15_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0419 : BasePool := (.node gPool1p15_pool15_part_0415
    gPool1p15_pool15_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0420 : BasePool := (.leaf ⟨((-35, 964, -4748), (3820,
    -2915, -620), (-2980, -3748, -739)), 1, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0421 : BasePool := (.leaf ⟨((485, 3188, -3616), (-1780,
    -3259,
    -3112), (-4480, 1640, 845)), 1, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0422 : BasePool := (.node gPool1p15_pool15_part_0420
    gPool1p15_pool15_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0423 : BasePool := (.leaf ⟨((-845, 4000, -2600), (-4480,
    -1573, -964), (-1640, 2236, 3973)), 1, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0424 : BasePool := (.leaf ⟨((1885, -3164, 3148), (3980,
    -355,
    -2740), (2020, 3652, 2461)), 1, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0425 : BasePool := (.node gPool1p15_pool15_part_0423
    gPool1p15_pool15_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0426 : BasePool := (.node gPool1p15_pool15_part_0422
    gPool1p15_pool15_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0427 : BasePool := (.node gPool1p15_pool15_part_0419
    gPool1p15_pool15_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0428 : BasePool := (.leaf ⟨((3685, 3124,
    -368), (-3020, 3355, -1760), (-880, 1568, 4499)), 1, 5, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0429 : BasePool := (.leaf ⟨((3995, 2144, -1708),
    (-2720, 3475, -2000), (340, 2608, 4069)), 1, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0430 : BasePool := (.node gPool1p15_pool15_part_0428
    gPool1p15_pool15_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0431 : BasePool := (.leaf ⟨((3475, 2608, -2144),
    (-2000, 4069, 1708), (2720, -340, 3995)), 1, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0432 : BasePool := (.leaf ⟨((-3805, -2740, 1220),
    (-2980, 3677, -1036), (-340, -1564, -4573)), 1, 6, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0433 : BasePool := (.node gPool1p15_pool15_part_0431
    gPool1p15_pool15_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0434 : BasePool := (.node gPool1p15_pool15_part_0430
    gPool1p15_pool15_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0435 : BasePool := (.leaf ⟨((3245,
    2552, -2536), (3160, -389, 3652), (1720, -4100, -1925)), 1, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0436 : BasePool := (.leaf ⟨((-1445, 4540,
    880), (-4420, -1627, 1136), (1360, -464, 4627)), 1, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0437 : BasePool := (.node gPool1p15_pool15_part_0435
    gPool1p15_pool15_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0438 : BasePool := (.leaf ⟨((-1939, -4352,
    880), (-4160, 1445, -2020), (1552, -1564, -4315)), 4, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0439 : BasePool := (.leaf ⟨((1613, 3784, 2560),
    (-4216, 187, 2380), (1760, -3020, 3355)), 4, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0440 : BasePool := (.node gPool1p15_pool15_part_0438
    gPool1p15_pool15_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0441 : BasePool := (.node gPool1p15_pool15_part_0437
    gPool1p15_pool15_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0442 : BasePool := (.node gPool1p15_pool15_part_0434
    gPool1p15_pool15_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0443 : BasePool := (.node gPool1p15_pool15_part_0427
    gPool1p15_pool15_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0444 : BasePool := (.node gPool1p15_pool15_part_0412
    gPool1p15_pool15_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0445 : BasePool := (.leaf ⟨((-4435, -1880, 520), (-1928,
    4421, -460), (-296, -628, -4795)), 4, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0446 : BasePool := (.leaf ⟨((2845, 3260, 2180), (3188,
    -3491, 1060), (2284, 812, -4195)), 4, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0447 : BasePool := (.node gPool1p15_pool15_part_0445
    gPool1p15_pool15_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0448 : BasePool := (.leaf ⟨((-283, 4756, 880), (-4244,
    -667,
    2240), (2320, -640, 4205)), 4, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0449 : BasePool := (.leaf ⟨((805, 740, -4720), (2588,
    -4091,
    -200), (-4016, -2488, -1075)), 4, 1, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0450 : BasePool := (.node gPool1p15_pool15_part_0448
    gPool1p15_pool15_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0451 : BasePool := (.node gPool1p15_pool15_part_0447
    gPool1p15_pool15_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0452 : BasePool := (.leaf ⟨((-3397, -2996, 1720), (1396,
    -3397, -3160), (3160, -1720, 3245)), 4, 1, 9,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0453 : BasePool := (.leaf ⟨((3589, 2552, -2020), (3080,
    -3635, 880), (-1052, -1936, -4315)), 4, 1, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0454 : BasePool := (.node gPool1p15_pool15_part_0452
    gPool1p15_pool15_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0455 : BasePool := (.leaf ⟨((-4061, -2548, -700), (-700,
    2275, -4220), (2548, -3436, -2275)), 4, 1, 12,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0456 : BasePool := (.leaf ⟨((595, 4760, 680), (-2632,
    -251,
    4060), (4024, -868, 2555)), 4, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0457 : BasePool := (.node gPool1p15_pool15_part_0455
    gPool1p15_pool15_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0458 : BasePool := (.node gPool1p15_pool15_part_0454
    gPool1p15_pool15_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0459 : BasePool := (.node gPool1p15_pool15_part_0451
    gPool1p15_pool15_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0460 : BasePool := (.leaf ⟨((-3859, -2912, -320), (-2720,
    3365, 2180), (-1088, 1916,
    -4315)), 4, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0461 : BasePool := (.leaf ⟨((-901, 4732, 520), (4420,
    635,
    1880), (1768, 824, -4435)), 4,
    1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0462 : BasePool := (.node gPool1p15_pool15_part_0460
    gPool1p15_pool15_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0463 : BasePool := (.leaf ⟨((-901, -3068, 3640), (-4420,
    1915, 520), (-1768, -3224, -3155)),
    4, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0464 : BasePool := (.leaf ⟨((1123, -4420, -1636), (1780,
    1955, -4060), (4364, 340, 2077)), 4, 2, 2,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0465 : BasePool := (.node gPool1p15_pool15_part_0463
    gPool1p15_pool15_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0466 : BasePool := (.node gPool1p15_pool15_part_0462
    gPool1p15_pool15_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0467 : BasePool := (.leaf ⟨((-763, -3740, -2984), (4580,
    -1445, 640), (-1384, -2720, 3763)),
    4, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0468 : BasePool := (.leaf ⟨((-1075, 1720, -4400), (-3656,
    2555, 1892), (2992, 3740, 731)), 4, 2, 5,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0469 : BasePool := (.node gPool1p15_pool15_part_0467
    gPool1p15_pool15_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0470 : BasePool := (.leaf ⟨((-955, -920, 4660), (-1544,
    -4435, -1192), (4492, -1720, 581)), 4, 2, 6,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0471 : BasePool := (.leaf ⟨((-2203, 3280, -2804), (3920,
    205, -2840), (-1804, -3560, -2747)), 4, 2, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0472 : BasePool := (.node gPool1p15_pool15_part_0470
    gPool1p15_pool15_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0473 : BasePool := (.node gPool1p15_pool15_part_0469
    gPool1p15_pool15_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0474 : BasePool := (.node gPool1p15_pool15_part_0466
    gPool1p15_pool15_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0475 : BasePool := (.node gPool1p15_pool15_part_0459
    gPool1p15_pool15_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0476 : BasePool := (.leaf ⟨((-4261, -2000, -1148), (752,
    1075, -4664),
    (2180, -4280, -635)), 4, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0477 : BasePool := (.leaf ⟨((485, 4480, 1780), (3616,
    845,
    -3112), (-3188,
    1640, -3259)), 4, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0478 : BasePool := (.node gPool1p15_pool15_part_0476
    gPool1p15_pool15_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0479 : BasePool := (.leaf ⟨((-3421, -3020, -1628),
    (-3428,
    2915, 1796),
    (-140, 2420, -4195)), 4, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0480 : BasePool := (.leaf ⟨((-1309, 4660, -212), (2788,
    605,
    -3916), (-3740,
    -1180, -2845)), 4, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0481 : BasePool := (.node gPool1p15_pool15_part_0479
    gPool1p15_pool15_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0482 : BasePool := (.node gPool1p15_pool15_part_0478
    gPool1p15_pool15_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0483 : BasePool := (.leaf ⟨((-187, 4840, -116), (-4760,
    -205,
    -880), (-884, 80, 4763)), 4, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0484 : BasePool := (.leaf ⟨((2779, 3740, 1328), (-3428,
    1445, 3104),
    (2000, -2720, 3475)), 4, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0485 : BasePool := (.node gPool1p15_pool15_part_0483
    gPool1p15_pool15_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0486 : BasePool := (.leaf ⟨((2885, 2380, -3080), (-1036,
    4165, 2248),
    (3752, -680, 2989)), 4, 3, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0487 : BasePool := (.leaf ⟨((1757, -3260, 3124), (-1300,
    2845, 3700), (-4324,
    -2180, 157)), 4, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0488 : BasePool := (.node gPool1p15_pool15_part_0486
    gPool1p15_pool15_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0489 : BasePool := (.node gPool1p15_pool15_part_0485
    gPool1p15_pool15_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0490 : BasePool := (.node gPool1p15_pool15_part_0482
    gPool1p15_pool15_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0491 : BasePool := (.leaf ⟨((2765, 3880, 880), (-3544,
    1915,
    2692), (1808, -2180, 3931)), 4, 3, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0492 : BasePool := (.leaf ⟨((749, -4160, 2368), (2368,
    2405,
    3476),
    (-4160, 620, 2405)), 4, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0493 : BasePool := (.node gPool1p15_pool15_part_0491
    gPool1p15_pool15_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0494 : BasePool := (.leaf ⟨((-955, -4280, -2060), (136,
    -2125, 4352),
    (-4748, 800, 539)), 4, 3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0495 : BasePool := (.leaf ⟨((1477, -3640, -2836), (3080,
    2995, -2240), (3436,
    -1120, 3227)), 4, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0496 : BasePool := (.node gPool1p15_pool15_part_0494
    gPool1p15_pool15_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0497 : BasePool := (.node gPool1p15_pool15_part_0493
    gPool1p15_pool15_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0498 : BasePool := (.leaf ⟨((3155, -1880, 3160), (-2296,
    2245,
    3628), (-2872, -3860, 571)), 4, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0499 : BasePool := (.leaf ⟨((-2725, 220, 4000), (-4004,
    5,
    -2728),
    (-128, -4840, 179)), 4, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0500 : BasePool := (.node gPool1p15_pool15_part_0498
    gPool1p15_pool15_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0501 : BasePool := (.leaf ⟨((-221, -4420, -1972), (2572,
    1565, -3796),
    (4100, -1220, 2275)), 4, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0502 : BasePool := (.leaf ⟨((-4195, -2420, -140), (-1796,
    2915, 3428),
    (-1628, 3020, -3421)), 4, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0503 : BasePool := (.node gPool1p15_pool15_part_0501
    gPool1p15_pool15_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0504 : BasePool := (.node gPool1p15_pool15_part_0500
    gPool1p15_pool15_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0505 : BasePool := (.node gPool1p15_pool15_part_0497
    gPool1p15_pool15_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0506 : BasePool := (.node gPool1p15_pool15_part_0490
    gPool1p15_pool15_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0507 : BasePool := (.node gPool1p15_pool15_part_0475
    gPool1p15_pool15_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0508 : BasePool := (.node gPool1p15_pool15_part_0444
    gPool1p15_pool15_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0509 : BasePool := (.node gPool1p15_pool15_part_0381
    gPool1p15_pool15_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p15_pool15_part_0510 : BasePool := (.node gPool1p15_pool15_part_0254
    gPool1p15_pool15_part_0509)

/-- Generated certificate root. -/
noncomputable def pool15 : BasePool := gPool1p15_pool15_part_0510

theorem pool15_ok : poolValid 17 19 dirs17 dirs19 pool15 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
