/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p17 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool17` for the quad geo pool1p17 case. -/
noncomputable abbrev gPool1p17_pool17Part0000 : BasePool := (.leaf ⟨((1757, 3260, -3124), (1300,
    2845, 3700), (4324, -2180, 157)), 1, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0001 : BasePool := (.leaf ⟨((-2725, -220, -4000), (4004,
    5,
    -2728), (128, -4840, 179)), 1, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0002 : BasePool := (.node gPool1p17_pool17Part0000
    gPool1p17_pool17Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0003 : BasePool := (.leaf ⟨((-4195, 2420, 140), (1796,
    2915,
    3428), (1628, 3020, -3421)), 1, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0004 : BasePool := (.leaf ⟨((3155, 1880, -3160), (2296,
    2245, 3628),
    (2872, -3860, 571)), 1, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0005 : BasePool := (.node gPool1p17_pool17Part0003
    gPool1p17_pool17Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0006 : BasePool := (.node gPool1p17_pool17Part0002
    gPool1p17_pool17Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0007 : BasePool := (.leaf ⟨((1477, 3640, 2836), (-3080,
    2995,
    -2240), (-3436, -1120, 3227)), 1, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0008 : BasePool := (.leaf ⟨((-955, 4280, 2060), (-136,
    -2125, 4352),
    (4748, 800, 539)), 1, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0009 : BasePool := (.node gPool1p17_pool17Part0007
    gPool1p17_pool17Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0010 : BasePool := (.leaf ⟨((-763, 3740, 2984), (-4580,
    -1445, 640),
    (1384, -2720, 3763)), 1, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0011 : BasePool := (.leaf ⟨((1123, 4420, 1636), (-1780,
    1955, -4060), (-4364,
    340, 2077)), 1, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0012 : BasePool := (.node gPool1p17_pool17Part0010
    gPool1p17_pool17Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0013 : BasePool := (.node gPool1p17_pool17Part0009
    gPool1p17_pool17Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0014 : BasePool := (.node gPool1p17_pool17Part0006
    gPool1p17_pool17Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0015 : BasePool := (.leaf ⟨((-955, 920, -4660), (1544,
    -4435,
    -1192), (-4492, -1720, 581)), 1, 3, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0016 : BasePool := (.leaf ⟨((-2203, -3280, 2804), (-3920,
    205, -2840),
    (1804, -3560, -2747)), 1, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0017 : BasePool := (.node gPool1p17_pool17Part0015
    gPool1p17_pool17Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0018 : BasePool := (.leaf ⟨((-1075, -1720, 4400), (3656,
    2555,
    1892), (-2992, 3740, 731)), 1, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0019 : BasePool := (.leaf ⟨((-3421, 3020, 1628), (3428,
    2915, 1796),
    (140, 2420, -4195)), 1, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0020 : BasePool := (.node gPool1p17_pool17Part0018
    gPool1p17_pool17Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0021 : BasePool := (.node gPool1p17_pool17Part0017
    gPool1p17_pool17Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0022 : BasePool := (.leaf ⟨((-4261, 2000, 1148), (-752,
    1075,
    -4664), (-2180, -4280, -635)), 1, 3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0023 : BasePool := (.leaf ⟨((485, -4480, -1780), (-3616,
    845,
    -3112), (3188, 1640, -3259)), 1, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0024 : BasePool := (.node gPool1p17_pool17Part0022
    gPool1p17_pool17Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0025 : BasePool := (.leaf ⟨((-187, -4840, 116), (4760,
    -205,
    -880), (884, 80, 4763)), 1, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0026 : BasePool := (.leaf ⟨((-1309, -4660, 212), (-2788,
    605, -3916),
    (3740, -1180, -2845)), 1, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0027 : BasePool := (.node gPool1p17_pool17Part0025
    gPool1p17_pool17Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0028 : BasePool := (.node gPool1p17_pool17Part0024
    gPool1p17_pool17Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0029 : BasePool := (.node gPool1p17_pool17Part0021
    gPool1p17_pool17Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0030 : BasePool := (.node gPool1p17_pool17Part0014
    gPool1p17_pool17Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0031 : BasePool := (.leaf ⟨((-1939, 4352,
    -880), (4160, 1445, -2020), (-1552, -1564, -4315)), 1, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0032 : BasePool := (.leaf ⟨((-283, -4756, -880),
    (4244, -667, 2240), (-2320, -640, 4205)), 1, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0033 : BasePool := (.node gPool1p17_pool17Part0031
    gPool1p17_pool17Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0034 : BasePool := (.leaf ⟨((-4435, 1880, -520),
    (1928, 4421, -460), (296, -628, -4795)), 1, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0035 : BasePool := (.leaf ⟨((1613, -3784, -2560), (4216,
    187, 2380), (-1760, -3020, 3355)), 1, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0036 : BasePool := (.node gPool1p17_pool17Part0034
    gPool1p17_pool17Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0037 : BasePool := (.node gPool1p17_pool17Part0033
    gPool1p17_pool17Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0038 : BasePool := (.leaf ⟨((595, -4760, -680),
    (2632, -251, 4060), (-4024, -868, 2555)), 1, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0039 : BasePool := (.leaf ⟨((-4061, 2548, 700), (700,
    2275, -4220), (-2548, -3436, -2275)), 1, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0040 : BasePool := (.node gPool1p17_pool17Part0038
    gPool1p17_pool17Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0041 : BasePool := (.leaf ⟨((-3397, 2996, -1720),
    (-1396, -3397, -3160), (-3160, -1720, 3245)), 1, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0042 : BasePool := (.leaf ⟨((-901, -4732, -520),
    (-4420, 635, 1880), (-1768, 824, -4435)), 1, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0043 : BasePool := (.node gPool1p17_pool17Part0041
    gPool1p17_pool17Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0044 : BasePool := (.node gPool1p17_pool17Part0040
    gPool1p17_pool17Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0045 : BasePool := (.node gPool1p17_pool17Part0037
    gPool1p17_pool17Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0046 : BasePool := (.leaf ⟨((-3859, 2912, 320), (2720,
    3365,
    2180), (1088, 1916, -4315)), 1, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0047 : BasePool := (.leaf ⟨((-901,
    3068, -3640), (4420, 1915, 520), (1768, -3224, -3155)), 1, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0048 : BasePool := (.node gPool1p17_pool17Part0046
    gPool1p17_pool17Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0049 : BasePool := (.leaf ⟨((-4315,
    2144, -508), (-320, -1715, -4520), (-2180, -3992, 1669)), 1, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0050 : BasePool := (.leaf ⟨((-485, 4564,
    1552), (4820, 485, 80), (-80, 1552, -4589)), 1, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0051 : BasePool := (.node gPool1p17_pool17Part0049
    gPool1p17_pool17Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0052 : BasePool := (.node gPool1p17_pool17Part0048
    gPool1p17_pool17Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0053 : BasePool := (.leaf ⟨((4205,
    -1264, 2048), (880, 4645, 1060), (-2240, -548, 4261)), 1, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0054 : BasePool := (.leaf ⟨((2405, -2956,
    -2992), (-3980, -485, -2720), (1360, 3808, -2669)), 1, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0055 : BasePool := (.node gPool1p17_pool17Part0053
    gPool1p17_pool17Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0056 : BasePool := (.leaf ⟨((1285,
    -2012, 4216), (-1180, 4091, 2312), (-4520, -1640, 595)), 1, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0057 : BasePool := (.leaf ⟨((-3635, 2992,
    1144), (-880, 731, -4708), (-3080, -3740, -5)), 1, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0058 : BasePool := (.node gPool1p17_pool17Part0056
    gPool1p17_pool17Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0059 : BasePool := (.node gPool1p17_pool17Part0055
    gPool1p17_pool17Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0060 : BasePool := (.node gPool1p17_pool17Part0052
    gPool1p17_pool17Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0061 : BasePool := (.node gPool1p17_pool17Part0045
    gPool1p17_pool17Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0062 : BasePool := (.node gPool1p17_pool17Part0030
    gPool1p17_pool17Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0063 : BasePool := (.leaf ⟨((-275, 4576, -1568), (2720,
    1445, 3740), (4000, -668, -2651)), 1, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0064 : BasePool := (.leaf ⟨((1445, 4112, -2116), (-1360,
    -1741, -4312), (-4420, 1880, 635)), 1, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0065 : BasePool := (.node gPool1p17_pool17Part0063
    gPool1p17_pool17Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0066 : BasePool := (.leaf ⟨((-733, 4156, 2380), (1844,
    2467,
    -3740), (-4420, 340, -1955)), 4, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0067 : BasePool := (.leaf ⟨((4709, -1088, 340), (-800,
    -2125, 4280), (-812, -4216, -2245)), 4, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0068 : BasePool := (.node gPool1p17_pool17Part0066
    gPool1p17_pool17Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0069 : BasePool := (.node gPool1p17_pool17Part0065
    gPool1p17_pool17Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0070 : BasePool := (.leaf ⟨((-1619, 2408, -3880), (4280,
    -635, -2180), (-1592, -4156, -1915)), 4,
    1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0071 : BasePool := (.leaf ⟨((3565, -3280, 80), (-2672,
    -2971, -2740), (1904, 1972, -3995)), 4, 1, 9,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0072 : BasePool := (.node gPool1p17_pool17Part0070
    gPool1p17_pool17Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0073 : BasePool := (.leaf ⟨((-221, -4828, -340), (-3820,
    -35, 2980), (-2972, 404, -3805)), 4, 1, 9,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0074 : BasePool := (.leaf ⟨((485, -4820, -80), (-212, 59,
    -4840), (4816, 488, -205)), 4, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0075 : BasePool := (.node gPool1p17_pool17Part0073
    gPool1p17_pool17Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0076 : BasePool := (.node gPool1p17_pool17Part0072
    gPool1p17_pool17Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0077 : BasePool := (.node gPool1p17_pool17Part0069
    gPool1p17_pool17Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0078 : BasePool := (.leaf ⟨((251, -4760, 868), (2632,
    -595,
    -4024), (4060, 680, 2555)), 4,
    2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0079 : BasePool := (.leaf ⟨((-4253, 1460, -1804), (-2180,
    -3805, 2060), (-796, 2620, 3997)), 4, 2, 5,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0080 : BasePool := (.node gPool1p17_pool17Part0078
    gPool1p17_pool17Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0081 : BasePool := (.leaf ⟨((4589, -80, 1552), (1552,
    485,
    -4564), (-80, 4820, 485)), 4, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0082 : BasePool := (.leaf ⟨((-2845, 1180, -3740), (3916,
    605, -2788), (-212, -4660, -1309)), 4, 3, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0083 : BasePool := (.node gPool1p17_pool17Part0081
    gPool1p17_pool17Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0084 : BasePool := (.node gPool1p17_pool17Part0080
    gPool1p17_pool17Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0085 : BasePool := (.leaf ⟨((3805, -2980, -340), (404,
    -35,
    4828), (-2972, -3820, 221)), 4, 3, 1,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0086 : BasePool := (.leaf ⟨((3101, 3220, -1868), (3332,
    -3485, -476), (-1660, -980, -4445)), 4, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0087 : BasePool := (.node gPool1p17_pool17Part0085
    gPool1p17_pool17Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0088 : BasePool := (.leaf ⟨((731, -3740, 2992), (1892,
    -2555, -3656), (4400, 1720, 1075)), 4, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0089 : BasePool := (.leaf ⟨((901, 2300, -4168), (3332,
    2725,
    2224), (3400, -3280, -1075)), 4, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0090 : BasePool := (.node gPool1p17_pool17Part0088
    gPool1p17_pool17Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0091 : BasePool := (.node gPool1p17_pool17Part0087
    gPool1p17_pool17Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0092 : BasePool := (.node gPool1p17_pool17Part0084
    gPool1p17_pool17Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0093 : BasePool := (.node gPool1p17_pool17Part0077
    gPool1p17_pool17Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0094 : BasePool := (.leaf ⟨((3451, -1540, 3032), (-3332,
    -2395, 2576), (680, -3920,
    -2765)), 4, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0095 : BasePool := (.leaf ⟨((-3995, 80, -2740), (-1904,
    -3565, 2672), (-1972, 3280,
    2971)), 4, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0096 : BasePool := (.node gPool1p17_pool17Part0094
    gPool1p17_pool17Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0097 : BasePool := (.leaf ⟨((-4301, 920, -2032), (1768,
    -1285, -4324), (-1360,
    -4580, 805)), 4, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0098 : BasePool := (.leaf ⟨((-595, 3880, -2840), (-4216,
    955, 2188), (2312, 2740,
    3259)), 4, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0099 : BasePool := (.node gPool1p17_pool17Part0097
    gPool1p17_pool17Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0100 : BasePool := (.node gPool1p17_pool17Part0096
    gPool1p17_pool17Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0101 : BasePool := (.leaf ⟨((2555, 4060, -680), (868,
    251,
    4760), (4024,
    -2632, -595)), 4, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0102 : BasePool := (.leaf ⟨((2405, -3440, -2420), (4112,
    2509, 520), (884, -2312,
    4165)), 4, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0103 : BasePool := (.node gPool1p17_pool17Part0101
    gPool1p17_pool17Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0104 : BasePool := (.leaf ⟨((-4403, 1904, 680), (-496,
    -2597, 4060), (1960, 3620,
    2555)), 4, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0105 : BasePool := (.leaf ⟨((3875, -2900, 220), (772,
    1379,
    4580), (-2804, -3628, 1565)),
    4, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0106 : BasePool := (.node gPool1p17_pool17Part0104
    gPool1p17_pool17Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0107 : BasePool := (.node gPool1p17_pool17Part0103
    gPool1p17_pool17Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0108 : BasePool := (.node gPool1p17_pool17Part0100
    gPool1p17_pool17Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0109 : BasePool := (.leaf ⟨((-2245, -2840, 3220), (-4232,
    851, -2200),
    (724, -3832, -2875)), 4, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0110 : BasePool := (.leaf ⟨((1811, -2048, 4000), (4480,
    485,
    -1780), (352,
    4364, 2075)), 4, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0111 : BasePool := (.node gPool1p17_pool17Part0109
    gPool1p17_pool17Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0112 : BasePool := (.leaf ⟨((-845, -4000, 2600), (4480,
    -1573, -964), (1640,
    2236, 3973)), 4, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0113 : BasePool := (.leaf ⟨((3685, -3124, 368), (3020,
    3355,
    -1760), (880, 1568,
    4499)), 4, 5, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0114 : BasePool := (.node gPool1p17_pool17Part0112
    gPool1p17_pool17Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0115 : BasePool := (.node gPool1p17_pool17Part0111
    gPool1p17_pool17Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0116 : BasePool := (.leaf ⟨((1885, 3164, -3148), (-3980,
    -355, -2740),
    (-2020, 3652, 2461)), 4, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0117 : BasePool := (.leaf ⟨((485, -3188, 3616), (1780,
    -3259, -3112), (4480,
    1640, 845)), 4, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0118 : BasePool := (.node gPool1p17_pool17Part0116
    gPool1p17_pool17Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0119 : BasePool := (.leaf ⟨((3995, -2144, 1708), (2720,
    3475, -2000), (-340,
    2608, 4069)), 4, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0120 : BasePool := (.leaf ⟨((-3805, 2740, -1220), (2980,
    3677, -1036), (340, -1564,
    -4573)), 4, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0121 : BasePool := (.node gPool1p17_pool17Part0119
    gPool1p17_pool17Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0122 : BasePool := (.node gPool1p17_pool17Part0118
    gPool1p17_pool17Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0123 : BasePool := (.node gPool1p17_pool17Part0115
    gPool1p17_pool17Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0124 : BasePool := (.node gPool1p17_pool17Part0108
    gPool1p17_pool17Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0125 : BasePool := (.node gPool1p17_pool17Part0093
    gPool1p17_pool17Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0126 : BasePool := (.node gPool1p17_pool17Part0062
    gPool1p17_pool17Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0127 : BasePool := (.leaf ⟨((3245, -2552,
    2536), (-3160, -389, 3652), (-1720, -4100, -1925)), 4, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0128 : BasePool := (.leaf ⟨((3475, -2608,
    2144), (2000, 4069, 1708), (-2720, -340, 3995)), 4, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0129 : BasePool := (.node gPool1p17_pool17Part0127
    gPool1p17_pool17Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0130 : BasePool := (.leaf ⟨((-1445,
    -4540, -880), (4420, -1627, 1136), (-1360, -464, 4627)), 4, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0131 : BasePool := (.leaf ⟨((2565, 3420,
    2280), (-3876, 2907, 0), (-1368, -1824, 4275)), 0, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0132 : BasePool := (.node gPool1p17_pool17Part0130
    gPool1p17_pool17Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0133 : BasePool := (.node gPool1p17_pool17Part0129
    gPool1p17_pool17Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0134 : BasePool := (.leaf ⟨((-945,
    -4410, -1770), (-630, 1905, -4410), (4710, -630, -945)), 0, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0135 : BasePool := (.leaf ⟨((3451, 3400,
    -68), (680, -595, 4760), (3332, -3400, -901)), 1, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0136 : BasePool := (.node gPool1p17_pool17Part0134
    gPool1p17_pool17Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0137 : BasePool := (.leaf ⟨((-4165, 1496,
    -1972), (680, 4403, 1904), (2380, 1360, -3995)), 1, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0138 : BasePool := (.leaf ⟨((4095, -1770, -1890),
    (2310, 4095, 1170), (1170, -1890, 4305)), 0, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0139 : BasePool := (.node gPool1p17_pool17Part0137
    gPool1p17_pool17Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0140 : BasePool := (.node gPool1p17_pool17Part0136
    gPool1p17_pool17Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0141 : BasePool := (.node gPool1p17_pool17Part0133
    gPool1p17_pool17Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0142 : BasePool := (.leaf ⟨((-1285, -920, -4580), (-4520,
    -955, 1460), (-1180, 4660, -605)), 4, 0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0143 : BasePool := (.leaf ⟨((595, 4520, 1640), (-680,
    1715,
    -4480), (-4760, 320, 845)), 4, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0144 : BasePool := (.node gPool1p17_pool17Part0142
    gPool1p17_pool17Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0145 : BasePool := (.leaf ⟨((4335, -2070, 630), (1530,
    1935,
    -4170), (1530, 3930, 2385)), 0, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0146 : BasePool := (.leaf ⟨((-3565,
    -3280, 80), (-80, 205, 4840), (-3280, 3560, -205)), 1, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0147 : BasePool := (.node gPool1p17_pool17Part0145
    gPool1p17_pool17Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0148 : BasePool := (.node gPool1p17_pool17Part0144
    gPool1p17_pool17Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0149 : BasePool := (.leaf ⟨((-1565, 4420, -1220), (-4580,
    -1445, 640), (220, 1360, 4645)), 1, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0150 : BasePool := (.leaf ⟨((-2245,
    3220, -2840), (-3820, -35, 2980), (1960, 3620, 2555)), 4, 0, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0151 : BasePool := (.node gPool1p17_pool17Part0149
    gPool1p17_pool17Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0152 : BasePool := (.leaf ⟨((-595,
    -2840, 3880), (4760, 205, 880), (-680, 3920, 2765)), 4, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0153 : BasePool := (.leaf ⟨((3825, 2466,
    -1662), (2550, -4113, -234), (-1530, -690, -4545)), 0, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0154 : BasePool := (.node gPool1p17_pool17Part0152
    gPool1p17_pool17Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0155 : BasePool := (.node gPool1p17_pool17Part0151
    gPool1p17_pool17Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0156 : BasePool := (.node gPool1p17_pool17Part0148
    gPool1p17_pool17Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0157 : BasePool := (.node gPool1p17_pool17Part0141
    gPool1p17_pool17Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0158 : BasePool := (.leaf ⟨((495, -4590, 1470), (4770,
    255,
    -810), (690, 1530, 4545)), 0, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0159 : BasePool := (.leaf ⟨((-2405, -2000, 3700), (4000,
    -2405, 1300), (1300, 3700, 2845)), 1, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0160 : BasePool := (.node gPool1p17_pool17Part0158
    gPool1p17_pool17Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0161 : BasePool := (.leaf ⟨((2817, -1794, -3510), (-3510,
    -3105, -1230), (-1794, 3258, -3105)), 0, 1, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0162 : BasePool := (.leaf ⟨((-3825, -2550, -1530),
    (-2286,
    927, 4170), (-1902, 4014, -1935)), 0, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0163 : BasePool := (.node gPool1p17_pool17Part0161
    gPool1p17_pool17Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0164 : BasePool := (.node gPool1p17_pool17Part0160
    gPool1p17_pool17Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0165 : BasePool := (.leaf ⟨((-2097, -2550, -3546),
    (-2754,
    3825, -1122), (3390, 1530, -3105)), 0,
    2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0166 : BasePool := (.leaf ⟨((2175, -3150, 2970), (3654,
    -447, -3150), (2322, 3654, 2175)), 0, 4, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0167 : BasePool := (.node gPool1p17_pool17Part0165
    gPool1p17_pool17Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0168 : BasePool := (.leaf ⟨((-63, -2466, 4170), (-4710,
    -945, -630), (1134, -4062, -2385)), 0, 4, 9,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0169 : BasePool := (.leaf ⟨((1713, -2034, 4050), (1530,
    4335, 1530), (-4266, 738, 2175)), 0, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0170 : BasePool := (.node gPool1p17_pool17Part0168
    gPool1p17_pool17Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0171 : BasePool := (.node gPool1p17_pool17Part0167
    gPool1p17_pool17Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0172 : BasePool := (.node gPool1p17_pool17Part0164
    gPool1p17_pool17Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0173 : BasePool := (.leaf ⟨((3201, -1818, -3150), (-3582,
    -849, -3150), (630, 4410, -1905)),
    0, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0174 : BasePool := (.leaf ⟨((-2655, -3846, 1278), (-990,
    2097, 4254), (-3930, 2070, -1935)), 0, 6,
    16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0175 : BasePool := (.node gPool1p17_pool17Part0173
    gPool1p17_pool17Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0176 : BasePool := (.leaf ⟨((-255, -3330, -3510), (-1530,
    -3279, 3222), (-4590, 1278, -879)), 0,
    6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0177 : BasePool := (.leaf ⟨((1915, -2180, 3880), (2692,
    3931, 880), (-3544, 1808, 2765)), 1, 1, 6,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0178 : BasePool := (.node gPool1p17_pool17Part0176
    gPool1p17_pool17Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0179 : BasePool := (.node gPool1p17_pool17Part0175
    gPool1p17_pool17Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0180 : BasePool := (.leaf ⟨((-901, -3400, 3332), (-4168,
    -1075, -2224), (2300, -3280,
    -2725)), 1, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0181 : BasePool := (.leaf ⟨((1445, -4420, -1360), (2116,
    -635, 4312), (-4112, -1880,
    1741)), 1, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0182 : BasePool := (.node gPool1p17_pool17Part0180
    gPool1p17_pool17Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0183 : BasePool := (.leaf ⟨((1741, 3280, 3112), (-112,
    3365,
    -3484), (-4520, 1180,
    1285)), 1, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0184 : BasePool := (.leaf ⟨((-4027, 2060, 1736), (-1460,
    955, -4520), (-2264, -4280, -173)),
    1, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0185 : BasePool := (.node gPool1p17_pool17Part0183
    gPool1p17_pool17Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0186 : BasePool := (.node gPool1p17_pool17Part0182
    gPool1p17_pool17Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0187 : BasePool := (.node gPool1p17_pool17Part0179
    gPool1p17_pool17Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0188 : BasePool := (.node gPool1p17_pool17Part0172
    gPool1p17_pool17Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0189 : BasePool := (.node gPool1p17_pool17Part0157
    gPool1p17_pool17Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0190 : BasePool := (.leaf ⟨((1573, 4000, 2236), (4480,
    -845, -1640), (-964, 2600, -3973)), 1, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0191 : BasePool := (.leaf ⟨((-1445, -2720, -3740),
    (-4576,
    275,
    1568), (-668, 4000, -2651)), 1, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0192 : BasePool := (.node gPool1p17_pool17Part0190
    gPool1p17_pool17Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0193 : BasePool := (.leaf ⟨((-2483, 1144, 4000), (-56,
    -4667,
    1300), (4160, 620, 2405)), 1, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0194 : BasePool := (.leaf ⟨((-3323, -3236, -1400), (1564,
    -3077, 3400),
    (-3160, 1880, 3155)), 1, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0195 : BasePool := (.node gPool1p17_pool17Part0193
    gPool1p17_pool17Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0196 : BasePool := (.node gPool1p17_pool17Part0192
    gPool1p17_pool17Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0197 : BasePool := (.leaf ⟨((-4589, 1552, -80), (-80,
    -485,
    -4820), (-1552, -4564, 485)), 1, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0198 : BasePool := (.leaf ⟨((4573, 436, 1540), (-1564,
    227,
    4580),
    (340, -4820, 355)), 1, 4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0199 : BasePool := (.node gPool1p17_pool17Part0197
    gPool1p17_pool17Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0200 : BasePool := (.leaf ⟨((-187, 116, -4840), (884,
    4763,
    80),
    (4760, -880, -205)), 1, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0201 : BasePool := (.leaf ⟨((3043, 3076, -2180), (-2924,
    157, -3860), (-2380,
    3740, 1955)), 1, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0202 : BasePool := (.node gPool1p17_pool17Part0200
    gPool1p17_pool17Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0203 : BasePool := (.node gPool1p17_pool17Part0199
    gPool1p17_pool17Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0204 : BasePool := (.node gPool1p17_pool17Part0196
    gPool1p17_pool17Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0205 : BasePool := (.leaf ⟨((-1715, -3176, 3232), (4520,
    -955, 1460), (-320, 3532, 3301)), 1, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0206 : BasePool := (.leaf ⟨((-3995, 2320, -1460), (-1360,
    563,
    4616), (2380, 4216, 187)), 1, 6, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0207 : BasePool := (.node gPool1p17_pool17Part0205
    gPool1p17_pool17Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0208 : BasePool := (.leaf ⟨((-3155, 920, 3560), (-3656,
    -1285,
    -2908), (392, -4580, 1531)), 4, 2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0209 : BasePool := (.leaf ⟨((-1955, 4316, -1012), (2380,
    1955, 3740),
    (3740, 1012, -2909)), 4, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0210 : BasePool := (.node gPool1p17_pool17Part0208
    gPool1p17_pool17Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0211 : BasePool := (.node gPool1p17_pool17Part0207
    gPool1p17_pool17Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0212 : BasePool := (.leaf ⟨((-2125, -4352, 136), (-4000,
    2011, 1852), (-1720, 700, -4475)), 4, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0213 : BasePool := (.leaf ⟨((3553, 646, -3230), (-2546,
    3553,
    -2090), (2090, 3230, 2945)), 1, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0214 : BasePool := (.node gPool1p17_pool17Part0212
    gPool1p17_pool17Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0215 : BasePool := (.leaf ⟨((-4239, 1230, -1998), (810,
    -3105,
    -3630), (-2202, -3510, 2511)), 0, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0216 : BasePool := (.leaf ⟨((3951, -2790, 282), (-690,
    -495,
    4770),
    (-2718, -3930, -801)), 0, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0217 : BasePool := (.node gPool1p17_pool17Part0215
    gPool1p17_pool17Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0218 : BasePool := (.node gPool1p17_pool17Part0214
    gPool1p17_pool17Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0219 : BasePool := (.node gPool1p17_pool17Part0211
    gPool1p17_pool17Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0220 : BasePool := (.node gPool1p17_pool17Part0204
    gPool1p17_pool17Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0221 : BasePool := (.leaf ⟨((2175, 486,
    4302), (4050, 1473, -2214), (-1530, 4590, 255)), 0, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0222 : BasePool := (.leaf ⟨((4589, -1360, 752),
    (-752, -3995, -2636), (1360, 2380, -3995)), 1, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0223 : BasePool := (.node gPool1p17_pool17Part0221
    gPool1p17_pool17Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0224 : BasePool := (.leaf ⟨((101, -4000, 2732),
    (4832, 275, 224), (-340, 2720, 3995)), 1, 3, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0225 : BasePool := (.leaf ⟨((-1741, -112, 4520), (-3280,
    3365, -1180), (-3112, -3484, -1285)), 1, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0226 : BasePool := (.node gPool1p17_pool17Part0224
    gPool1p17_pool17Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0227 : BasePool := (.node gPool1p17_pool17Part0223
    gPool1p17_pool17Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0228 : BasePool := (.leaf ⟨((-1915, -4072,
    1796), (-4280, 2221, 472), (-1220, -1400, -4475)), 1, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0229 : BasePool := (.leaf ⟨((2831, 3230,
    -2242), (-1558, -1615, -4294), (-3610, 3230, 95)), 1, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0230 : BasePool := (.node gPool1p17_pool17Part0228
    gPool1p17_pool17Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0231 : BasePool := (.leaf ⟨((1121, -4522,
    -1330), (1330, 1615, -4370), (4522, 646, 1615)), 1, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0232 : BasePool := (.leaf ⟨((-1615, 4370, -1330),
    (646, 1615, 4522), (4522, 1330, -1121)), 1, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0233 : BasePool := (.node gPool1p17_pool17Part0231
    gPool1p17_pool17Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0234 : BasePool := (.node gPool1p17_pool17Part0230
    gPool1p17_pool17Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0235 : BasePool := (.node gPool1p17_pool17Part0227
    gPool1p17_pool17Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0236 : BasePool := (.leaf ⟨((-945,
    -3330, 3390), (-4590, -255, -1530), (1230, -3510, -3105)), 0, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0237 : BasePool := (.leaf ⟨((4805, -340,
    -520), (-340, 1955, -4420), (520, 4420, 1915)), 1, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0238 : BasePool := (.node gPool1p17_pool17Part0236
    gPool1p17_pool17Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0239 : BasePool := (.leaf ⟨((-1647, 4554,
    -150), (-3630, -1215, 2970), (2754, 1122, 3825)), 0, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0240 : BasePool := (.leaf ⟨((3393, 2574, -2310),
    (2310, -4095, -1170), (-2574, -282, -4095)), 0, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0241 : BasePool := (.node gPool1p17_pool17Part0239
    gPool1p17_pool17Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0242 : BasePool := (.node gPool1p17_pool17Part0238
    gPool1p17_pool17Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0243 : BasePool := (.leaf ⟨((-495,
    4770, 690), (1578, -495, 4554), (4554, 690, -1503)), 0, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0244 : BasePool := (.leaf ⟨((1309, 2380, 4012),
    (1988, 3485, -2716), (-4220, 2380, -35)), 1, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0245 : BasePool := (.node gPool1p17_pool17Part0243
    gPool1p17_pool17Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0246 : BasePool := (.leaf ⟨((581, 4760, 692),
    (4808, -595, 56), (140, 680, -4795)), 1, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0247 : BasePool := (.leaf ⟨((-355, -4828, -196), (-340,
    221,
    -4828), (4820, -340, -355)), 1, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0248 : BasePool := (.node gPool1p17_pool17Part0246
    gPool1p17_pool17Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0249 : BasePool := (.node gPool1p17_pool17Part0245
    gPool1p17_pool17Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0250 : BasePool := (.node gPool1p17_pool17Part0242
    gPool1p17_pool17Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0251 : BasePool := (.node gPool1p17_pool17Part0235
    gPool1p17_pool17Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0252 : BasePool := (.node gPool1p17_pool17Part0220
    gPool1p17_pool17Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0253 : BasePool := (.node gPool1p17_pool17Part0189
    gPool1p17_pool17Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0254 : BasePool := (.node gPool1p17_pool17Part0126
    gPool1p17_pool17Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0255 : BasePool := (.leaf ⟨((-3995, -2740, 80), (1972,
    -2971, -3280), (1904, -2672, 3565)), 4, 4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0256 : BasePool := (.leaf ⟨((2655, 150, -4050), (2550,
    -3825, 1530), (-3150, -2970, -2175)), 0, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0257 : BasePool := (.node gPool1p17_pool17Part0255
    gPool1p17_pool17Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0258 : BasePool := (.leaf ⟨((-1445, -2720, -3740),
    (-3280,
    3365, -1180), (3260, 2180, -2845)), 1, 0, 13,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0259 : BasePool := (.leaf ⟨((3633, -2970, 1206), (594,
    2415,
    4158), (-3150, -2970, 2175)), 0, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0260 : BasePool := (.node gPool1p17_pool17Part0258
    gPool1p17_pool17Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0261 : BasePool := (.node gPool1p17_pool17Part0257
    gPool1p17_pool17Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0262 : BasePool := (.leaf ⟨((1647, 1890, -4146), (-1146,
    -4095, -2322), (-4410, 1770, -945)), 0, 3,
    16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0263 : BasePool := (.leaf ⟨((-2175, -3150, 2970), (1206,
    -3633, -2970), (4158, -594, 2415)), 0, 4, 5,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0264 : BasePool := (.node gPool1p17_pool17Part0262
    gPool1p17_pool17Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0265 : BasePool := (.leaf ⟨((-2405, 1300, 4000), (620,
    4667,
    -1144), (-4160, -56, -2483)), 1, 5, 13,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0266 : BasePool := (.leaf ⟨((-5, -4708, -1144), (-3740,
    731,
    -2992), (3080, 880, -3635)), 4, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0267 : BasePool := (.node gPool1p17_pool17Part0265
    gPool1p17_pool17Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0268 : BasePool := (.node gPool1p17_pool17Part0264
    gPool1p17_pool17Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0269 : BasePool := (.node gPool1p17_pool17Part0261
    gPool1p17_pool17Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0270 : BasePool := (.leaf ⟨((-4165, 680, -2380), (-2312,
    595, 4216), (884, 4760, -187)), 1,
    3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0271 : BasePool := (.leaf ⟨((3355, 1360, 3220), (-2560,
    3995, 980), (-2380, -2380, 3485)), 1, 0, 3,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0272 : BasePool := (.node gPool1p17_pool17Part0270
    gPool1p17_pool17Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0273 : BasePool := (.leaf ⟨((4737, 990, 234), (234,
    -2145,
    4338), (990, -4230, -2145)), 0, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0274 : BasePool := (.leaf ⟨((-2669, 3808, 1360), (2720,
    485,
    3980), (2992, 2956, -2405)), 1, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0275 : BasePool := (.node gPool1p17_pool17Part0273
    gPool1p17_pool17Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0276 : BasePool := (.node gPool1p17_pool17Part0272
    gPool1p17_pool17Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0277 : BasePool := (.leaf ⟨((1615, -1330, 4370), (3230,
    -2945, -2090), (3230, 3610, -95)), 4, 0, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0278 : BasePool := (.leaf ⟨((1197, 4104, -2280), (-2280,
    2565, 3420), (4104, 228, 2565)), 0, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0279 : BasePool := (.node gPool1p17_pool17Part0277
    gPool1p17_pool17Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0280 : BasePool := (.leaf ⟨((-1071, -2550, 3978), (-1122,
    -3825, -2754), (4590, -1530, 255)), 0, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0281 : BasePool := (.leaf ⟨((1071, 4590, 1122), (-3978,
    255,
    2754), (2550, -1530, 3825)), 0, 3, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0282 : BasePool := (.node gPool1p17_pool17Part0280
    gPool1p17_pool17Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0283 : BasePool := (.node gPool1p17_pool17Part0279
    gPool1p17_pool17Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0284 : BasePool := (.node gPool1p17_pool17Part0276
    gPool1p17_pool17Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0285 : BasePool := (.node gPool1p17_pool17Part0269
    gPool1p17_pool17Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0286 : BasePool := (.leaf ⟨((1071, -1122, 4590), (-2550,
    3825, 1530), (-3978, -2754, 255)),
    0, 1, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0287 : BasePool := (.leaf ⟨((-1377, -714, -4590), (4386,
    1377, -1530), (1530, -4590, 255)), 0, 4,
    0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0288 : BasePool := (.node gPool1p17_pool17Part0286
    gPool1p17_pool17Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0289 : BasePool := (.leaf ⟨((-1377, -1530, 4386), (4590,
    255, 1530), (-714, 4590, 1377)), 0, 3,
    0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0290 : BasePool := (.leaf ⟨((255, 1530, -4590), (-2754,
    3825, 1122), (3978, 2550, 1071)), 0, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0291 : BasePool := (.node gPool1p17_pool17Part0289
    gPool1p17_pool17Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0292 : BasePool := (.node gPool1p17_pool17Part0288
    gPool1p17_pool17Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0293 : BasePool := (.leaf ⟨((255, -1530, 4590), (2754,
    3825,
    1122), (-3978, 2550, 1071)), 0, 2, 0,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0294 : BasePool := (.leaf ⟨((95, -4826, 418), (-4370, 95,
    2090), (-2090, -418, -4351)), 4, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0295 : BasePool := (.node gPool1p17_pool17Part0293
    gPool1p17_pool17Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0296 : BasePool := (.leaf ⟨((2945, -1330, 3610), (-3610,
    -2527, 2014), (1330, -3914, -2527)), 2, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0297 : BasePool := (.leaf ⟨((-95, 2090, -4370), (-4750,
    817,
    494), (950, 4294, 2033)), 3, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0298 : BasePool := (.node gPool1p17_pool17Part0296
    gPool1p17_pool17Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0299 : BasePool := (.node gPool1p17_pool17Part0295
    gPool1p17_pool17Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0300 : BasePool := (.node gPool1p17_pool17Part0292
    gPool1p17_pool17Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0301 : BasePool := (.leaf ⟨((-2033, -4294, 950), (494,
    817,
    4750), (-4370, 2090, 95)), 4, 1, 12,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0302 : BasePool := (.leaf ⟨((495, 1470, -4590), (690,
    4545,
    1530), (4770, -810, 255)), 0, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0303 : BasePool := (.node gPool1p17_pool17Part0301
    gPool1p17_pool17Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0304 : BasePool := (.leaf ⟨((2655, -4050, 150), (-3150,
    -2175, -2970), (2550, 1530, -3825)), 0, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0305 : BasePool := (.leaf ⟨((-2831, 1558, -3610), (3230,
    -1615, -3230), (-2242, -4294, -95)), 2, 4, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0306 : BasePool := (.node gPool1p17_pool17Part0304
    gPool1p17_pool17Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0307 : BasePool := (.node gPool1p17_pool17Part0303
    gPool1p17_pool17Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0308 : BasePool := (.leaf ⟨((3553, -3230, -646), (950,
    95,
    4750), (-3154, -3610, 703)), 2, 2, 6,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0309 : BasePool := (.leaf ⟨((1955, 4420, -340), (4148,
    -1955, -1564), (-1564, 340, -4573)), 3, 3, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0310 : BasePool := (.node gPool1p17_pool17Part0308
    gPool1p17_pool17Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0311 : BasePool := (.leaf ⟨((901, -1768, 4420), (1768,
    4301,
    1360), (-4420, 1360, 1445)), 3, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0312 : BasePool := (.leaf ⟨((3519, -2550, 2142), (2958,
    3825, -306), (-1530, 1530, 4335)), 0, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0313 : BasePool := (.node gPool1p17_pool17Part0311
    gPool1p17_pool17Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0314 : BasePool := (.node gPool1p17_pool17Part0310
    gPool1p17_pool17Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0315 : BasePool := (.node gPool1p17_pool17Part0307
    gPool1p17_pool17Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0316 : BasePool := (.node gPool1p17_pool17Part0300
    gPool1p17_pool17Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0317 : BasePool := (.node gPool1p17_pool17Part0285
    gPool1p17_pool17Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0318 : BasePool := (.leaf ⟨((255, 3510, -3330), (-1530,
    -3105, -3390), (-4590,
    1230, 945)), 0, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0319 : BasePool := (.leaf ⟨((255, 810, -4770), (1530,
    -4545,
    -690), (-4590, -1470,
    -495)), 0, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0320 : BasePool := (.node gPool1p17_pool17Part0318
    gPool1p17_pool17Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0321 : BasePool := (.leaf ⟨((-3043, 476, -3740), (2380,
    -3485, -2380), (-2924,
    -3332, 1955)), 2, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0322 : BasePool := (.leaf ⟨((1955, -4420, 340), (-4148,
    -1955, -1564), (1564, 340,
    -4573)), 2, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0323 : BasePool := (.node gPool1p17_pool17Part0321
    gPool1p17_pool17Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0324 : BasePool := (.node gPool1p17_pool17Part0320
    gPool1p17_pool17Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0325 : BasePool := (.leaf ⟨((595, 3400, -3400), (4760,
    -901,
    -68), (-680,
    -3332, -3451)), 2, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0326 : BasePool := (.leaf ⟨((3043, 3740, -476), (2924,
    -1955, 3332), (2380, -2380,
    -3485)), 3, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0327 : BasePool := (.node gPool1p17_pool17Part0325
    gPool1p17_pool17Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0328 : BasePool := (.leaf ⟨((495, -690, 4770), (-1470,
    4545,
    810), (-4590, -1530,
    255)), 0, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0329 : BasePool := (.leaf ⟨((-3825, 1530, -2550), (-1530,
    -4575, -450), (-2550, 450, 4095)),
    0, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0330 : BasePool := (.node gPool1p17_pool17Part0328
    gPool1p17_pool17Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0331 : BasePool := (.node gPool1p17_pool17Part0327
    gPool1p17_pool17Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0332 : BasePool := (.node gPool1p17_pool17Part0324
    gPool1p17_pool17Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0333 : BasePool := (.leaf ⟨((-3485, 2380, -2380), (3332,
    1955, -2924),
    (-476, -3740, -3043)), 2, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0334 : BasePool := (.leaf ⟨((4165, -2380, 680), (-884,
    -187,
    4760), (-2312,
    -4216, -595)), 4, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0335 : BasePool := (.node gPool1p17_pool17Part0333
    gPool1p17_pool17Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0336 : BasePool := (.leaf ⟨((2363, -3400, -2516), (4216,
    2125, 1088), (340,
    -2720, 3995)), 2, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0337 : BasePool := (.leaf ⟨((595, -680, 4760), (-3400,
    -3451, -68), (3400, -3332,
    -901)), 2, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0338 : BasePool := (.node gPool1p17_pool17Part0336
    gPool1p17_pool17Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0339 : BasePool := (.node gPool1p17_pool17Part0335
    gPool1p17_pool17Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0340 : BasePool := (.leaf ⟨((595, -1640, 4520), (4760,
    845,
    -320), (-680,
    4480, 1715)), 2, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0341 : BasePool := (.leaf ⟨((-4645, 880, -1060), (320,
    4315,
    2180), (1340, 2020,
    -4195)), 3, 0, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0342 : BasePool := (.node gPool1p17_pool17Part0340
    gPool1p17_pool17Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0343 : BasePool := (.leaf ⟨((-2405, -4000, 1300), (2000,
    -2405, -3700), (3700,
    -1300, 2845)), 3, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0344 : BasePool := (.leaf ⟨((-205, 4840, 80), (-3560,
    -205,
    3280), (3280, 80,
    3565)), 3, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0345 : BasePool := (.node gPool1p17_pool17Part0343
    gPool1p17_pool17Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0346 : BasePool := (.node gPool1p17_pool17Part0342
    gPool1p17_pool17Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0347 : BasePool := (.node gPool1p17_pool17Part0339
    gPool1p17_pool17Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0348 : BasePool := (.node gPool1p17_pool17Part0332
    gPool1p17_pool17Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0349 : BasePool := (.leaf ⟨((2245, 3860, -1880), (-340,
    -1955, -4420), (-4280, 2180, -635)), 3, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0350 : BasePool := (.leaf ⟨((-1285, -4580, 920), (-1180,
    -605,
    -4660), (4520, -1460, -955)), 3, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0351 : BasePool := (.node gPool1p17_pool17Part0349
    gPool1p17_pool17Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0352 : BasePool := (.leaf ⟨((4315, -2020, 880), (-2180,
    -4195, 1060), (320, -1340, -4645)), 3, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0353 : BasePool := (.leaf ⟨((2655, 4050, -150), (3150,
    -2175,
    -2970), (-2550, 1530, -3825)), 0, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0354 : BasePool := (.node gPool1p17_pool17Part0352
    gPool1p17_pool17Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0355 : BasePool := (.node gPool1p17_pool17Part0351
    gPool1p17_pool17Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0356 : BasePool := (.leaf ⟨((2395, 4060, -1120),
    (-1540, -355, -4580), (-3920, 2620, 1115)), 2, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0357 : BasePool := (.leaf ⟨((-3245, -520, -3560),
    (1720, -4435, -920), (-3160, -1880, 3155)), 3, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0358 : BasePool := (.node gPool1p17_pool17Part0356
    gPool1p17_pool17Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0359 : BasePool := (.leaf ⟨((-1445, -4540, 880),
    (-3740, 605, -3020), (2720, -1580, -3685)), 3, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0360 : BasePool := (.leaf ⟨((-2245, 340, -4280),
    (-3860, 1955, 2180), (1880, 4420, -635)), 4, 0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0361 : BasePool := (.node gPool1p17_pool17Part0359
    gPool1p17_pool17Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0362 : BasePool := (.node gPool1p17_pool17Part0358
    gPool1p17_pool17Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0363 : BasePool := (.node gPool1p17_pool17Part0355
    gPool1p17_pool17Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0364 : BasePool := (.leaf ⟨((-2845, -3740, 1180), (3260,
    -1445, 3280), (-2180, 2720, 3365)), 4, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0365 : BasePool := (.leaf ⟨((3365, -2720, -2180), (-3280,
    -1445, -3260), (1180, 3740, -2845)), 4, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0366 : BasePool := (.node gPool1p17_pool17Part0364
    gPool1p17_pool17Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0367 : BasePool := (.leaf ⟨((-3035, 2720, -2620), (-2320,
    -3995, -1460), (-2980, 340, 3805)), 4, 0, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0368 : BasePool := (.leaf ⟨((-3355, 2560, 2380), (1360,
    3995, -2380), (-3220, -980, -3485)), 4, 0, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0369 : BasePool := (.node gPool1p17_pool17Part0367
    gPool1p17_pool17Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0370 : BasePool := (.node gPool1p17_pool17Part0366
    gPool1p17_pool17Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0371 : BasePool := (.leaf ⟨((1075, -4720, 200), (-4400,
    -1075, -1720), (1720, 200, -4525)), 4, 0,
    10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0372 : BasePool := (.leaf ⟨((1115, 2620, -3920), (-4580,
    -355, -1540), (-1120, 4060, 2395)), 4, 0, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0373 : BasePool := (.node gPool1p17_pool17Part0371
    gPool1p17_pool17Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0374 : BasePool := (.leaf ⟨((-605, -4660, -1180), (-1460,
    -955, 4520), (-4580, 920, -1285)), 4, 0,
    16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0375 : BasePool := (.leaf ⟨((485, -2720, 3980), (-80,
    3995,
    2740), (-4820, -340, 355)), 3, 0, 3,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0376 : BasePool := (.node gPool1p17_pool17Part0374
    gPool1p17_pool17Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0377 : BasePool := (.node gPool1p17_pool17Part0373
    gPool1p17_pool17Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0378 : BasePool := (.node gPool1p17_pool17Part0370
    gPool1p17_pool17Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0379 : BasePool := (.node gPool1p17_pool17Part0363
    gPool1p17_pool17Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0380 : BasePool := (.node gPool1p17_pool17Part0348
    gPool1p17_pool17Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0381 : BasePool := (.node gPool1p17_pool17Part0317
    gPool1p17_pool17Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0382 : BasePool := (.leaf ⟨((-4645, 1360, -220), (640,
    1445,
    -4580), (-1220, -4420, -1565)), 3, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0383 : BasePool := (.leaf ⟨((35, 2380, -4220), (-1580,
    3995,
    2240),
    (4580, 1360, 805)), 4, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0384 : BasePool := (.node gPool1p17_pool17Part0382
    gPool1p17_pool17Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0385 : BasePool := (.leaf ⟨((1565, -1220, 4420), (-220,
    4645, 1360),
    (-4580, -640, 1445)), 4, 0, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0386 : BasePool := (.leaf ⟨((-1075, 1720, -4400), (-200,
    -4525, -1720),
    (-4720, -200, 1075)), 4, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0387 : BasePool := (.node gPool1p17_pool17Part0385
    gPool1p17_pool17Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0388 : BasePool := (.node gPool1p17_pool17Part0384
    gPool1p17_pool17Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0389 : BasePool := (.leaf ⟨((-4645, -320, -1340), (880,
    -4315,
    -2020), (-1060, -2180, 4195)), 4, 0, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0390 : BasePool := (.leaf ⟨((-955, -920, 4660), (4520,
    1285,
    1180),
    (-1460, 4580, 605)), 4, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0391 : BasePool := (.node gPool1p17_pool17Part0389
    gPool1p17_pool17Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0392 : BasePool := (.leaf ⟨((3995, -2720, 340), (-2320,
    -3035, 2980),
    (-1460, -2620, -3805)), 4, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0393 : BasePool := (.leaf ⟨((-2405, 4160, 620), (1360,
    1445,
    -4420),
    (-3980, -2020, -1885)), 4, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0394 : BasePool := (.node gPool1p17_pool17Part0392
    gPool1p17_pool17Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0395 : BasePool := (.node gPool1p17_pool17Part0391
    gPool1p17_pool17Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0396 : BasePool := (.node gPool1p17_pool17Part0388
    gPool1p17_pool17Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0397 : BasePool := (.leaf ⟨((-4165, 520, -2420),
    (-680, -4795, 140), (-2380, 460, 4195)), 4, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0398 : BasePool := (.leaf ⟨((2385, 1530, -3930), (3714,
    1377, 2790), (1998, -4386, -495)), 0, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0399 : BasePool := (.node gPool1p17_pool17Part0397
    gPool1p17_pool17Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0400 : BasePool := (.leaf ⟨((-3279, -3222, 1530), (-1278,
    -879, -4590), (3330, -3510, -255)), 0, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0401 : BasePool := (.leaf ⟨((-495, 2790, -3930), (-4386,
    1377,
    1530), (1998, 3714, 2385)), 0, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0402 : BasePool := (.node gPool1p17_pool17Part0400
    gPool1p17_pool17Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0403 : BasePool := (.node gPool1p17_pool17Part0399
    gPool1p17_pool17Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0404 : BasePool := (.leaf ⟨((495, 2310, -4230), (126,
    -4257, -2310), (-4818, 126, -495)), 0, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0405 : BasePool := (.leaf ⟨((3105, -3510, 1230), (-1794,
    -2817, -3510), (3258, 1794, -3105)), 0, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0406 : BasePool := (.node gPool1p17_pool17Part0404
    gPool1p17_pool17Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0407 : BasePool := (.leaf ⟨((-1647, 4410, 1146),
    (4146, 945, 2322), (1890, 1770, -4095)), 0, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0408 : BasePool := (.leaf ⟨((-2097, 3546, -2550), (-3390,
    -3105, -1530), (-2754, 1122, 3825)), 0, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0409 : BasePool := (.node gPool1p17_pool17Part0407
    gPool1p17_pool17Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0410 : BasePool := (.node gPool1p17_pool17Part0406
    gPool1p17_pool17Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0411 : BasePool := (.node gPool1p17_pool17Part0403
    gPool1p17_pool17Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0412 : BasePool := (.node gPool1p17_pool17Part0396
    gPool1p17_pool17Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0413 : BasePool := (.leaf ⟨((-1551, 18, -4590), (-4518,
    849,
    1530), (810, 4770, -255)), 0, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0414 : BasePool := (.leaf ⟨((-1377,
    -714, 4590), (3150, 3375, 1470), (-3414, 3402, -495)), 0, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0415 : BasePool := (.node gPool1p17_pool17Part0413
    gPool1p17_pool17Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0416 : BasePool := (.leaf ⟨((4257,
    -2226, 630), (-630, -2385, -4170), (2226, 3582, -2385)), 0, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0417 : BasePool := (.leaf ⟨((609, -4662,
    -1170), (-4338, -1041, 1890), (-2070, 810, -4305)), 0, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0418 : BasePool := (.node gPool1p17_pool17Part0416
    gPool1p17_pool17Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0419 : BasePool := (.node gPool1p17_pool17Part0415
    gPool1p17_pool17Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0420 : BasePool := (.leaf ⟨((-1377, 4386, 1530), (1530,
    1935, -4170), (-4386, -702, -1935)), 0, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0421 : BasePool := (.leaf ⟨((-1935, -4386, -702), (1530,
    -1377, 4386), (-4170, 1530, 1935)), 0, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0422 : BasePool := (.node gPool1p17_pool17Part0420
    gPool1p17_pool17Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0423 : BasePool := (.leaf ⟨((495, -4590, 1470), (-2310,
    1071, 4122), (-4230, -1122, -2079)), 0, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0424 : BasePool := (.leaf ⟨((-2175, 4158, 1206), (2970,
    2415, -2970), (-3150, -594, -3633)), 0, 6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0425 : BasePool := (.node gPool1p17_pool17Part0423
    gPool1p17_pool17Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0426 : BasePool := (.node gPool1p17_pool17Part0422
    gPool1p17_pool17Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0427 : BasePool := (.node gPool1p17_pool17Part0419
    gPool1p17_pool17Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0428 : BasePool := (.leaf ⟨((3105, -3630, -810), (-3510,
    -2511, -2202), (1230, 1998, -4239)), 0, 6,
    10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0429 : BasePool := (.leaf ⟨((-485, 4720, 980), (4480,
    805,
    -1660), (-1780, 740, -4445)), 2, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0430 : BasePool := (.node gPool1p17_pool17Part0428
    gPool1p17_pool17Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0431 : BasePool := (.leaf ⟨((4765, -620, 620), (-620,
    -4805,
    -40), (620, -40, -4805)), 2, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0432 : BasePool := (.leaf ⟨((3875, -2300, 1780), (220,
    -2725, -4000), (2900, 3280, -2075)), 4, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0433 : BasePool := (.node gPool1p17_pool17Part0431
    gPool1p17_pool17Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0434 : BasePool := (.node gPool1p17_pool17Part0430
    gPool1p17_pool17Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0435 : BasePool := (.leaf ⟨((-2725, -2300, 3280), (220,
    3875, 2900), (-4000, 1780, -2075)), 4, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0436 : BasePool := (.leaf ⟨((-2075, -3280, 2900), (-4000,
    2725, 220), (-1780, -2300, -3875)), 4, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0437 : BasePool := (.node gPool1p17_pool17Part0435
    gPool1p17_pool17Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0438 : BasePool := (.leaf ⟨((1521, 3978, -2310), (4578,
    -1071, 1170), (450, -2550, -4095)), 0, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0439 : BasePool := (.leaf ⟨((-2385, -3930, 1530), (-3006,
    2817, 2550), (-2958, 306, -3825)), 0, 1, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0440 : BasePool := (.node gPool1p17_pool17Part0438
    gPool1p17_pool17Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0441 : BasePool := (.node gPool1p17_pool17Part0437
    gPool1p17_pool17Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0442 : BasePool := (.node gPool1p17_pool17Part0434
    gPool1p17_pool17Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0443 : BasePool := (.node gPool1p17_pool17Part0427
    gPool1p17_pool17Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0444 : BasePool := (.node gPool1p17_pool17Part0412
    gPool1p17_pool17Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0445 : BasePool := (.leaf ⟨((-255, -4590, 1530), (2214,
    -1473, -4050), (4302,
    486, 2175)), 0, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0446 : BasePool := (.leaf ⟨((-609, 4338, -2070), (4662,
    1041, 810), (1170, -1890,
    -4305)), 0, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0447 : BasePool := (.node gPool1p17_pool17Part0445
    gPool1p17_pool17Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0448 : BasePool := (.leaf ⟨((927, -3714, 2970), (-810,
    -3105, -3630), (4686, 198,
    -1215)), 0, 1, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0449 : BasePool := (.leaf ⟨((-1377, -4386, -1530),
    (-1530,
    1935, -4170), (4386, -702,
    -1935)), 0, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0450 : BasePool := (.node gPool1p17_pool17Part0448
    gPool1p17_pool17Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0451 : BasePool := (.node gPool1p17_pool17Part0447
    gPool1p17_pool17Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0452 : BasePool := (.leaf ⟨((3681, -2310, -2142), (-3150,
    -2655, -2550),
    (42, 3330, -3519)), 0, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0453 : BasePool := (.leaf ⟨((-1647, -4410, -1146),
    (-4146,
    945, 2322), (-1890,
    1770, -4095)), 0, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0454 : BasePool := (.node gPool1p17_pool17Part0452
    gPool1p17_pool17Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0455 : BasePool := (.leaf ⟨((-81, 4050, -2658), (-150,
    2655,
    4050), (4842,
    150, 81)), 0, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0456 : BasePool := (.leaf ⟨((-1377, 4590, 714), (714,
    945,
    -4698), (-4590, -1230,
    -945)), 0, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0457 : BasePool := (.node gPool1p17_pool17Part0455
    gPool1p17_pool17Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0458 : BasePool := (.node gPool1p17_pool17Part0454
    gPool1p17_pool17Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0459 : BasePool := (.node gPool1p17_pool17Part0451
    gPool1p17_pool17Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0460 : BasePool := (.leaf ⟨((4497, -1530, 954), (-1746,
    -4335,
    1278), (450, -1530, -4575)), 0, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0461 : BasePool := (.leaf ⟨((-2079, 4230, 1122), (-1470,
    495, -4590),
    (-4122, -2310, 1071)), 0, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0462 : BasePool := (.node gPool1p17_pool17Part0460
    gPool1p17_pool17Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0463 : BasePool := (.leaf ⟨((801, 4770, 282), (3930,
    -495,
    -2790),
    (-2718, 690, -3951)), 0, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0464 : BasePool := (.leaf ⟨((-4095, 1770, -1890), (2322,
    945, -4146), (-1146,
    -4410, -1647)), 0, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0465 : BasePool := (.node gPool1p17_pool17Part0463
    gPool1p17_pool17Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0466 : BasePool := (.node gPool1p17_pool17Part0462
    gPool1p17_pool17Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0467 : BasePool := (.leaf ⟨((-2847, 3510, 1746), (2754,
    255,
    3978),
    (2790, 3330, -2145)), 0, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0468 : BasePool := (.leaf ⟨((-1521, 4578, 450), (-3978,
    -1071, -2550),
    (-2310, -1170, 4095)), 0, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0469 : BasePool := (.node gPool1p17_pool17Part0467
    gPool1p17_pool17Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0470 : BasePool := (.leaf ⟨((-1551, 4518, 810), (18,
    -849,
    4770),
    (4590, 1530, 255)), 0, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0471 : BasePool := (.leaf ⟨((2385, 4170, -630), (1134,
    63,
    4710), (4062, -2466,
    -945)), 0, 4, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0472 : BasePool := (.node gPool1p17_pool17Part0470
    gPool1p17_pool17Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0473 : BasePool := (.node gPool1p17_pool17Part0469
    gPool1p17_pool17Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0474 : BasePool := (.node gPool1p17_pool17Part0466
    gPool1p17_pool17Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0475 : BasePool := (.node gPool1p17_pool17Part0459
    gPool1p17_pool17Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0476 : BasePool := (.leaf ⟨((3519, -42, 3330), (2142,
    -3681, -2310), (2550, 3150, -2655)), 0, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0477 : BasePool := (.leaf ⟨((-945, -4590, 1230), (-4710,
    1071,
    378), (-630, -1122, -4671)), 0, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0478 : BasePool := (.node gPool1p17_pool17Part0476
    gPool1p17_pool17Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0479 : BasePool := (.leaf ⟨((-495, -4386, -1998), (-2790,
    -1377, 3714), (-3930, 1530, -2385)), 0, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0480 : BasePool := (.leaf ⟨((-2655, 2550, -3150), (3330,
    3519,
    42), (2310, -2142, -3681)), 0, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0481 : BasePool := (.node gPool1p17_pool17Part0479
    gPool1p17_pool17Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0482 : BasePool := (.node gPool1p17_pool17Part0478
    gPool1p17_pool17Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0483 : BasePool := (.leaf ⟨((-2145, 990, -4230),
    (-4230, -1551, 1782), (-990, 4482, 1551)), 0, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0484 : BasePool := (.leaf ⟨((-495, -2790, 3930), (-690,
    3951, 2718), (-4770, -282, -801)), 0, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0485 : BasePool := (.node gPool1p17_pool17Part0483
    gPool1p17_pool17Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0486 : BasePool := (.leaf ⟨((-2175, -3654, -2322),
    (-3150, -447, 3654), (-2970, 3150, -2175)), 0, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0487 : BasePool := (.leaf ⟨((-1935, 702, -4386),
    (-4170, -1935, 1530), (-1530, 4386, 1377)), 0, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0488 : BasePool := (.node gPool1p17_pool17Part0486
    gPool1p17_pool17Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0489 : BasePool := (.node gPool1p17_pool17Part0485
    gPool1p17_pool17Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0490 : BasePool := (.node gPool1p17_pool17Part0482
    gPool1p17_pool17Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0491 : BasePool := (.leaf ⟨((2175, 3654, -2322), (3150,
    447,
    3654), (2970, -3150, -2175)), 0, 6, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0492 : BasePool := (.leaf ⟨((945,
    -4410, -1770), (-3390, 639, -3402), (3330, 1902, -2961)), 0, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0493 : BasePool := (.node gPool1p17_pool17Part0491
    gPool1p17_pool17Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0494 : BasePool := (.leaf ⟨((2655, 150, 4050), (4050, 81,
    -2658), (-150, 4842, -81)), 0, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0495 : BasePool := (.leaf ⟨((-4335,
    2034, 738), (1530, 1713, 4266), (1530, 4050, -2175)), 0, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0496 : BasePool := (.node gPool1p17_pool17Part0494
    gPool1p17_pool17Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0497 : BasePool := (.node gPool1p17_pool17Part0493
    gPool1p17_pool17Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0498 : BasePool := (.leaf ⟨((3201, -3582, 630), (1818,
    849,
    -4410), (3150, 3150, 1905)), 0, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0499 : BasePool := (.leaf ⟨((1521,
    -2310, 3978), (450, -4095, -2550), (4578, 1170, -1071)), 0, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0500 : BasePool := (.node gPool1p17_pool17Part0498
    gPool1p17_pool17Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0501 : BasePool := (.leaf ⟨((2511,
    3630, 1998), (3510, -3105, 1230), (2202, 810, -4239)), 0, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0502 : BasePool := (.leaf ⟨((-2847, -3510,
    -1746), (-2754, 255, 3978), (-2790, 3330, -2145)), 0, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0503 : BasePool := (.node gPool1p17_pool17Part0501
    gPool1p17_pool17Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0504 : BasePool := (.node gPool1p17_pool17Part0500
    gPool1p17_pool17Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0505 : BasePool := (.node gPool1p17_pool17Part0497
    gPool1p17_pool17Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0506 : BasePool := (.node gPool1p17_pool17Part0490
    gPool1p17_pool17Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0507 : BasePool := (.node gPool1p17_pool17Part0475
    gPool1p17_pool17Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0508 : BasePool := (.node gPool1p17_pool17Part0444
    gPool1p17_pool17Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0509 : BasePool := (.node gPool1p17_pool17Part0381
    gPool1p17_pool17Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17Part0510 : BasePool := (.node gPool1p17_pool17Part0254
    gPool1p17_pool17Part0509)

/-- Generated certificate root. -/
noncomputable def pool17 : BasePool := gPool1p17_pool17Part0510

theorem pool17_ok : poolValid 17 19 dirs17 dirs19 pool17 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
