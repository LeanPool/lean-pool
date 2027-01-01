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
noncomputable abbrev gPool1p17_pool17_part_0000 : BasePool := (.leaf ⟨((1757, 3260, -3124), (1300,
    2845, 3700), (4324, -2180, 157)), 1, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0001 : BasePool := (.leaf ⟨((-2725, -220, -4000), (4004,
    5,
    -2728), (128, -4840, 179)), 1, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0002 : BasePool := (.node gPool1p17_pool17_part_0000
    gPool1p17_pool17_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0003 : BasePool := (.leaf ⟨((-4195, 2420, 140), (1796,
    2915,
    3428), (1628, 3020, -3421)), 1, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0004 : BasePool := (.leaf ⟨((3155, 1880, -3160), (2296,
    2245, 3628),
    (2872, -3860, 571)), 1, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0005 : BasePool := (.node gPool1p17_pool17_part_0003
    gPool1p17_pool17_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0006 : BasePool := (.node gPool1p17_pool17_part_0002
    gPool1p17_pool17_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0007 : BasePool := (.leaf ⟨((1477, 3640, 2836), (-3080,
    2995,
    -2240), (-3436, -1120, 3227)), 1, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0008 : BasePool := (.leaf ⟨((-955, 4280, 2060), (-136,
    -2125, 4352),
    (4748, 800, 539)), 1, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0009 : BasePool := (.node gPool1p17_pool17_part_0007
    gPool1p17_pool17_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0010 : BasePool := (.leaf ⟨((-763, 3740, 2984), (-4580,
    -1445, 640),
    (1384, -2720, 3763)), 1, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0011 : BasePool := (.leaf ⟨((1123, 4420, 1636), (-1780,
    1955, -4060), (-4364,
    340, 2077)), 1, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0012 : BasePool := (.node gPool1p17_pool17_part_0010
    gPool1p17_pool17_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0013 : BasePool := (.node gPool1p17_pool17_part_0009
    gPool1p17_pool17_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0014 : BasePool := (.node gPool1p17_pool17_part_0006
    gPool1p17_pool17_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0015 : BasePool := (.leaf ⟨((-955, 920, -4660), (1544,
    -4435,
    -1192), (-4492, -1720, 581)), 1, 3, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0016 : BasePool := (.leaf ⟨((-2203, -3280, 2804), (-3920,
    205, -2840),
    (1804, -3560, -2747)), 1, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0017 : BasePool := (.node gPool1p17_pool17_part_0015
    gPool1p17_pool17_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0018 : BasePool := (.leaf ⟨((-1075, -1720, 4400), (3656,
    2555,
    1892), (-2992, 3740, 731)), 1, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0019 : BasePool := (.leaf ⟨((-3421, 3020, 1628), (3428,
    2915, 1796),
    (140, 2420, -4195)), 1, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0020 : BasePool := (.node gPool1p17_pool17_part_0018
    gPool1p17_pool17_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0021 : BasePool := (.node gPool1p17_pool17_part_0017
    gPool1p17_pool17_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0022 : BasePool := (.leaf ⟨((-4261, 2000, 1148), (-752,
    1075,
    -4664), (-2180, -4280, -635)), 1, 3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0023 : BasePool := (.leaf ⟨((485, -4480, -1780), (-3616,
    845,
    -3112), (3188, 1640, -3259)), 1, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0024 : BasePool := (.node gPool1p17_pool17_part_0022
    gPool1p17_pool17_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0025 : BasePool := (.leaf ⟨((-187, -4840, 116), (4760,
    -205,
    -880), (884, 80, 4763)), 1, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0026 : BasePool := (.leaf ⟨((-1309, -4660, 212), (-2788,
    605, -3916),
    (3740, -1180, -2845)), 1, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0027 : BasePool := (.node gPool1p17_pool17_part_0025
    gPool1p17_pool17_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0028 : BasePool := (.node gPool1p17_pool17_part_0024
    gPool1p17_pool17_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0029 : BasePool := (.node gPool1p17_pool17_part_0021
    gPool1p17_pool17_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0030 : BasePool := (.node gPool1p17_pool17_part_0014
    gPool1p17_pool17_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0031 : BasePool := (.leaf ⟨((-1939, 4352,
    -880), (4160, 1445, -2020), (-1552, -1564, -4315)), 1, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0032 : BasePool := (.leaf ⟨((-283, -4756, -880),
    (4244, -667, 2240), (-2320, -640, 4205)), 1, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0033 : BasePool := (.node gPool1p17_pool17_part_0031
    gPool1p17_pool17_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0034 : BasePool := (.leaf ⟨((-4435, 1880, -520),
    (1928, 4421, -460), (296, -628, -4795)), 1, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0035 : BasePool := (.leaf ⟨((1613, -3784, -2560), (4216,
    187, 2380), (-1760, -3020, 3355)), 1, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0036 : BasePool := (.node gPool1p17_pool17_part_0034
    gPool1p17_pool17_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0037 : BasePool := (.node gPool1p17_pool17_part_0033
    gPool1p17_pool17_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0038 : BasePool := (.leaf ⟨((595, -4760, -680),
    (2632, -251, 4060), (-4024, -868, 2555)), 1, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0039 : BasePool := (.leaf ⟨((-4061, 2548, 700), (700,
    2275, -4220), (-2548, -3436, -2275)), 1, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0040 : BasePool := (.node gPool1p17_pool17_part_0038
    gPool1p17_pool17_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0041 : BasePool := (.leaf ⟨((-3397, 2996, -1720),
    (-1396, -3397, -3160), (-3160, -1720, 3245)), 1, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0042 : BasePool := (.leaf ⟨((-901, -4732, -520),
    (-4420, 635, 1880), (-1768, 824, -4435)), 1, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0043 : BasePool := (.node gPool1p17_pool17_part_0041
    gPool1p17_pool17_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0044 : BasePool := (.node gPool1p17_pool17_part_0040
    gPool1p17_pool17_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0045 : BasePool := (.node gPool1p17_pool17_part_0037
    gPool1p17_pool17_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0046 : BasePool := (.leaf ⟨((-3859, 2912, 320), (2720,
    3365,
    2180), (1088, 1916, -4315)), 1, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0047 : BasePool := (.leaf ⟨((-901,
    3068, -3640), (4420, 1915, 520), (1768, -3224, -3155)), 1, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0048 : BasePool := (.node gPool1p17_pool17_part_0046
    gPool1p17_pool17_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0049 : BasePool := (.leaf ⟨((-4315,
    2144, -508), (-320, -1715, -4520), (-2180, -3992, 1669)), 1, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0050 : BasePool := (.leaf ⟨((-485, 4564,
    1552), (4820, 485, 80), (-80, 1552, -4589)), 1, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0051 : BasePool := (.node gPool1p17_pool17_part_0049
    gPool1p17_pool17_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0052 : BasePool := (.node gPool1p17_pool17_part_0048
    gPool1p17_pool17_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0053 : BasePool := (.leaf ⟨((4205,
    -1264, 2048), (880, 4645, 1060), (-2240, -548, 4261)), 1, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0054 : BasePool := (.leaf ⟨((2405, -2956,
    -2992), (-3980, -485, -2720), (1360, 3808, -2669)), 1, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0055 : BasePool := (.node gPool1p17_pool17_part_0053
    gPool1p17_pool17_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0056 : BasePool := (.leaf ⟨((1285,
    -2012, 4216), (-1180, 4091, 2312), (-4520, -1640, 595)), 1, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0057 : BasePool := (.leaf ⟨((-3635, 2992,
    1144), (-880, 731, -4708), (-3080, -3740, -5)), 1, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0058 : BasePool := (.node gPool1p17_pool17_part_0056
    gPool1p17_pool17_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0059 : BasePool := (.node gPool1p17_pool17_part_0055
    gPool1p17_pool17_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0060 : BasePool := (.node gPool1p17_pool17_part_0052
    gPool1p17_pool17_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0061 : BasePool := (.node gPool1p17_pool17_part_0045
    gPool1p17_pool17_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0062 : BasePool := (.node gPool1p17_pool17_part_0030
    gPool1p17_pool17_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0063 : BasePool := (.leaf ⟨((-275, 4576, -1568), (2720,
    1445, 3740), (4000, -668, -2651)), 1, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0064 : BasePool := (.leaf ⟨((1445, 4112, -2116), (-1360,
    -1741, -4312), (-4420, 1880, 635)), 1, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0065 : BasePool := (.node gPool1p17_pool17_part_0063
    gPool1p17_pool17_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0066 : BasePool := (.leaf ⟨((-733, 4156, 2380), (1844,
    2467,
    -3740), (-4420, 340, -1955)), 4, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0067 : BasePool := (.leaf ⟨((4709, -1088, 340), (-800,
    -2125, 4280), (-812, -4216, -2245)), 4, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0068 : BasePool := (.node gPool1p17_pool17_part_0066
    gPool1p17_pool17_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0069 : BasePool := (.node gPool1p17_pool17_part_0065
    gPool1p17_pool17_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0070 : BasePool := (.leaf ⟨((-1619, 2408, -3880), (4280,
    -635, -2180), (-1592, -4156, -1915)), 4,
    1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0071 : BasePool := (.leaf ⟨((3565, -3280, 80), (-2672,
    -2971, -2740), (1904, 1972, -3995)), 4, 1, 9,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0072 : BasePool := (.node gPool1p17_pool17_part_0070
    gPool1p17_pool17_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0073 : BasePool := (.leaf ⟨((-221, -4828, -340), (-3820,
    -35, 2980), (-2972, 404, -3805)), 4, 1, 9,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0074 : BasePool := (.leaf ⟨((485, -4820, -80), (-212, 59,
    -4840), (4816, 488, -205)), 4, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0075 : BasePool := (.node gPool1p17_pool17_part_0073
    gPool1p17_pool17_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0076 : BasePool := (.node gPool1p17_pool17_part_0072
    gPool1p17_pool17_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0077 : BasePool := (.node gPool1p17_pool17_part_0069
    gPool1p17_pool17_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0078 : BasePool := (.leaf ⟨((251, -4760, 868), (2632,
    -595,
    -4024), (4060, 680, 2555)), 4,
    2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0079 : BasePool := (.leaf ⟨((-4253, 1460, -1804), (-2180,
    -3805, 2060), (-796, 2620, 3997)), 4, 2, 5,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0080 : BasePool := (.node gPool1p17_pool17_part_0078
    gPool1p17_pool17_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0081 : BasePool := (.leaf ⟨((4589, -80, 1552), (1552,
    485,
    -4564), (-80, 4820, 485)), 4, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0082 : BasePool := (.leaf ⟨((-2845, 1180, -3740), (3916,
    605, -2788), (-212, -4660, -1309)), 4, 3, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0083 : BasePool := (.node gPool1p17_pool17_part_0081
    gPool1p17_pool17_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0084 : BasePool := (.node gPool1p17_pool17_part_0080
    gPool1p17_pool17_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0085 : BasePool := (.leaf ⟨((3805, -2980, -340), (404,
    -35,
    4828), (-2972, -3820, 221)), 4, 3, 1,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0086 : BasePool := (.leaf ⟨((3101, 3220, -1868), (3332,
    -3485, -476), (-1660, -980, -4445)), 4, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0087 : BasePool := (.node gPool1p17_pool17_part_0085
    gPool1p17_pool17_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0088 : BasePool := (.leaf ⟨((731, -3740, 2992), (1892,
    -2555, -3656), (4400, 1720, 1075)), 4, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0089 : BasePool := (.leaf ⟨((901, 2300, -4168), (3332,
    2725,
    2224), (3400, -3280, -1075)), 4, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0090 : BasePool := (.node gPool1p17_pool17_part_0088
    gPool1p17_pool17_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0091 : BasePool := (.node gPool1p17_pool17_part_0087
    gPool1p17_pool17_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0092 : BasePool := (.node gPool1p17_pool17_part_0084
    gPool1p17_pool17_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0093 : BasePool := (.node gPool1p17_pool17_part_0077
    gPool1p17_pool17_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0094 : BasePool := (.leaf ⟨((3451, -1540, 3032), (-3332,
    -2395, 2576), (680, -3920,
    -2765)), 4, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0095 : BasePool := (.leaf ⟨((-3995, 80, -2740), (-1904,
    -3565, 2672), (-1972, 3280,
    2971)), 4, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0096 : BasePool := (.node gPool1p17_pool17_part_0094
    gPool1p17_pool17_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0097 : BasePool := (.leaf ⟨((-4301, 920, -2032), (1768,
    -1285, -4324), (-1360,
    -4580, 805)), 4, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0098 : BasePool := (.leaf ⟨((-595, 3880, -2840), (-4216,
    955, 2188), (2312, 2740,
    3259)), 4, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0099 : BasePool := (.node gPool1p17_pool17_part_0097
    gPool1p17_pool17_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0100 : BasePool := (.node gPool1p17_pool17_part_0096
    gPool1p17_pool17_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0101 : BasePool := (.leaf ⟨((2555, 4060, -680), (868,
    251,
    4760), (4024,
    -2632, -595)), 4, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0102 : BasePool := (.leaf ⟨((2405, -3440, -2420), (4112,
    2509, 520), (884, -2312,
    4165)), 4, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0103 : BasePool := (.node gPool1p17_pool17_part_0101
    gPool1p17_pool17_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0104 : BasePool := (.leaf ⟨((-4403, 1904, 680), (-496,
    -2597, 4060), (1960, 3620,
    2555)), 4, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0105 : BasePool := (.leaf ⟨((3875, -2900, 220), (772,
    1379,
    4580), (-2804, -3628, 1565)),
    4, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0106 : BasePool := (.node gPool1p17_pool17_part_0104
    gPool1p17_pool17_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0107 : BasePool := (.node gPool1p17_pool17_part_0103
    gPool1p17_pool17_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0108 : BasePool := (.node gPool1p17_pool17_part_0100
    gPool1p17_pool17_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0109 : BasePool := (.leaf ⟨((-2245, -2840, 3220), (-4232,
    851, -2200),
    (724, -3832, -2875)), 4, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0110 : BasePool := (.leaf ⟨((1811, -2048, 4000), (4480,
    485,
    -1780), (352,
    4364, 2075)), 4, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0111 : BasePool := (.node gPool1p17_pool17_part_0109
    gPool1p17_pool17_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0112 : BasePool := (.leaf ⟨((-845, -4000, 2600), (4480,
    -1573, -964), (1640,
    2236, 3973)), 4, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0113 : BasePool := (.leaf ⟨((3685, -3124, 368), (3020,
    3355,
    -1760), (880, 1568,
    4499)), 4, 5, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0114 : BasePool := (.node gPool1p17_pool17_part_0112
    gPool1p17_pool17_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0115 : BasePool := (.node gPool1p17_pool17_part_0111
    gPool1p17_pool17_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0116 : BasePool := (.leaf ⟨((1885, 3164, -3148), (-3980,
    -355, -2740),
    (-2020, 3652, 2461)), 4, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0117 : BasePool := (.leaf ⟨((485, -3188, 3616), (1780,
    -3259, -3112), (4480,
    1640, 845)), 4, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0118 : BasePool := (.node gPool1p17_pool17_part_0116
    gPool1p17_pool17_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0119 : BasePool := (.leaf ⟨((3995, -2144, 1708), (2720,
    3475, -2000), (-340,
    2608, 4069)), 4, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0120 : BasePool := (.leaf ⟨((-3805, 2740, -1220), (2980,
    3677, -1036), (340, -1564,
    -4573)), 4, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0121 : BasePool := (.node gPool1p17_pool17_part_0119
    gPool1p17_pool17_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0122 : BasePool := (.node gPool1p17_pool17_part_0118
    gPool1p17_pool17_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0123 : BasePool := (.node gPool1p17_pool17_part_0115
    gPool1p17_pool17_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0124 : BasePool := (.node gPool1p17_pool17_part_0108
    gPool1p17_pool17_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0125 : BasePool := (.node gPool1p17_pool17_part_0093
    gPool1p17_pool17_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0126 : BasePool := (.node gPool1p17_pool17_part_0062
    gPool1p17_pool17_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0127 : BasePool := (.leaf ⟨((3245, -2552,
    2536), (-3160, -389, 3652), (-1720, -4100, -1925)), 4, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0128 : BasePool := (.leaf ⟨((3475, -2608,
    2144), (2000, 4069, 1708), (-2720, -340, 3995)), 4, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0129 : BasePool := (.node gPool1p17_pool17_part_0127
    gPool1p17_pool17_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0130 : BasePool := (.leaf ⟨((-1445,
    -4540, -880), (4420, -1627, 1136), (-1360, -464, 4627)), 4, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0131 : BasePool := (.leaf ⟨((2565, 3420,
    2280), (-3876, 2907, 0), (-1368, -1824, 4275)), 0, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0132 : BasePool := (.node gPool1p17_pool17_part_0130
    gPool1p17_pool17_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0133 : BasePool := (.node gPool1p17_pool17_part_0129
    gPool1p17_pool17_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0134 : BasePool := (.leaf ⟨((-945,
    -4410, -1770), (-630, 1905, -4410), (4710, -630, -945)), 0, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0135 : BasePool := (.leaf ⟨((3451, 3400,
    -68), (680, -595, 4760), (3332, -3400, -901)), 1, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0136 : BasePool := (.node gPool1p17_pool17_part_0134
    gPool1p17_pool17_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0137 : BasePool := (.leaf ⟨((-4165, 1496,
    -1972), (680, 4403, 1904), (2380, 1360, -3995)), 1, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0138 : BasePool := (.leaf ⟨((4095, -1770, -1890),
    (2310, 4095, 1170), (1170, -1890, 4305)), 0, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0139 : BasePool := (.node gPool1p17_pool17_part_0137
    gPool1p17_pool17_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0140 : BasePool := (.node gPool1p17_pool17_part_0136
    gPool1p17_pool17_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0141 : BasePool := (.node gPool1p17_pool17_part_0133
    gPool1p17_pool17_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0142 : BasePool := (.leaf ⟨((-1285, -920, -4580), (-4520,
    -955, 1460), (-1180, 4660, -605)), 4, 0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0143 : BasePool := (.leaf ⟨((595, 4520, 1640), (-680,
    1715,
    -4480), (-4760, 320, 845)), 4, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0144 : BasePool := (.node gPool1p17_pool17_part_0142
    gPool1p17_pool17_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0145 : BasePool := (.leaf ⟨((4335, -2070, 630), (1530,
    1935,
    -4170), (1530, 3930, 2385)), 0, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0146 : BasePool := (.leaf ⟨((-3565,
    -3280, 80), (-80, 205, 4840), (-3280, 3560, -205)), 1, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0147 : BasePool := (.node gPool1p17_pool17_part_0145
    gPool1p17_pool17_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0148 : BasePool := (.node gPool1p17_pool17_part_0144
    gPool1p17_pool17_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0149 : BasePool := (.leaf ⟨((-1565, 4420, -1220), (-4580,
    -1445, 640), (220, 1360, 4645)), 1, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0150 : BasePool := (.leaf ⟨((-2245,
    3220, -2840), (-3820, -35, 2980), (1960, 3620, 2555)), 4, 0, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0151 : BasePool := (.node gPool1p17_pool17_part_0149
    gPool1p17_pool17_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0152 : BasePool := (.leaf ⟨((-595,
    -2840, 3880), (4760, 205, 880), (-680, 3920, 2765)), 4, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0153 : BasePool := (.leaf ⟨((3825, 2466,
    -1662), (2550, -4113, -234), (-1530, -690, -4545)), 0, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0154 : BasePool := (.node gPool1p17_pool17_part_0152
    gPool1p17_pool17_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0155 : BasePool := (.node gPool1p17_pool17_part_0151
    gPool1p17_pool17_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0156 : BasePool := (.node gPool1p17_pool17_part_0148
    gPool1p17_pool17_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0157 : BasePool := (.node gPool1p17_pool17_part_0141
    gPool1p17_pool17_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0158 : BasePool := (.leaf ⟨((495, -4590, 1470), (4770,
    255,
    -810), (690, 1530, 4545)), 0, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0159 : BasePool := (.leaf ⟨((-2405, -2000, 3700), (4000,
    -2405, 1300), (1300, 3700, 2845)), 1, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0160 : BasePool := (.node gPool1p17_pool17_part_0158
    gPool1p17_pool17_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0161 : BasePool := (.leaf ⟨((2817, -1794, -3510), (-3510,
    -3105, -1230), (-1794, 3258, -3105)), 0, 1, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0162 : BasePool := (.leaf ⟨((-3825, -2550, -1530),
    (-2286,
    927, 4170), (-1902, 4014, -1935)), 0, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0163 : BasePool := (.node gPool1p17_pool17_part_0161
    gPool1p17_pool17_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0164 : BasePool := (.node gPool1p17_pool17_part_0160
    gPool1p17_pool17_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0165 : BasePool := (.leaf ⟨((-2097, -2550, -3546),
    (-2754,
    3825, -1122), (3390, 1530, -3105)), 0,
    2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0166 : BasePool := (.leaf ⟨((2175, -3150, 2970), (3654,
    -447, -3150), (2322, 3654, 2175)), 0, 4, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0167 : BasePool := (.node gPool1p17_pool17_part_0165
    gPool1p17_pool17_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0168 : BasePool := (.leaf ⟨((-63, -2466, 4170), (-4710,
    -945, -630), (1134, -4062, -2385)), 0, 4, 9,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0169 : BasePool := (.leaf ⟨((1713, -2034, 4050), (1530,
    4335, 1530), (-4266, 738, 2175)), 0, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0170 : BasePool := (.node gPool1p17_pool17_part_0168
    gPool1p17_pool17_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0171 : BasePool := (.node gPool1p17_pool17_part_0167
    gPool1p17_pool17_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0172 : BasePool := (.node gPool1p17_pool17_part_0164
    gPool1p17_pool17_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0173 : BasePool := (.leaf ⟨((3201, -1818, -3150), (-3582,
    -849, -3150), (630, 4410, -1905)),
    0, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0174 : BasePool := (.leaf ⟨((-2655, -3846, 1278), (-990,
    2097, 4254), (-3930, 2070, -1935)), 0, 6,
    16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0175 : BasePool := (.node gPool1p17_pool17_part_0173
    gPool1p17_pool17_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0176 : BasePool := (.leaf ⟨((-255, -3330, -3510), (-1530,
    -3279, 3222), (-4590, 1278, -879)), 0,
    6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0177 : BasePool := (.leaf ⟨((1915, -2180, 3880), (2692,
    3931, 880), (-3544, 1808, 2765)), 1, 1, 6,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0178 : BasePool := (.node gPool1p17_pool17_part_0176
    gPool1p17_pool17_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0179 : BasePool := (.node gPool1p17_pool17_part_0175
    gPool1p17_pool17_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0180 : BasePool := (.leaf ⟨((-901, -3400, 3332), (-4168,
    -1075, -2224), (2300, -3280,
    -2725)), 1, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0181 : BasePool := (.leaf ⟨((1445, -4420, -1360), (2116,
    -635, 4312), (-4112, -1880,
    1741)), 1, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0182 : BasePool := (.node gPool1p17_pool17_part_0180
    gPool1p17_pool17_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0183 : BasePool := (.leaf ⟨((1741, 3280, 3112), (-112,
    3365,
    -3484), (-4520, 1180,
    1285)), 1, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0184 : BasePool := (.leaf ⟨((-4027, 2060, 1736), (-1460,
    955, -4520), (-2264, -4280, -173)),
    1, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0185 : BasePool := (.node gPool1p17_pool17_part_0183
    gPool1p17_pool17_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0186 : BasePool := (.node gPool1p17_pool17_part_0182
    gPool1p17_pool17_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0187 : BasePool := (.node gPool1p17_pool17_part_0179
    gPool1p17_pool17_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0188 : BasePool := (.node gPool1p17_pool17_part_0172
    gPool1p17_pool17_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0189 : BasePool := (.node gPool1p17_pool17_part_0157
    gPool1p17_pool17_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0190 : BasePool := (.leaf ⟨((1573, 4000, 2236), (4480,
    -845, -1640), (-964, 2600, -3973)), 1, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0191 : BasePool := (.leaf ⟨((-1445, -2720, -3740),
    (-4576,
    275,
    1568), (-668, 4000, -2651)), 1, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0192 : BasePool := (.node gPool1p17_pool17_part_0190
    gPool1p17_pool17_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0193 : BasePool := (.leaf ⟨((-2483, 1144, 4000), (-56,
    -4667,
    1300), (4160, 620, 2405)), 1, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0194 : BasePool := (.leaf ⟨((-3323, -3236, -1400), (1564,
    -3077, 3400),
    (-3160, 1880, 3155)), 1, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0195 : BasePool := (.node gPool1p17_pool17_part_0193
    gPool1p17_pool17_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0196 : BasePool := (.node gPool1p17_pool17_part_0192
    gPool1p17_pool17_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0197 : BasePool := (.leaf ⟨((-4589, 1552, -80), (-80,
    -485,
    -4820), (-1552, -4564, 485)), 1, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0198 : BasePool := (.leaf ⟨((4573, 436, 1540), (-1564,
    227,
    4580),
    (340, -4820, 355)), 1, 4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0199 : BasePool := (.node gPool1p17_pool17_part_0197
    gPool1p17_pool17_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0200 : BasePool := (.leaf ⟨((-187, 116, -4840), (884,
    4763,
    80),
    (4760, -880, -205)), 1, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0201 : BasePool := (.leaf ⟨((3043, 3076, -2180), (-2924,
    157, -3860), (-2380,
    3740, 1955)), 1, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0202 : BasePool := (.node gPool1p17_pool17_part_0200
    gPool1p17_pool17_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0203 : BasePool := (.node gPool1p17_pool17_part_0199
    gPool1p17_pool17_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0204 : BasePool := (.node gPool1p17_pool17_part_0196
    gPool1p17_pool17_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0205 : BasePool := (.leaf ⟨((-1715, -3176, 3232), (4520,
    -955, 1460), (-320, 3532, 3301)), 1, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0206 : BasePool := (.leaf ⟨((-3995, 2320, -1460), (-1360,
    563,
    4616), (2380, 4216, 187)), 1, 6, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0207 : BasePool := (.node gPool1p17_pool17_part_0205
    gPool1p17_pool17_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0208 : BasePool := (.leaf ⟨((-3155, 920, 3560), (-3656,
    -1285,
    -2908), (392, -4580, 1531)), 4, 2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0209 : BasePool := (.leaf ⟨((-1955, 4316, -1012), (2380,
    1955, 3740),
    (3740, 1012, -2909)), 4, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0210 : BasePool := (.node gPool1p17_pool17_part_0208
    gPool1p17_pool17_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0211 : BasePool := (.node gPool1p17_pool17_part_0207
    gPool1p17_pool17_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0212 : BasePool := (.leaf ⟨((-2125, -4352, 136), (-4000,
    2011, 1852), (-1720, 700, -4475)), 4, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0213 : BasePool := (.leaf ⟨((3553, 646, -3230), (-2546,
    3553,
    -2090), (2090, 3230, 2945)), 1, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0214 : BasePool := (.node gPool1p17_pool17_part_0212
    gPool1p17_pool17_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0215 : BasePool := (.leaf ⟨((-4239, 1230, -1998), (810,
    -3105,
    -3630), (-2202, -3510, 2511)), 0, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0216 : BasePool := (.leaf ⟨((3951, -2790, 282), (-690,
    -495,
    4770),
    (-2718, -3930, -801)), 0, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0217 : BasePool := (.node gPool1p17_pool17_part_0215
    gPool1p17_pool17_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0218 : BasePool := (.node gPool1p17_pool17_part_0214
    gPool1p17_pool17_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0219 : BasePool := (.node gPool1p17_pool17_part_0211
    gPool1p17_pool17_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0220 : BasePool := (.node gPool1p17_pool17_part_0204
    gPool1p17_pool17_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0221 : BasePool := (.leaf ⟨((2175, 486,
    4302), (4050, 1473, -2214), (-1530, 4590, 255)), 0, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0222 : BasePool := (.leaf ⟨((4589, -1360, 752),
    (-752, -3995, -2636), (1360, 2380, -3995)), 1, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0223 : BasePool := (.node gPool1p17_pool17_part_0221
    gPool1p17_pool17_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0224 : BasePool := (.leaf ⟨((101, -4000, 2732),
    (4832, 275, 224), (-340, 2720, 3995)), 1, 3, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0225 : BasePool := (.leaf ⟨((-1741, -112, 4520), (-3280,
    3365, -1180), (-3112, -3484, -1285)), 1, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0226 : BasePool := (.node gPool1p17_pool17_part_0224
    gPool1p17_pool17_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0227 : BasePool := (.node gPool1p17_pool17_part_0223
    gPool1p17_pool17_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0228 : BasePool := (.leaf ⟨((-1915, -4072,
    1796), (-4280, 2221, 472), (-1220, -1400, -4475)), 1, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0229 : BasePool := (.leaf ⟨((2831, 3230,
    -2242), (-1558, -1615, -4294), (-3610, 3230, 95)), 1, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0230 : BasePool := (.node gPool1p17_pool17_part_0228
    gPool1p17_pool17_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0231 : BasePool := (.leaf ⟨((1121, -4522,
    -1330), (1330, 1615, -4370), (4522, 646, 1615)), 1, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0232 : BasePool := (.leaf ⟨((-1615, 4370, -1330),
    (646, 1615, 4522), (4522, 1330, -1121)), 1, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0233 : BasePool := (.node gPool1p17_pool17_part_0231
    gPool1p17_pool17_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0234 : BasePool := (.node gPool1p17_pool17_part_0230
    gPool1p17_pool17_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0235 : BasePool := (.node gPool1p17_pool17_part_0227
    gPool1p17_pool17_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0236 : BasePool := (.leaf ⟨((-945,
    -3330, 3390), (-4590, -255, -1530), (1230, -3510, -3105)), 0, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0237 : BasePool := (.leaf ⟨((4805, -340,
    -520), (-340, 1955, -4420), (520, 4420, 1915)), 1, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0238 : BasePool := (.node gPool1p17_pool17_part_0236
    gPool1p17_pool17_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0239 : BasePool := (.leaf ⟨((-1647, 4554,
    -150), (-3630, -1215, 2970), (2754, 1122, 3825)), 0, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0240 : BasePool := (.leaf ⟨((3393, 2574, -2310),
    (2310, -4095, -1170), (-2574, -282, -4095)), 0, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0241 : BasePool := (.node gPool1p17_pool17_part_0239
    gPool1p17_pool17_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0242 : BasePool := (.node gPool1p17_pool17_part_0238
    gPool1p17_pool17_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0243 : BasePool := (.leaf ⟨((-495,
    4770, 690), (1578, -495, 4554), (4554, 690, -1503)), 0, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0244 : BasePool := (.leaf ⟨((1309, 2380, 4012),
    (1988, 3485, -2716), (-4220, 2380, -35)), 1, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0245 : BasePool := (.node gPool1p17_pool17_part_0243
    gPool1p17_pool17_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0246 : BasePool := (.leaf ⟨((581, 4760, 692),
    (4808, -595, 56), (140, 680, -4795)), 1, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0247 : BasePool := (.leaf ⟨((-355, -4828, -196), (-340,
    221,
    -4828), (4820, -340, -355)), 1, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0248 : BasePool := (.node gPool1p17_pool17_part_0246
    gPool1p17_pool17_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0249 : BasePool := (.node gPool1p17_pool17_part_0245
    gPool1p17_pool17_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0250 : BasePool := (.node gPool1p17_pool17_part_0242
    gPool1p17_pool17_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0251 : BasePool := (.node gPool1p17_pool17_part_0235
    gPool1p17_pool17_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0252 : BasePool := (.node gPool1p17_pool17_part_0220
    gPool1p17_pool17_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0253 : BasePool := (.node gPool1p17_pool17_part_0189
    gPool1p17_pool17_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0254 : BasePool := (.node gPool1p17_pool17_part_0126
    gPool1p17_pool17_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0255 : BasePool := (.leaf ⟨((-3995, -2740, 80), (1972,
    -2971, -3280), (1904, -2672, 3565)), 4, 4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0256 : BasePool := (.leaf ⟨((2655, 150, -4050), (2550,
    -3825, 1530), (-3150, -2970, -2175)), 0, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0257 : BasePool := (.node gPool1p17_pool17_part_0255
    gPool1p17_pool17_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0258 : BasePool := (.leaf ⟨((-1445, -2720, -3740),
    (-3280,
    3365, -1180), (3260, 2180, -2845)), 1, 0, 13,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0259 : BasePool := (.leaf ⟨((3633, -2970, 1206), (594,
    2415,
    4158), (-3150, -2970, 2175)), 0, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0260 : BasePool := (.node gPool1p17_pool17_part_0258
    gPool1p17_pool17_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0261 : BasePool := (.node gPool1p17_pool17_part_0257
    gPool1p17_pool17_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0262 : BasePool := (.leaf ⟨((1647, 1890, -4146), (-1146,
    -4095, -2322), (-4410, 1770, -945)), 0, 3,
    16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0263 : BasePool := (.leaf ⟨((-2175, -3150, 2970), (1206,
    -3633, -2970), (4158, -594, 2415)), 0, 4, 5,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0264 : BasePool := (.node gPool1p17_pool17_part_0262
    gPool1p17_pool17_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0265 : BasePool := (.leaf ⟨((-2405, 1300, 4000), (620,
    4667,
    -1144), (-4160, -56, -2483)), 1, 5, 13,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0266 : BasePool := (.leaf ⟨((-5, -4708, -1144), (-3740,
    731,
    -2992), (3080, 880, -3635)), 4, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0267 : BasePool := (.node gPool1p17_pool17_part_0265
    gPool1p17_pool17_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0268 : BasePool := (.node gPool1p17_pool17_part_0264
    gPool1p17_pool17_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0269 : BasePool := (.node gPool1p17_pool17_part_0261
    gPool1p17_pool17_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0270 : BasePool := (.leaf ⟨((-4165, 680, -2380), (-2312,
    595, 4216), (884, 4760, -187)), 1,
    3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0271 : BasePool := (.leaf ⟨((3355, 1360, 3220), (-2560,
    3995, 980), (-2380, -2380, 3485)), 1, 0, 3,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0272 : BasePool := (.node gPool1p17_pool17_part_0270
    gPool1p17_pool17_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0273 : BasePool := (.leaf ⟨((4737, 990, 234), (234,
    -2145,
    4338), (990, -4230, -2145)), 0, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0274 : BasePool := (.leaf ⟨((-2669, 3808, 1360), (2720,
    485,
    3980), (2992, 2956, -2405)), 1, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0275 : BasePool := (.node gPool1p17_pool17_part_0273
    gPool1p17_pool17_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0276 : BasePool := (.node gPool1p17_pool17_part_0272
    gPool1p17_pool17_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0277 : BasePool := (.leaf ⟨((1615, -1330, 4370), (3230,
    -2945, -2090), (3230, 3610, -95)), 4, 0, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0278 : BasePool := (.leaf ⟨((1197, 4104, -2280), (-2280,
    2565, 3420), (4104, 228, 2565)), 0, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0279 : BasePool := (.node gPool1p17_pool17_part_0277
    gPool1p17_pool17_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0280 : BasePool := (.leaf ⟨((-1071, -2550, 3978), (-1122,
    -3825, -2754), (4590, -1530, 255)), 0, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0281 : BasePool := (.leaf ⟨((1071, 4590, 1122), (-3978,
    255,
    2754), (2550, -1530, 3825)), 0, 3, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0282 : BasePool := (.node gPool1p17_pool17_part_0280
    gPool1p17_pool17_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0283 : BasePool := (.node gPool1p17_pool17_part_0279
    gPool1p17_pool17_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0284 : BasePool := (.node gPool1p17_pool17_part_0276
    gPool1p17_pool17_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0285 : BasePool := (.node gPool1p17_pool17_part_0269
    gPool1p17_pool17_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0286 : BasePool := (.leaf ⟨((1071, -1122, 4590), (-2550,
    3825, 1530), (-3978, -2754, 255)),
    0, 1, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0287 : BasePool := (.leaf ⟨((-1377, -714, -4590), (4386,
    1377, -1530), (1530, -4590, 255)), 0, 4,
    0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0288 : BasePool := (.node gPool1p17_pool17_part_0286
    gPool1p17_pool17_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0289 : BasePool := (.leaf ⟨((-1377, -1530, 4386), (4590,
    255, 1530), (-714, 4590, 1377)), 0, 3,
    0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0290 : BasePool := (.leaf ⟨((255, 1530, -4590), (-2754,
    3825, 1122), (3978, 2550, 1071)), 0, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0291 : BasePool := (.node gPool1p17_pool17_part_0289
    gPool1p17_pool17_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0292 : BasePool := (.node gPool1p17_pool17_part_0288
    gPool1p17_pool17_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0293 : BasePool := (.leaf ⟨((255, -1530, 4590), (2754,
    3825,
    1122), (-3978, 2550, 1071)), 0, 2, 0,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0294 : BasePool := (.leaf ⟨((95, -4826, 418), (-4370, 95,
    2090), (-2090, -418, -4351)), 4, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0295 : BasePool := (.node gPool1p17_pool17_part_0293
    gPool1p17_pool17_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0296 : BasePool := (.leaf ⟨((2945, -1330, 3610), (-3610,
    -2527, 2014), (1330, -3914, -2527)), 2, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0297 : BasePool := (.leaf ⟨((-95, 2090, -4370), (-4750,
    817,
    494), (950, 4294, 2033)), 3, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0298 : BasePool := (.node gPool1p17_pool17_part_0296
    gPool1p17_pool17_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0299 : BasePool := (.node gPool1p17_pool17_part_0295
    gPool1p17_pool17_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0300 : BasePool := (.node gPool1p17_pool17_part_0292
    gPool1p17_pool17_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0301 : BasePool := (.leaf ⟨((-2033, -4294, 950), (494,
    817,
    4750), (-4370, 2090, 95)), 4, 1, 12,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0302 : BasePool := (.leaf ⟨((495, 1470, -4590), (690,
    4545,
    1530), (4770, -810, 255)), 0, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0303 : BasePool := (.node gPool1p17_pool17_part_0301
    gPool1p17_pool17_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0304 : BasePool := (.leaf ⟨((2655, -4050, 150), (-3150,
    -2175, -2970), (2550, 1530, -3825)), 0, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0305 : BasePool := (.leaf ⟨((-2831, 1558, -3610), (3230,
    -1615, -3230), (-2242, -4294, -95)), 2, 4, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0306 : BasePool := (.node gPool1p17_pool17_part_0304
    gPool1p17_pool17_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0307 : BasePool := (.node gPool1p17_pool17_part_0303
    gPool1p17_pool17_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0308 : BasePool := (.leaf ⟨((3553, -3230, -646), (950,
    95,
    4750), (-3154, -3610, 703)), 2, 2, 6,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0309 : BasePool := (.leaf ⟨((1955, 4420, -340), (4148,
    -1955, -1564), (-1564, 340, -4573)), 3, 3, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0310 : BasePool := (.node gPool1p17_pool17_part_0308
    gPool1p17_pool17_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0311 : BasePool := (.leaf ⟨((901, -1768, 4420), (1768,
    4301,
    1360), (-4420, 1360, 1445)), 3, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0312 : BasePool := (.leaf ⟨((3519, -2550, 2142), (2958,
    3825, -306), (-1530, 1530, 4335)), 0, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0313 : BasePool := (.node gPool1p17_pool17_part_0311
    gPool1p17_pool17_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0314 : BasePool := (.node gPool1p17_pool17_part_0310
    gPool1p17_pool17_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0315 : BasePool := (.node gPool1p17_pool17_part_0307
    gPool1p17_pool17_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0316 : BasePool := (.node gPool1p17_pool17_part_0300
    gPool1p17_pool17_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0317 : BasePool := (.node gPool1p17_pool17_part_0285
    gPool1p17_pool17_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0318 : BasePool := (.leaf ⟨((255, 3510, -3330), (-1530,
    -3105, -3390), (-4590,
    1230, 945)), 0, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0319 : BasePool := (.leaf ⟨((255, 810, -4770), (1530,
    -4545,
    -690), (-4590, -1470,
    -495)), 0, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0320 : BasePool := (.node gPool1p17_pool17_part_0318
    gPool1p17_pool17_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0321 : BasePool := (.leaf ⟨((-3043, 476, -3740), (2380,
    -3485, -2380), (-2924,
    -3332, 1955)), 2, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0322 : BasePool := (.leaf ⟨((1955, -4420, 340), (-4148,
    -1955, -1564), (1564, 340,
    -4573)), 2, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0323 : BasePool := (.node gPool1p17_pool17_part_0321
    gPool1p17_pool17_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0324 : BasePool := (.node gPool1p17_pool17_part_0320
    gPool1p17_pool17_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0325 : BasePool := (.leaf ⟨((595, 3400, -3400), (4760,
    -901,
    -68), (-680,
    -3332, -3451)), 2, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0326 : BasePool := (.leaf ⟨((3043, 3740, -476), (2924,
    -1955, 3332), (2380, -2380,
    -3485)), 3, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0327 : BasePool := (.node gPool1p17_pool17_part_0325
    gPool1p17_pool17_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0328 : BasePool := (.leaf ⟨((495, -690, 4770), (-1470,
    4545,
    810), (-4590, -1530,
    255)), 0, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0329 : BasePool := (.leaf ⟨((-3825, 1530, -2550), (-1530,
    -4575, -450), (-2550, 450, 4095)),
    0, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0330 : BasePool := (.node gPool1p17_pool17_part_0328
    gPool1p17_pool17_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0331 : BasePool := (.node gPool1p17_pool17_part_0327
    gPool1p17_pool17_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0332 : BasePool := (.node gPool1p17_pool17_part_0324
    gPool1p17_pool17_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0333 : BasePool := (.leaf ⟨((-3485, 2380, -2380), (3332,
    1955, -2924),
    (-476, -3740, -3043)), 2, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0334 : BasePool := (.leaf ⟨((4165, -2380, 680), (-884,
    -187,
    4760), (-2312,
    -4216, -595)), 4, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0335 : BasePool := (.node gPool1p17_pool17_part_0333
    gPool1p17_pool17_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0336 : BasePool := (.leaf ⟨((2363, -3400, -2516), (4216,
    2125, 1088), (340,
    -2720, 3995)), 2, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0337 : BasePool := (.leaf ⟨((595, -680, 4760), (-3400,
    -3451, -68), (3400, -3332,
    -901)), 2, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0338 : BasePool := (.node gPool1p17_pool17_part_0336
    gPool1p17_pool17_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0339 : BasePool := (.node gPool1p17_pool17_part_0335
    gPool1p17_pool17_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0340 : BasePool := (.leaf ⟨((595, -1640, 4520), (4760,
    845,
    -320), (-680,
    4480, 1715)), 2, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0341 : BasePool := (.leaf ⟨((-4645, 880, -1060), (320,
    4315,
    2180), (1340, 2020,
    -4195)), 3, 0, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0342 : BasePool := (.node gPool1p17_pool17_part_0340
    gPool1p17_pool17_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0343 : BasePool := (.leaf ⟨((-2405, -4000, 1300), (2000,
    -2405, -3700), (3700,
    -1300, 2845)), 3, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0344 : BasePool := (.leaf ⟨((-205, 4840, 80), (-3560,
    -205,
    3280), (3280, 80,
    3565)), 3, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0345 : BasePool := (.node gPool1p17_pool17_part_0343
    gPool1p17_pool17_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0346 : BasePool := (.node gPool1p17_pool17_part_0342
    gPool1p17_pool17_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0347 : BasePool := (.node gPool1p17_pool17_part_0339
    gPool1p17_pool17_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0348 : BasePool := (.node gPool1p17_pool17_part_0332
    gPool1p17_pool17_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0349 : BasePool := (.leaf ⟨((2245, 3860, -1880), (-340,
    -1955, -4420), (-4280, 2180, -635)), 3, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0350 : BasePool := (.leaf ⟨((-1285, -4580, 920), (-1180,
    -605,
    -4660), (4520, -1460, -955)), 3, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0351 : BasePool := (.node gPool1p17_pool17_part_0349
    gPool1p17_pool17_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0352 : BasePool := (.leaf ⟨((4315, -2020, 880), (-2180,
    -4195, 1060), (320, -1340, -4645)), 3, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0353 : BasePool := (.leaf ⟨((2655, 4050, -150), (3150,
    -2175,
    -2970), (-2550, 1530, -3825)), 0, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0354 : BasePool := (.node gPool1p17_pool17_part_0352
    gPool1p17_pool17_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0355 : BasePool := (.node gPool1p17_pool17_part_0351
    gPool1p17_pool17_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0356 : BasePool := (.leaf ⟨((2395, 4060, -1120),
    (-1540, -355, -4580), (-3920, 2620, 1115)), 2, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0357 : BasePool := (.leaf ⟨((-3245, -520, -3560),
    (1720, -4435, -920), (-3160, -1880, 3155)), 3, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0358 : BasePool := (.node gPool1p17_pool17_part_0356
    gPool1p17_pool17_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0359 : BasePool := (.leaf ⟨((-1445, -4540, 880),
    (-3740, 605, -3020), (2720, -1580, -3685)), 3, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0360 : BasePool := (.leaf ⟨((-2245, 340, -4280),
    (-3860, 1955, 2180), (1880, 4420, -635)), 4, 0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0361 : BasePool := (.node gPool1p17_pool17_part_0359
    gPool1p17_pool17_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0362 : BasePool := (.node gPool1p17_pool17_part_0358
    gPool1p17_pool17_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0363 : BasePool := (.node gPool1p17_pool17_part_0355
    gPool1p17_pool17_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0364 : BasePool := (.leaf ⟨((-2845, -3740, 1180), (3260,
    -1445, 3280), (-2180, 2720, 3365)), 4, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0365 : BasePool := (.leaf ⟨((3365, -2720, -2180), (-3280,
    -1445, -3260), (1180, 3740, -2845)), 4, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0366 : BasePool := (.node gPool1p17_pool17_part_0364
    gPool1p17_pool17_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0367 : BasePool := (.leaf ⟨((-3035, 2720, -2620), (-2320,
    -3995, -1460), (-2980, 340, 3805)), 4, 0, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0368 : BasePool := (.leaf ⟨((-3355, 2560, 2380), (1360,
    3995, -2380), (-3220, -980, -3485)), 4, 0, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0369 : BasePool := (.node gPool1p17_pool17_part_0367
    gPool1p17_pool17_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0370 : BasePool := (.node gPool1p17_pool17_part_0366
    gPool1p17_pool17_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0371 : BasePool := (.leaf ⟨((1075, -4720, 200), (-4400,
    -1075, -1720), (1720, 200, -4525)), 4, 0,
    10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0372 : BasePool := (.leaf ⟨((1115, 2620, -3920), (-4580,
    -355, -1540), (-1120, 4060, 2395)), 4, 0, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0373 : BasePool := (.node gPool1p17_pool17_part_0371
    gPool1p17_pool17_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0374 : BasePool := (.leaf ⟨((-605, -4660, -1180), (-1460,
    -955, 4520), (-4580, 920, -1285)), 4, 0,
    16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0375 : BasePool := (.leaf ⟨((485, -2720, 3980), (-80,
    3995,
    2740), (-4820, -340, 355)), 3, 0, 3,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0376 : BasePool := (.node gPool1p17_pool17_part_0374
    gPool1p17_pool17_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0377 : BasePool := (.node gPool1p17_pool17_part_0373
    gPool1p17_pool17_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0378 : BasePool := (.node gPool1p17_pool17_part_0370
    gPool1p17_pool17_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0379 : BasePool := (.node gPool1p17_pool17_part_0363
    gPool1p17_pool17_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0380 : BasePool := (.node gPool1p17_pool17_part_0348
    gPool1p17_pool17_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0381 : BasePool := (.node gPool1p17_pool17_part_0317
    gPool1p17_pool17_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0382 : BasePool := (.leaf ⟨((-4645, 1360, -220), (640,
    1445,
    -4580), (-1220, -4420, -1565)), 3, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0383 : BasePool := (.leaf ⟨((35, 2380, -4220), (-1580,
    3995,
    2240),
    (4580, 1360, 805)), 4, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0384 : BasePool := (.node gPool1p17_pool17_part_0382
    gPool1p17_pool17_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0385 : BasePool := (.leaf ⟨((1565, -1220, 4420), (-220,
    4645, 1360),
    (-4580, -640, 1445)), 4, 0, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0386 : BasePool := (.leaf ⟨((-1075, 1720, -4400), (-200,
    -4525, -1720),
    (-4720, -200, 1075)), 4, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0387 : BasePool := (.node gPool1p17_pool17_part_0385
    gPool1p17_pool17_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0388 : BasePool := (.node gPool1p17_pool17_part_0384
    gPool1p17_pool17_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0389 : BasePool := (.leaf ⟨((-4645, -320, -1340), (880,
    -4315,
    -2020), (-1060, -2180, 4195)), 4, 0, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0390 : BasePool := (.leaf ⟨((-955, -920, 4660), (4520,
    1285,
    1180),
    (-1460, 4580, 605)), 4, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0391 : BasePool := (.node gPool1p17_pool17_part_0389
    gPool1p17_pool17_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0392 : BasePool := (.leaf ⟨((3995, -2720, 340), (-2320,
    -3035, 2980),
    (-1460, -2620, -3805)), 4, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0393 : BasePool := (.leaf ⟨((-2405, 4160, 620), (1360,
    1445,
    -4420),
    (-3980, -2020, -1885)), 4, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0394 : BasePool := (.node gPool1p17_pool17_part_0392
    gPool1p17_pool17_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0395 : BasePool := (.node gPool1p17_pool17_part_0391
    gPool1p17_pool17_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0396 : BasePool := (.node gPool1p17_pool17_part_0388
    gPool1p17_pool17_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0397 : BasePool := (.leaf ⟨((-4165, 520, -2420),
    (-680, -4795, 140), (-2380, 460, 4195)), 4, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0398 : BasePool := (.leaf ⟨((2385, 1530, -3930), (3714,
    1377, 2790), (1998, -4386, -495)), 0, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0399 : BasePool := (.node gPool1p17_pool17_part_0397
    gPool1p17_pool17_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0400 : BasePool := (.leaf ⟨((-3279, -3222, 1530), (-1278,
    -879, -4590), (3330, -3510, -255)), 0, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0401 : BasePool := (.leaf ⟨((-495, 2790, -3930), (-4386,
    1377,
    1530), (1998, 3714, 2385)), 0, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0402 : BasePool := (.node gPool1p17_pool17_part_0400
    gPool1p17_pool17_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0403 : BasePool := (.node gPool1p17_pool17_part_0399
    gPool1p17_pool17_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0404 : BasePool := (.leaf ⟨((495, 2310, -4230), (126,
    -4257, -2310), (-4818, 126, -495)), 0, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0405 : BasePool := (.leaf ⟨((3105, -3510, 1230), (-1794,
    -2817, -3510), (3258, 1794, -3105)), 0, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0406 : BasePool := (.node gPool1p17_pool17_part_0404
    gPool1p17_pool17_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0407 : BasePool := (.leaf ⟨((-1647, 4410, 1146),
    (4146, 945, 2322), (1890, 1770, -4095)), 0, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0408 : BasePool := (.leaf ⟨((-2097, 3546, -2550), (-3390,
    -3105, -1530), (-2754, 1122, 3825)), 0, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0409 : BasePool := (.node gPool1p17_pool17_part_0407
    gPool1p17_pool17_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0410 : BasePool := (.node gPool1p17_pool17_part_0406
    gPool1p17_pool17_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0411 : BasePool := (.node gPool1p17_pool17_part_0403
    gPool1p17_pool17_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0412 : BasePool := (.node gPool1p17_pool17_part_0396
    gPool1p17_pool17_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0413 : BasePool := (.leaf ⟨((-1551, 18, -4590), (-4518,
    849,
    1530), (810, 4770, -255)), 0, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0414 : BasePool := (.leaf ⟨((-1377,
    -714, 4590), (3150, 3375, 1470), (-3414, 3402, -495)), 0, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0415 : BasePool := (.node gPool1p17_pool17_part_0413
    gPool1p17_pool17_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0416 : BasePool := (.leaf ⟨((4257,
    -2226, 630), (-630, -2385, -4170), (2226, 3582, -2385)), 0, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0417 : BasePool := (.leaf ⟨((609, -4662,
    -1170), (-4338, -1041, 1890), (-2070, 810, -4305)), 0, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0418 : BasePool := (.node gPool1p17_pool17_part_0416
    gPool1p17_pool17_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0419 : BasePool := (.node gPool1p17_pool17_part_0415
    gPool1p17_pool17_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0420 : BasePool := (.leaf ⟨((-1377, 4386, 1530), (1530,
    1935, -4170), (-4386, -702, -1935)), 0, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0421 : BasePool := (.leaf ⟨((-1935, -4386, -702), (1530,
    -1377, 4386), (-4170, 1530, 1935)), 0, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0422 : BasePool := (.node gPool1p17_pool17_part_0420
    gPool1p17_pool17_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0423 : BasePool := (.leaf ⟨((495, -4590, 1470), (-2310,
    1071, 4122), (-4230, -1122, -2079)), 0, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0424 : BasePool := (.leaf ⟨((-2175, 4158, 1206), (2970,
    2415, -2970), (-3150, -594, -3633)), 0, 6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0425 : BasePool := (.node gPool1p17_pool17_part_0423
    gPool1p17_pool17_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0426 : BasePool := (.node gPool1p17_pool17_part_0422
    gPool1p17_pool17_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0427 : BasePool := (.node gPool1p17_pool17_part_0419
    gPool1p17_pool17_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0428 : BasePool := (.leaf ⟨((3105, -3630, -810), (-3510,
    -2511, -2202), (1230, 1998, -4239)), 0, 6,
    10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0429 : BasePool := (.leaf ⟨((-485, 4720, 980), (4480,
    805,
    -1660), (-1780, 740, -4445)), 2, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0430 : BasePool := (.node gPool1p17_pool17_part_0428
    gPool1p17_pool17_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0431 : BasePool := (.leaf ⟨((4765, -620, 620), (-620,
    -4805,
    -40), (620, -40, -4805)), 2, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0432 : BasePool := (.leaf ⟨((3875, -2300, 1780), (220,
    -2725, -4000), (2900, 3280, -2075)), 4, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0433 : BasePool := (.node gPool1p17_pool17_part_0431
    gPool1p17_pool17_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0434 : BasePool := (.node gPool1p17_pool17_part_0430
    gPool1p17_pool17_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0435 : BasePool := (.leaf ⟨((-2725, -2300, 3280), (220,
    3875, 2900), (-4000, 1780, -2075)), 4, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0436 : BasePool := (.leaf ⟨((-2075, -3280, 2900), (-4000,
    2725, 220), (-1780, -2300, -3875)), 4, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0437 : BasePool := (.node gPool1p17_pool17_part_0435
    gPool1p17_pool17_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0438 : BasePool := (.leaf ⟨((1521, 3978, -2310), (4578,
    -1071, 1170), (450, -2550, -4095)), 0, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0439 : BasePool := (.leaf ⟨((-2385, -3930, 1530), (-3006,
    2817, 2550), (-2958, 306, -3825)), 0, 1, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0440 : BasePool := (.node gPool1p17_pool17_part_0438
    gPool1p17_pool17_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0441 : BasePool := (.node gPool1p17_pool17_part_0437
    gPool1p17_pool17_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0442 : BasePool := (.node gPool1p17_pool17_part_0434
    gPool1p17_pool17_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0443 : BasePool := (.node gPool1p17_pool17_part_0427
    gPool1p17_pool17_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0444 : BasePool := (.node gPool1p17_pool17_part_0412
    gPool1p17_pool17_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0445 : BasePool := (.leaf ⟨((-255, -4590, 1530), (2214,
    -1473, -4050), (4302,
    486, 2175)), 0, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0446 : BasePool := (.leaf ⟨((-609, 4338, -2070), (4662,
    1041, 810), (1170, -1890,
    -4305)), 0, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0447 : BasePool := (.node gPool1p17_pool17_part_0445
    gPool1p17_pool17_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0448 : BasePool := (.leaf ⟨((927, -3714, 2970), (-810,
    -3105, -3630), (4686, 198,
    -1215)), 0, 1, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0449 : BasePool := (.leaf ⟨((-1377, -4386, -1530),
    (-1530,
    1935, -4170), (4386, -702,
    -1935)), 0, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0450 : BasePool := (.node gPool1p17_pool17_part_0448
    gPool1p17_pool17_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0451 : BasePool := (.node gPool1p17_pool17_part_0447
    gPool1p17_pool17_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0452 : BasePool := (.leaf ⟨((3681, -2310, -2142), (-3150,
    -2655, -2550),
    (42, 3330, -3519)), 0, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0453 : BasePool := (.leaf ⟨((-1647, -4410, -1146),
    (-4146,
    945, 2322), (-1890,
    1770, -4095)), 0, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0454 : BasePool := (.node gPool1p17_pool17_part_0452
    gPool1p17_pool17_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0455 : BasePool := (.leaf ⟨((-81, 4050, -2658), (-150,
    2655,
    4050), (4842,
    150, 81)), 0, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0456 : BasePool := (.leaf ⟨((-1377, 4590, 714), (714,
    945,
    -4698), (-4590, -1230,
    -945)), 0, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0457 : BasePool := (.node gPool1p17_pool17_part_0455
    gPool1p17_pool17_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0458 : BasePool := (.node gPool1p17_pool17_part_0454
    gPool1p17_pool17_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0459 : BasePool := (.node gPool1p17_pool17_part_0451
    gPool1p17_pool17_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0460 : BasePool := (.leaf ⟨((4497, -1530, 954), (-1746,
    -4335,
    1278), (450, -1530, -4575)), 0, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0461 : BasePool := (.leaf ⟨((-2079, 4230, 1122), (-1470,
    495, -4590),
    (-4122, -2310, 1071)), 0, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0462 : BasePool := (.node gPool1p17_pool17_part_0460
    gPool1p17_pool17_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0463 : BasePool := (.leaf ⟨((801, 4770, 282), (3930,
    -495,
    -2790),
    (-2718, 690, -3951)), 0, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0464 : BasePool := (.leaf ⟨((-4095, 1770, -1890), (2322,
    945, -4146), (-1146,
    -4410, -1647)), 0, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0465 : BasePool := (.node gPool1p17_pool17_part_0463
    gPool1p17_pool17_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0466 : BasePool := (.node gPool1p17_pool17_part_0462
    gPool1p17_pool17_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0467 : BasePool := (.leaf ⟨((-2847, 3510, 1746), (2754,
    255,
    3978),
    (2790, 3330, -2145)), 0, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0468 : BasePool := (.leaf ⟨((-1521, 4578, 450), (-3978,
    -1071, -2550),
    (-2310, -1170, 4095)), 0, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0469 : BasePool := (.node gPool1p17_pool17_part_0467
    gPool1p17_pool17_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0470 : BasePool := (.leaf ⟨((-1551, 4518, 810), (18,
    -849,
    4770),
    (4590, 1530, 255)), 0, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0471 : BasePool := (.leaf ⟨((2385, 4170, -630), (1134,
    63,
    4710), (4062, -2466,
    -945)), 0, 4, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0472 : BasePool := (.node gPool1p17_pool17_part_0470
    gPool1p17_pool17_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0473 : BasePool := (.node gPool1p17_pool17_part_0469
    gPool1p17_pool17_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0474 : BasePool := (.node gPool1p17_pool17_part_0466
    gPool1p17_pool17_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0475 : BasePool := (.node gPool1p17_pool17_part_0459
    gPool1p17_pool17_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0476 : BasePool := (.leaf ⟨((3519, -42, 3330), (2142,
    -3681, -2310), (2550, 3150, -2655)), 0, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0477 : BasePool := (.leaf ⟨((-945, -4590, 1230), (-4710,
    1071,
    378), (-630, -1122, -4671)), 0, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0478 : BasePool := (.node gPool1p17_pool17_part_0476
    gPool1p17_pool17_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0479 : BasePool := (.leaf ⟨((-495, -4386, -1998), (-2790,
    -1377, 3714), (-3930, 1530, -2385)), 0, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0480 : BasePool := (.leaf ⟨((-2655, 2550, -3150), (3330,
    3519,
    42), (2310, -2142, -3681)), 0, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0481 : BasePool := (.node gPool1p17_pool17_part_0479
    gPool1p17_pool17_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0482 : BasePool := (.node gPool1p17_pool17_part_0478
    gPool1p17_pool17_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0483 : BasePool := (.leaf ⟨((-2145, 990, -4230),
    (-4230, -1551, 1782), (-990, 4482, 1551)), 0, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0484 : BasePool := (.leaf ⟨((-495, -2790, 3930), (-690,
    3951, 2718), (-4770, -282, -801)), 0, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0485 : BasePool := (.node gPool1p17_pool17_part_0483
    gPool1p17_pool17_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0486 : BasePool := (.leaf ⟨((-2175, -3654, -2322),
    (-3150, -447, 3654), (-2970, 3150, -2175)), 0, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0487 : BasePool := (.leaf ⟨((-1935, 702, -4386),
    (-4170, -1935, 1530), (-1530, 4386, 1377)), 0, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0488 : BasePool := (.node gPool1p17_pool17_part_0486
    gPool1p17_pool17_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0489 : BasePool := (.node gPool1p17_pool17_part_0485
    gPool1p17_pool17_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0490 : BasePool := (.node gPool1p17_pool17_part_0482
    gPool1p17_pool17_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0491 : BasePool := (.leaf ⟨((2175, 3654, -2322), (3150,
    447,
    3654), (2970, -3150, -2175)), 0, 6, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0492 : BasePool := (.leaf ⟨((945,
    -4410, -1770), (-3390, 639, -3402), (3330, 1902, -2961)), 0, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0493 : BasePool := (.node gPool1p17_pool17_part_0491
    gPool1p17_pool17_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0494 : BasePool := (.leaf ⟨((2655, 150, 4050), (4050, 81,
    -2658), (-150, 4842, -81)), 0, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0495 : BasePool := (.leaf ⟨((-4335,
    2034, 738), (1530, 1713, 4266), (1530, 4050, -2175)), 0, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0496 : BasePool := (.node gPool1p17_pool17_part_0494
    gPool1p17_pool17_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0497 : BasePool := (.node gPool1p17_pool17_part_0493
    gPool1p17_pool17_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0498 : BasePool := (.leaf ⟨((3201, -3582, 630), (1818,
    849,
    -4410), (3150, 3150, 1905)), 0, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0499 : BasePool := (.leaf ⟨((1521,
    -2310, 3978), (450, -4095, -2550), (4578, 1170, -1071)), 0, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0500 : BasePool := (.node gPool1p17_pool17_part_0498
    gPool1p17_pool17_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0501 : BasePool := (.leaf ⟨((2511,
    3630, 1998), (3510, -3105, 1230), (2202, 810, -4239)), 0, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0502 : BasePool := (.leaf ⟨((-2847, -3510,
    -1746), (-2754, 255, 3978), (-2790, 3330, -2145)), 0, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0503 : BasePool := (.node gPool1p17_pool17_part_0501
    gPool1p17_pool17_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0504 : BasePool := (.node gPool1p17_pool17_part_0500
    gPool1p17_pool17_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0505 : BasePool := (.node gPool1p17_pool17_part_0497
    gPool1p17_pool17_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0506 : BasePool := (.node gPool1p17_pool17_part_0490
    gPool1p17_pool17_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0507 : BasePool := (.node gPool1p17_pool17_part_0475
    gPool1p17_pool17_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0508 : BasePool := (.node gPool1p17_pool17_part_0444
    gPool1p17_pool17_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0509 : BasePool := (.node gPool1p17_pool17_part_0381
    gPool1p17_pool17_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p17_pool17_part_0510 : BasePool := (.node gPool1p17_pool17_part_0254
    gPool1p17_pool17_part_0509)

/-- Generated certificate root. -/
noncomputable def pool17 : BasePool := gPool1p17_pool17_part_0510

theorem pool17_ok : poolValid 17 19 dirs17 dirs19 pool17 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
