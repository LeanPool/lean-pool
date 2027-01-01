/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p54 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool54` for the quad geo pool1p54 case. -/
noncomputable abbrev gPool1p54_pool54Part0000 : BasePool := (.leaf ⟨((595, -4760, 680), (-1400,
    -827, -4564), (4600, 364, -1477)), 2, 6, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0001 : BasePool := (.leaf ⟨((-1507, -3476, 3020), (-476,
    -3043,
    -3740), (4580, -1460, 605)), 3, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0002 : BasePool := (.node gPool1p54_pool54Part0000
    gPool1p54_pool54Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0003 : BasePool := (.leaf ⟨((3859, 2912, -320), (2720,
    -3365,
    2180), (1088, -1916, -4315)), 3, 1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0004 : BasePool := (.leaf ⟨((3685, 368, -3124), (880,
    4499,
    1568),
    (3020, -1760, 3355)), 4, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0005 : BasePool := (.node gPool1p54_pool54Part0003
    gPool1p54_pool54Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0006 : BasePool := (.node gPool1p54_pool54Part0002
    gPool1p54_pool54Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0007 : BasePool := (.leaf ⟨((2125, 4232, 1024), (3400,
    -901,
    -3332), (-2720, 2180, -3365)), 3, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0008 : BasePool := (.leaf ⟨((-4765, -620, 620), (868,
    -2851,
    3820),
    (-124, 3868, 2915)), 3, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0009 : BasePool := (.node gPool1p54_pool54Part0007
    gPool1p54_pool54Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0010 : BasePool := (.leaf ⟨((-2747, 3560, 1804), (2840,
    205,
    3920),
    (2804, 3280, -2203)), 3, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0011 : BasePool := (.leaf ⟨((283, 4244, 2320), (4756,
    -667,
    640), (880,
    2240, -4205)), 3, 1, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0012 : BasePool := (.node gPool1p54_pool54Part0010
    gPool1p54_pool54Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0013 : BasePool := (.node gPool1p54_pool54Part0009
    gPool1p54_pool54Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0014 : BasePool := (.node gPool1p54_pool54Part0006
    gPool1p54_pool54Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0015 : BasePool := (.leaf ⟨((-59, -4840, -212), (488,
    205,
    -4816), (4820, -80, 485)), 3, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0016 : BasePool := (.leaf ⟨((187, -4216, -2380), (4616,
    -563, 1360),
    (-1460, -2320, 3995)), 4, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0017 : BasePool := (.node gPool1p54_pool54Part0015
    gPool1p54_pool54Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0018 : BasePool := (.leaf ⟨((-4195, 1108, -2156), (1340,
    -2531,
    -3908), (-2020, -3980, 1885)), 4, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0019 : BasePool := (.leaf ⟨((2405, -1760, 3820), (4000,
    -403,
    -2704), (1300, 4496, 1253)), 4, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0020 : BasePool := (.node gPool1p54_pool54Part0018
    gPool1p54_pool54Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0021 : BasePool := (.node gPool1p54_pool54Part0017
    gPool1p54_pool54Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0022 : BasePool := (.leaf ⟨((2221, -4280, 472),
    (-4072, -1915, 1796), (-1400, -1220, -4475)), 1, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0023 : BasePool := (.leaf ⟨((-221, 4828, 340), (-340,
    -355, 4820), (4828, 196, 355)), 1, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0024 : BasePool := (.node gPool1p54_pool54Part0022
    gPool1p54_pool54Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0025 : BasePool := (.leaf ⟨((-2555, -1720, -3740),
    (-3656,
    -1075, 2992), (-1892, 4400, -731)), 3, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0026 : BasePool := (.leaf ⟨((-3475, -800, 3280), (-32,
    -4699,
    -1180), (3376, -868, 3365)), 4, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0027 : BasePool := (.node gPool1p54_pool54Part0025
    gPool1p54_pool54Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0028 : BasePool := (.node gPool1p54_pool54Part0024
    gPool1p54_pool54Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0029 : BasePool := (.node gPool1p54_pool54Part0021
    gPool1p54_pool54Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0030 : BasePool := (.node gPool1p54_pool54Part0014
    gPool1p54_pool54Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0031 : BasePool := (.leaf ⟨((1075, 968,
    4624), (3400, -3451, -68), (3280, 3260, -1445)), 3, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0032 : BasePool := (.leaf ⟨((-1445, -3740, -2720),
    (4580, -763, -1384), (640, -2984, 3763)), 1, 5, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0033 : BasePool := (.node gPool1p54_pool54Part0031
    gPool1p54_pool54Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0034 : BasePool := (.leaf ⟨((-605, -2684, 3988),
    (-3020, -2915, -2420), (3740, -2788, -1309)), 1, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0035 : BasePool := (.leaf ⟨((-1915, -1796, -4072),
    (1220, -4475, 1400), (-4280, -472, 2221)), 3, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0036 : BasePool := (.node gPool1p54_pool54Part0034
    gPool1p54_pool54Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0037 : BasePool := (.node gPool1p54_pool54Part0033
    gPool1p54_pool54Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0038 : BasePool := (.leaf ⟨((3013,
    -3400, -1684), (-2840, -595, -3880), (2516, 3400, -2363)), 4, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0039 : BasePool := (.leaf ⟨((-1459,
    4000, 2312), (-4288, -2075, 884), (1720, -1780, 4165)), 3, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0040 : BasePool := (.node gPool1p54_pool54Part0038
    gPool1p54_pool54Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0041 : BasePool := (.leaf ⟨((4165,
    -520, -2420), (1496, -3245, 3272), (-1972, -3560, -2629)), 3, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0042 : BasePool := (.leaf ⟨((1565, 3796,
    2572), (1220, 2275, -4100), (-4420, 1972, -221)), 4, 6, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0043 : BasePool := (.node gPool1p54_pool54Part0041
    gPool1p54_pool54Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0044 : BasePool := (.node gPool1p54_pool54Part0040
    gPool1p54_pool54Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0045 : BasePool := (.node gPool1p54_pool54Part0037
    gPool1p54_pool54Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0046 : BasePool := (.leaf ⟨((-1565, 4268, 1676), (220,
    -1699, 4532), (4580, 1540, 355)), 4, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0047 : BasePool := (.leaf ⟨((-2555,
    1960, 3620), (-680, -4403, 1904), (4060, 496, 2597)), 2, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0048 : BasePool := (.node gPool1p54_pool54Part0046
    gPool1p54_pool54Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0049 : BasePool := (.leaf ⟨((901,
    1340, 4568), (-68, -4645, 1376), (4760, -320, -845)), 4, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0050 : BasePool := (.leaf ⟨((2053, -3896,
    2020), (2296, -947, -4160), (3740, 2720, 1445)), 1, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0051 : BasePool := (.node gPool1p54_pool54Part0049
    gPool1p54_pool54Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0052 : BasePool := (.node gPool1p54_pool54Part0048
    gPool1p54_pool54Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0053 : BasePool := (.leaf ⟨((4645,
    -1244, 592), (-220, -2725, -4000), (1360, 3808, -2669)), 1, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0054 : BasePool := (.leaf ⟨((2779, -3740,
    1328), (3428, 1445, -3104), (2000, 2720, 3475)), 2, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0055 : BasePool := (.node gPool1p54_pool54Part0053
    gPool1p54_pool54Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0056 : BasePool := (.leaf ⟨((283, -2320,
    -4244), (-880, -4205, 2240), (-4756, 640, -667)), 3, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0057 : BasePool := (.leaf ⟨((-3859, -2240,
    -1888), (1088, -3995, 2516), (-2720, 1580, 3685)), 3, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0058 : BasePool := (.node gPool1p54_pool54Part0056
    gPool1p54_pool54Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0059 : BasePool := (.node gPool1p54_pool54Part0055
    gPool1p54_pool54Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0060 : BasePool := (.node gPool1p54_pool54Part0052
    gPool1p54_pool54Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0061 : BasePool := (.node gPool1p54_pool54Part0045
    gPool1p54_pool54Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0062 : BasePool := (.node gPool1p54_pool54Part0030
    gPool1p54_pool54Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0063 : BasePool := (.leaf ⟨((4301, 1360, 1768), (-368,
    -3355, 3476), (2200, -3220, -2875)), 4, 2,
    14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0064 : BasePool := (.leaf ⟨((-2149, -1868, -3920), (2380,
    -4165, 680), (-3632, -1624, 2765)), 4, 4, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0065 : BasePool := (.node gPool1p54_pool54Part0063
    gPool1p54_pool54Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0066 : BasePool := (.leaf ⟨((-2885, -1036, 3752), (2380,
    -4165, 680), (3080, 2248, 2989)), 4, 5, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0067 : BasePool := (.leaf ⟨((205, -488, 4816), (4840,
    -59,
    -212), (80, 4820, 485)), 1, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0068 : BasePool := (.node gPool1p54_pool54Part0066
    gPool1p54_pool54Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0069 : BasePool := (.node gPool1p54_pool54Part0065
    gPool1p54_pool54Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0070 : BasePool := (.leaf ⟨((-3397, -1720, -2996),
    (-3160,
    3245, 1720), (1396, 3160, -3397)), 2, 2, 13,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0071 : BasePool := (.leaf ⟨((-3995, 80, -2740), (1360,
    -4147, -2104), (-2380, -2504, 3397)), 4, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0072 : BasePool := (.node gPool1p54_pool54Part0070
    gPool1p54_pool54Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0073 : BasePool := (.leaf ⟨((-595, -2312, 4216), (-2840,
    -3259, -2188), (3880, -2740, -955)), 4, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0074 : BasePool := (.leaf ⟨((-3619, -92, -3220), (-3220,
    -35, 3620), (-92, 4844, -35)), 3, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0075 : BasePool := (.node gPool1p54_pool54Part0073
    gPool1p54_pool54Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0076 : BasePool := (.node gPool1p54_pool54Part0072
    gPool1p54_pool54Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0077 : BasePool := (.node gPool1p54_pool54Part0069
    gPool1p54_pool54Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0078 : BasePool := (.leaf ⟨((-35, 4580, 1580), (-4436,
    605,
    -1852), (-1948, -1460, 4189)), 4, 3, 9,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0079 : BasePool := (.leaf ⟨((-221, -340, 4828), (-4828,
    355,
    -196), (-340, -4820, -355)), 3, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0080 : BasePool := (.node gPool1p54_pool54Part0078
    gPool1p54_pool54Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0081 : BasePool := (.leaf ⟨((595, -680, 4760), (-56,
    4795,
    692), (-4808, -140, 581)), 2, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0082 : BasePool := (.leaf ⟨((-355, -196, 4828), (4820,
    -355,
    340), (340, 4828, 221)), 2, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0083 : BasePool := (.node gPool1p54_pool54Part0081
    gPool1p54_pool54Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0084 : BasePool := (.node gPool1p54_pool54Part0080
    gPool1p54_pool54Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0085 : BasePool := (.leaf ⟨((-4445, 980, -1660), (1660,
    4067, -2044), (980, -2444, -4067)), 4, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0086 : BasePool := (.leaf ⟨((-4165, 2380, -680), (2444,
    4165, -392), (392, -680, -4781)), 4, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0087 : BasePool := (.node gPool1p54_pool54Part0085
    gPool1p54_pool54Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0088 : BasePool := (.leaf ⟨((-3013, 2840, 2516), (3400,
    595,
    3400), (1684, 3880, -2363)), 1, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0089 : BasePool := (.leaf ⟨((4613,
    -484, 1400), (1316, -763, -4600), (680, 4760, -595)), 1, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0090 : BasePool := (.node gPool1p54_pool54Part0088
    gPool1p54_pool54Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0091 : BasePool := (.node gPool1p54_pool54Part0087
    gPool1p54_pool54Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0092 : BasePool := (.node gPool1p54_pool54Part0084
    gPool1p54_pool54Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0093 : BasePool := (.node gPool1p54_pool54Part0077
    gPool1p54_pool54Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0094 : BasePool := (.leaf ⟨((3749, 3068, 80), (-2300,
    2725,
    3280), (2032, -2576, 3565)), 1, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0095 : BasePool := (.leaf ⟨((-59, 212, 4840), (4820,
    -485,
    80), (488, 4816, -205)), 3, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0096 : BasePool := (.node gPool1p54_pool54Part0094
    gPool1p54_pool54Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0097 : BasePool := (.leaf ⟨((-563, 4784, -520), (4784,
    613,
    460), (520, -460, -4795)), 4, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0098 : BasePool := (.leaf ⟨((1955, 340,
    4420), (-3740, -2467, 1844), (2380, -4156, -733)), 4, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0099 : BasePool := (.node gPool1p54_pool54Part0097
    gPool1p54_pool54Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0100 : BasePool := (.node gPool1p54_pool54Part0096
    gPool1p54_pool54Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0101 : BasePool := (.leaf ⟨((1885, -1972, 4004), (-4420,
    -221, 1972), (-620, -4420, -1885)), 4, 5, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0102 : BasePool := (.leaf ⟨((2917, -3860, -256), (3220,
    2245, 2840), (-2144, -1880, 3917)), 2, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0103 : BasePool := (.node gPool1p54_pool54Part0101
    gPool1p54_pool54Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0104 : BasePool := (.leaf ⟨((-485, 4820, -80), (-4564,
    -485,
    -1552), (-1552, -80, 4589)), 3, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0105 : BasePool := (.leaf ⟨((3365,
    3332, -1024), (-2180, 901, -4232), (-2720, 3400, 2125)), 1, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0106 : BasePool := (.node gPool1p54_pool54Part0104
    gPool1p54_pool54Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0107 : BasePool := (.node gPool1p54_pool54Part0103
    gPool1p54_pool54Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0108 : BasePool := (.node gPool1p54_pool54Part0100
    gPool1p54_pool54Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0109 : BasePool := (.leaf ⟨((-1445, -4540, 880), (68,
    901,
    4760), (-4624, 1432, -205)), 3, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0110 : BasePool := (.leaf ⟨((-4795, -680, 140), (-680,
    4403,
    -1904), (140, -1904, -4453)), 3, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0111 : BasePool := (.node gPool1p54_pool54Part0109
    gPool1p54_pool54Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0112 : BasePool := (.leaf ⟨((-2011, -1852, -4000), (700,
    -4475, 1720), (-4352, 136, 2125)), 1, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0113 : BasePool := (.leaf ⟨((2405, -3700, 2000), (-3980,
    -2747, -296), (1360, -1496, -4403)), 1, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0114 : BasePool := (.node gPool1p54_pool54Part0112
    gPool1p54_pool54Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0115 : BasePool := (.node gPool1p54_pool54Part0111
    gPool1p54_pool54Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0116 : BasePool := (.leaf ⟨((485, 3980, 2720), (2956,
    -2405,
    2992), (3808, 1360, -2669)), 1, 3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0117 : BasePool := (.leaf ⟨((4301, 2200, 368), (1768,
    -2875,
    -3476), (-1360, 3220, -3355)), 3, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0118 : BasePool := (.node gPool1p54_pool54Part0116
    gPool1p54_pool54Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0119 : BasePool := (.leaf ⟨((-3923, -136, -2840), (2264,
    -3077, -2980), (-1720, -3740, 2555)), 3, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0120 : BasePool := (.leaf ⟨((2765, 3032, 2576), (-680,
    3451,
    -3332), (-3920, 1540, 2395)), 1, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0121 : BasePool := (.node gPool1p54_pool54Part0119
    gPool1p54_pool54Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0122 : BasePool := (.node gPool1p54_pool54Part0118
    gPool1p54_pool54Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0123 : BasePool := (.node gPool1p54_pool54Part0115
    gPool1p54_pool54Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0124 : BasePool := (.node gPool1p54_pool54Part0108
    gPool1p54_pool54Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0125 : BasePool := (.node gPool1p54_pool54Part0093
    gPool1p54_pool54Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0126 : BasePool := (.node gPool1p54_pool54Part0062
    gPool1p54_pool54Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0127 : BasePool := (.leaf ⟨((1757, 3124, 3260), (4324,
    -157,
    -2180),
    (-1300, 3700, -2845)), 3, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0128 : BasePool := (.leaf ⟨((-851, 3832, -2840), (-2200,
    -2875, -3220),
    (-4232, 724, 2245)), 1, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0129 : BasePool := (.node gPool1p54_pool54Part0127
    gPool1p54_pool54Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0130 : BasePool := (.leaf ⟨((2885, 56, -3892), (-3080,
    2995,
    -2240),
    (2380, 3808, 1819)), 1, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0131 : BasePool := (.leaf ⟨((-563, -2320, 4216), (1360,
    3995, 2380), (-4616,
    1460, 187)), 3, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0132 : BasePool := (.node gPool1p54_pool54Part0130
    gPool1p54_pool54Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0133 : BasePool := (.node gPool1p54_pool54Part0129
    gPool1p54_pool54Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0134 : BasePool := (.leaf ⟨((-3451, -3332, -680), (-1540,
    2395,
    -3920), (3032, -2576, -2765)), 4, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0135 : BasePool := (.leaf ⟨((595, -680, 4760), (-4600,
    -1477, 364),
    (1400, -4564, -827)), 2, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0136 : BasePool := (.node gPool1p54_pool54Part0134
    gPool1p54_pool54Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0137 : BasePool := (.leaf ⟨((-3355, 3020, 1760), (2380,
    187,
    4216),
    (2560, 3784, -1613)), 1, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0138 : BasePool := (.leaf ⟨((2917, -2144, -3220), (-256,
    3917, -2840),
    (3860, 1880, 2245)), 2, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0139 : BasePool := (.node gPool1p54_pool54Part0137
    gPool1p54_pool54Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0140 : BasePool := (.node gPool1p54_pool54Part0136
    gPool1p54_pool54Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0141 : BasePool := (.node gPool1p54_pool54Part0133
    gPool1p54_pool54Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0142 : BasePool := (.leaf ⟨((-37, -4420, -1984), (3260,
    1445, -3280), (3584, -1360, 2963)), 1, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0143 : BasePool := (.leaf ⟨((-4315, -1564, -1552), (2020,
    -1445, -4160), (880, -4352, 1939)), 1, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0144 : BasePool := (.node gPool1p54_pool54Part0142
    gPool1p54_pool54Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0145 : BasePool := (.leaf ⟨((-2765, 3032, -2576),
    (-680, -3451, -3332), (-3920, -1540, 2395)), 3, 6, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0146 : BasePool := (.leaf ⟨((-1507, 3476, 3020),
    (476, -3043, 3740), (4580, 1460, 605)), 1, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0147 : BasePool := (.node gPool1p54_pool54Part0145
    gPool1p54_pool54Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0148 : BasePool := (.node gPool1p54_pool54Part0144
    gPool1p54_pool54Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0149 : BasePool := (.leaf ⟨((-667, -4756,
    640), (-4244, 283, -2320), (2240, -880, -4205)), 2, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0150 : BasePool := (.leaf ⟨((773, -3364, -3400),
    (1564, -3077, 3400), (-4520, -1640, 595)), 1, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0151 : BasePool := (.node gPool1p54_pool54Part0149
    gPool1p54_pool54Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0152 : BasePool := (.leaf ⟨((283, 4244, -2320),
    (4756, -667, -640), (-880, -2240, -4205)), 4, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0153 : BasePool := (.leaf ⟨((2405, -3980, 1360), (-3700,
    -2747, -1496), (2000, -296, -4403)), 4, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0154 : BasePool := (.node gPool1p54_pool54Part0152
    gPool1p54_pool54Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0155 : BasePool := (.node gPool1p54_pool54Part0151
    gPool1p54_pool54Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0156 : BasePool := (.node gPool1p54_pool54Part0148
    gPool1p54_pool54Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0157 : BasePool := (.node gPool1p54_pool54Part0141
    gPool1p54_pool54Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0158 : BasePool := (.leaf ⟨((3805, 1220, -2740), (-340,
    4573, 1564), (2980, -1036, 3677)), 4, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0159 : BasePool := (.leaf ⟨((-4315, 2020, 880), (1564,
    1445,
    4352), (1552, 4160, -1939)), 4, 2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0160 : BasePool := (.node gPool1p54_pool54Part0158
    gPool1p54_pool54Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0161 : BasePool := (.leaf ⟨((-731, 4708, 880), (-3740,
    -5,
    -3080), (-2992, -1144, 3635)), 1, 4, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0162 : BasePool := (.leaf ⟨((3589,
    -2020, 2552), (-1052, -4315, -1936), (3080, 880, -3635)), 4, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0163 : BasePool := (.node gPool1p54_pool54Part0161
    gPool1p54_pool54Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0164 : BasePool := (.node gPool1p54_pool54Part0160
    gPool1p54_pool54Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0165 : BasePool := (.leaf ⟨((2333, 4060, -1244), (-2740,
    355, -3980), (-3244, 2620, 2467)), 4, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0166 : BasePool := (.leaf ⟨((4685, 1120, 520), (-1088,
    4709,
    -340), (-584, 212, 4805)), 4, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0167 : BasePool := (.node gPool1p54_pool54Part0165
    gPool1p54_pool54Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0168 : BasePool := (.leaf ⟨((-2075, -3280, -2900),
    (-3824,
    -205, 2968), (-2132, 3560, -2501)), 3, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0169 : BasePool := (.leaf ⟨((-3397, 1720, 2996), (3160,
    3245, 1720), (-1396, 3160, -3397)), 3, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0170 : BasePool := (.node gPool1p54_pool54Part0168
    gPool1p54_pool54Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0171 : BasePool := (.node gPool1p54_pool54Part0167
    gPool1p54_pool54Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0172 : BasePool := (.node gPool1p54_pool54Part0164
    gPool1p54_pool54Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0173 : BasePool := (.leaf ⟨((-3323, -3236, 1400), (1564,
    -3077, -3400), (3160, -1880, 3155)), 2, 4,
    7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0174 : BasePool := (.leaf ⟨((4685, -1120, 520), (1088,
    4709,
    340), (-584, -212, 4805)), 2, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0175 : BasePool := (.node gPool1p54_pool54Part0173
    gPool1p54_pool54Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0176 : BasePool := (.leaf ⟨((3805, -1220, 2740), (340,
    4573,
    1564), (-2980, -1036, 3677)), 1, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0177 : BasePool := (.leaf ⟨((2275, 4100, -1220), (3092,
    -2531, -2740), (-2956, 508, -3805)), 3, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0178 : BasePool := (.node gPool1p54_pool54Part0176
    gPool1p54_pool54Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0179 : BasePool := (.node gPool1p54_pool54Part0175
    gPool1p54_pool54Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0180 : BasePool := (.leaf ⟨((-3763, -640, -2984), (2720,
    1445, -3740), (1384, -4580, -763)), 2, 2,
    13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0181 : BasePool := (.leaf ⟨((-1339, 4652, 200), (980,
    485,
    -4720), (-4552, -1264, -1075)), 1, 4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0182 : BasePool := (.node gPool1p54_pool54Part0180
    gPool1p54_pool54Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0183 : BasePool := (.leaf ⟨((4165, -2420, 520), (-1972,
    -2629, 3560), (-1496, -3272, -3245)), 1, 4, 18,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0184 : BasePool := (.leaf ⟨((4445, -1780, 740), (-1916,
    -3875, 2188), (-212, -2300, -4259)), 1, 3, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0185 : BasePool := (.node gPool1p54_pool54Part0183
    gPool1p54_pool54Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0186 : BasePool := (.node gPool1p54_pool54Part0182
    gPool1p54_pool54Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0187 : BasePool := (.node gPool1p54_pool54Part0179
    gPool1p54_pool54Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0188 : BasePool := (.node gPool1p54_pool54Part0172
    gPool1p54_pool54Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0189 : BasePool := (.node gPool1p54_pool54Part0157
    gPool1p54_pool54Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0190 : BasePool := (.leaf ⟨((4765, -620, -620), (868,
    2851,
    3820),
    (-124, -3868, 2915)), 1, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0191 : BasePool := (.leaf ⟨((2275, -700, 4220), (4012,
    -1309, -2380), (1484,
    4612, -35)), 4, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0192 : BasePool := (.node gPool1p54_pool54Part0190
    gPool1p54_pool54Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0193 : BasePool := (.leaf ⟨((4709, -800, -812), (1088,
    2125,
    4216), (-340,
    -4280, 2245)), 4, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0194 : BasePool := (.leaf ⟨((3805, -1220, 2740), (-2956,
    -2275, 3092), (508, -4100,
    -2531)), 1, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0195 : BasePool := (.node gPool1p54_pool54Part0193
    gPool1p54_pool54Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0196 : BasePool := (.node gPool1p54_pool54Part0192
    gPool1p54_pool54Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0197 : BasePool := (.leaf ⟨((187, 4084, -2600), (884,
    -2587,
    -4000),
    (-4760, -320, -845)), 1, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0198 : BasePool := (.leaf ⟨((-157, 3076, -3740), (2924,
    3043, 2380), (3860,
    -2180, -1955)), 4, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0199 : BasePool := (.node gPool1p54_pool54Part0197
    gPool1p54_pool54Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0200 : BasePool := (.leaf ⟨((-4475, -1220, 1400), (1796,
    -1915, 4072),
    (-472, 4280, 2221)), 2, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0201 : BasePool := (.leaf ⟨((1309, 4220, -1988), (-4012,
    -35, -2716), (-2380,
    2380, 3485)), 3, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0202 : BasePool := (.node gPool1p54_pool54Part0200
    gPool1p54_pool54Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0203 : BasePool := (.node gPool1p54_pool54Part0199
    gPool1p54_pool54Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0204 : BasePool := (.node gPool1p54_pool54Part0196
    gPool1p54_pool54Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0205 : BasePool := (.leaf ⟨((-1445, 4112, 2116), (-1360,
    1741, -4312), (-4420, -1880, 635)), 3, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0206 : BasePool := (.leaf ⟨((1445, -880, -4540), (-1360,
    -4627, 464), (-4420, 1136, -1627)), 1, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0207 : BasePool := (.node gPool1p54_pool54Part0205
    gPool1p54_pool54Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0208 : BasePool := (.leaf ⟨((3805, -2740, -1220),
    (2980, 3677, 1036), (340, -1564, 4573)), 3, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0209 : BasePool := (.leaf ⟨((-2125, -4216, -1088), (1720,
    -1925, 4100), (-4000, 1412, 2341)), 2, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0210 : BasePool := (.node gPool1p54_pool54Part0208
    gPool1p54_pool54Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0211 : BasePool := (.node gPool1p54_pool54Part0207
    gPool1p54_pool54Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0212 : BasePool := (.leaf ⟨((1133, 4144, 2240),
    (-1456, -1883, 4220), (4480, -1660, 805)), 3, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0213 : BasePool := (.leaf ⟨((1885, -772, 4396), (-620,
    -4771, -572), (4420, -340, -1955)), 3, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0214 : BasePool := (.node gPool1p54_pool54Part0212
    gPool1p54_pool54Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0215 : BasePool := (.leaf ⟨((773, -3400, -3364),
    (-4520, 595, -1640), (1564, 3400, -3077)), 1, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0216 : BasePool := (.leaf ⟨((-563, -520, -4784), (-520,
    4795, -460), (4784, 460, -613)), 3, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0217 : BasePool := (.node gPool1p54_pool54Part0215
    gPool1p54_pool54Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0218 : BasePool := (.node gPool1p54_pool54Part0214
    gPool1p54_pool54Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0219 : BasePool := (.node gPool1p54_pool54Part0211
    gPool1p54_pool54Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0220 : BasePool := (.node gPool1p54_pool54Part0204
    gPool1p54_pool54Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0221 : BasePool := (.leaf ⟨((37,
    3260, -3584), (-4420, -1445, -1360), (-1984, 3280, 2963)), 3, 2, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0222 : BasePool := (.leaf ⟨((2629, 3272,
    2420), (-3560, 3245, -520), (-1972, -1496, 4165)), 4, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0223 : BasePool := (.node gPool1p54_pool54Part0221
    gPool1p54_pool54Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0224 : BasePool := (.leaf ⟨((-3485,
    -3220, 980), (-3332, 3101, -1660), (476, -1868, -4445)), 4, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0225 : BasePool := (.leaf ⟨((-1339, -4652,
    -200), (-980, 485, -4720), (4552, -1264, -1075)), 4, 1, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0226 : BasePool := (.node gPool1p54_pool54Part0224
    gPool1p54_pool54Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0227 : BasePool := (.node gPool1p54_pool54Part0223
    gPool1p54_pool54Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0228 : BasePool := (.leaf ⟨((2333,
    -4060, 1244), (2740, 355, -3980), (3244, 2620, 2467)), 1, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0229 : BasePool := (.leaf ⟨((2149, -3920,
    -1868), (3632, 2765, -1624), (2380, -680, 4165)), 1, 2, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0230 : BasePool := (.node gPool1p54_pool54Part0228
    gPool1p54_pool54Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0231 : BasePool := (.leaf ⟨((1445,
    -4160, -2020), (2720, -947, 3896), (-3740, -2296, 2053)), 3, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0232 : BasePool := (.leaf ⟨((3995, 1580,
    -2240), (2516, -3685, 1888), (-1088, -2720, -3859)), 2, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0233 : BasePool := (.node gPool1p54_pool54Part0231
    gPool1p54_pool54Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0234 : BasePool := (.node gPool1p54_pool54Part0230
    gPool1p54_pool54Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0235 : BasePool := (.node gPool1p54_pool54Part0227
    gPool1p54_pool54Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0236 : BasePool := (.leaf ⟨((2765, 880, 3880), (-2896,
    3685,
    1228), (-2728, -3020, 2629)), 4, 3, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0237 : BasePool := (.leaf ⟨((2125, -4280, -800), (4216,
    2245, -812), (1088, -340, 4709)), 1, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0238 : BasePool := (.node gPool1p54_pool54Part0236
    gPool1p54_pool54Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0239 : BasePool := (.leaf ⟨((1885, 4004, 1972), (-620,
    -1885, 4420), (4420, -1972, -221)), 3, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0240 : BasePool := (.leaf ⟨((-4301,
    -368, -2200), (1360, 3355, -3220), (1768, -3476, -2875)), 2, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0241 : BasePool := (.node gPool1p54_pool54Part0239
    gPool1p54_pool54Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0242 : BasePool := (.node gPool1p54_pool54Part0238
    gPool1p54_pool54Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0243 : BasePool := (.leaf ⟨((581, -4660, -1192), (4492,
    955,
    -1544), (1720, -920, 4435)), 1, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0244 : BasePool := (.leaf ⟨((-2747,
    -3700, 1496), (-3980, 2405, -1360), (296, -2000, -4403)), 4, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0245 : BasePool := (.node gPool1p54_pool54Part0243
    gPool1p54_pool54Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0246 : BasePool := (.leaf ⟨((-2851, 620, -3868), (-868,
    -4765, -124), (-3820, 620, 2915)), 1, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0247 : BasePool := (.leaf ⟨((2693,
    -2600, -3076), (3640, 3155, 520), (1724, -2600, 3707)), 3, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0248 : BasePool := (.node gPool1p54_pool54Part0246
    gPool1p54_pool54Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0249 : BasePool := (.node gPool1p54_pool54Part0245
    gPool1p54_pool54Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0250 : BasePool := (.node gPool1p54_pool54Part0242
    gPool1p54_pool54Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0251 : BasePool := (.node gPool1p54_pool54Part0235
    gPool1p54_pool54Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0252 : BasePool := (.node gPool1p54_pool54Part0220
    gPool1p54_pool54Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0253 : BasePool := (.node gPool1p54_pool54Part0189
    gPool1p54_pool54Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0254 : BasePool := (.node gPool1p54_pool54Part0126
    gPool1p54_pool54Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0255 : BasePool := (.leaf ⟨((4645, -1340, 320), (-68,
    901,
    4760), (-1376,
    -4568, 845)), 2, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0256 : BasePool := (.leaf ⟨((-4475, 1400, 1220), (-472,
    2221, -4280), (-1796, -4072,
    -1915)), 4, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0257 : BasePool := (.node gPool1p54_pool54Part0255
    gPool1p54_pool54Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0258 : BasePool := (.leaf ⟨((-4315, 1552, 1564), (-880,
    1939, -4352), (-2020,
    -4160, -1445)), 4, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0259 : BasePool := (.leaf ⟨((2221, 4072, -1400), (-4280,
    1915, -1220), (-472, 1796,
    4475)), 1, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0260 : BasePool := (.node gPool1p54_pool54Part0258
    gPool1p54_pool54Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0261 : BasePool := (.node gPool1p54_pool54Part0257
    gPool1p54_pool54Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0262 : BasePool := (.leaf ⟨((1477, 364, -4600), (4564,
    -827,
    1400), (-680,
    -4760, -595)), 2, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0263 : BasePool := (.leaf ⟨((-4709, -1120, -212), (1088,
    -4685, 584), (-340, 520,
    4805)), 3, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0264 : BasePool := (.node gPool1p54_pool54Part0262
    gPool1p54_pool54Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0265 : BasePool := (.leaf ⟨((-1075, 4168, 2224), (3400,
    -901, 3332), (3280, 2300,
    -2725)), 4, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0266 : BasePool := (.leaf ⟨((-4195, 1628, -1796), (-140,
    3421, 3428), (2420, 3020,
    -2915)), 2, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0267 : BasePool := (.node gPool1p54_pool54Part0265
    gPool1p54_pool54Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0268 : BasePool := (.node gPool1p54_pool54Part0264
    gPool1p54_pool54Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0269 : BasePool := (.node gPool1p54_pool54Part0261
    gPool1p54_pool54Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0270 : BasePool := (.leaf ⟨((-955, 920, 4660), (3880,
    2893,
    224),
    (-2740, 3776, -1307)), 2, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0271 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0272 : BasePool := (.node gPool1p54_pool54Part0270
    gPool1p54_pool54Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0273 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0274 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0275 : BasePool := (.node gPool1p54_pool54Part0273
    gPool1p54_pool54Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0276 : BasePool := (.node gPool1p54_pool54Part0272
    gPool1p54_pool54Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0277 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0278 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0279 : BasePool := (.node gPool1p54_pool54Part0277
    gPool1p54_pool54Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0280 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0281 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0282 : BasePool := (.node gPool1p54_pool54Part0280
    gPool1p54_pool54Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0283 : BasePool := (.node gPool1p54_pool54Part0279
    gPool1p54_pool54Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0284 : BasePool := (.node gPool1p54_pool54Part0276
    gPool1p54_pool54Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0285 : BasePool := (.node gPool1p54_pool54Part0269
    gPool1p54_pool54Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0286 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0287 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0288 : BasePool := (.node gPool1p54_pool54Part0286
    gPool1p54_pool54Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0289 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0290 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0291 : BasePool := (.node gPool1p54_pool54Part0289
    gPool1p54_pool54Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0292 : BasePool := (.node gPool1p54_pool54Part0288
    gPool1p54_pool54Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0293 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0294 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0295 : BasePool := (.node gPool1p54_pool54Part0293
    gPool1p54_pool54Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0296 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0297 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0298 : BasePool := (.node gPool1p54_pool54Part0296
    gPool1p54_pool54Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0299 : BasePool := (.node gPool1p54_pool54Part0295
    gPool1p54_pool54Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0300 : BasePool := (.node gPool1p54_pool54Part0292
    gPool1p54_pool54Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0301 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0302 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0303 : BasePool := (.node gPool1p54_pool54Part0301
    gPool1p54_pool54Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0304 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0305 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0306 : BasePool := (.node gPool1p54_pool54Part0304
    gPool1p54_pool54Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0307 : BasePool := (.node gPool1p54_pool54Part0303
    gPool1p54_pool54Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0308 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0309 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0310 : BasePool := (.node gPool1p54_pool54Part0308
    gPool1p54_pool54Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0311 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0312 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0313 : BasePool := (.node gPool1p54_pool54Part0311
    gPool1p54_pool54Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0314 : BasePool := (.node gPool1p54_pool54Part0310
    gPool1p54_pool54Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0315 : BasePool := (.node gPool1p54_pool54Part0307
    gPool1p54_pool54Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0316 : BasePool := (.node gPool1p54_pool54Part0300
    gPool1p54_pool54Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0317 : BasePool := (.node gPool1p54_pool54Part0285
    gPool1p54_pool54Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0318 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0319 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0320 : BasePool := (.node gPool1p54_pool54Part0318
    gPool1p54_pool54Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0321 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0322 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0323 : BasePool := (.node gPool1p54_pool54Part0321
    gPool1p54_pool54Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0324 : BasePool := (.node gPool1p54_pool54Part0320
    gPool1p54_pool54Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0325 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0326 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0327 : BasePool := (.node gPool1p54_pool54Part0325
    gPool1p54_pool54Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0328 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0329 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0330 : BasePool := (.node gPool1p54_pool54Part0328
    gPool1p54_pool54Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0331 : BasePool := (.node gPool1p54_pool54Part0327
    gPool1p54_pool54Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0332 : BasePool := (.node gPool1p54_pool54Part0324
    gPool1p54_pool54Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0333 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0334 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0335 : BasePool := (.node gPool1p54_pool54Part0333
    gPool1p54_pool54Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0336 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0337 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0338 : BasePool := (.node gPool1p54_pool54Part0336
    gPool1p54_pool54Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0339 : BasePool := (.node gPool1p54_pool54Part0335
    gPool1p54_pool54Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0340 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0341 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0342 : BasePool := (.node gPool1p54_pool54Part0340
    gPool1p54_pool54Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0343 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0344 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0345 : BasePool := (.node gPool1p54_pool54Part0343
    gPool1p54_pool54Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0346 : BasePool := (.node gPool1p54_pool54Part0342
    gPool1p54_pool54Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0347 : BasePool := (.node gPool1p54_pool54Part0339
    gPool1p54_pool54Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0348 : BasePool := (.node gPool1p54_pool54Part0332
    gPool1p54_pool54Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0349 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0350 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0351 : BasePool := (.node gPool1p54_pool54Part0349
    gPool1p54_pool54Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0352 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0353 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0354 : BasePool := (.node gPool1p54_pool54Part0352
    gPool1p54_pool54Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0355 : BasePool := (.node gPool1p54_pool54Part0351
    gPool1p54_pool54Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0356 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0357 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0358 : BasePool := (.node gPool1p54_pool54Part0356
    gPool1p54_pool54Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0359 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0360 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0361 : BasePool := (.node gPool1p54_pool54Part0359
    gPool1p54_pool54Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0362 : BasePool := (.node gPool1p54_pool54Part0358
    gPool1p54_pool54Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0363 : BasePool := (.node gPool1p54_pool54Part0355
    gPool1p54_pool54Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0364 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0365 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0366 : BasePool := (.node gPool1p54_pool54Part0364
    gPool1p54_pool54Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0367 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0368 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0369 : BasePool := (.node gPool1p54_pool54Part0367
    gPool1p54_pool54Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0370 : BasePool := (.node gPool1p54_pool54Part0366
    gPool1p54_pool54Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0371 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0372 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0373 : BasePool := (.node gPool1p54_pool54Part0371
    gPool1p54_pool54Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0374 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0375 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0376 : BasePool := (.node gPool1p54_pool54Part0374
    gPool1p54_pool54Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0377 : BasePool := (.node gPool1p54_pool54Part0373
    gPool1p54_pool54Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0378 : BasePool := (.node gPool1p54_pool54Part0370
    gPool1p54_pool54Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0379 : BasePool := (.node gPool1p54_pool54Part0363
    gPool1p54_pool54Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0380 : BasePool := (.node gPool1p54_pool54Part0348
    gPool1p54_pool54Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0381 : BasePool := (.node gPool1p54_pool54Part0317
    gPool1p54_pool54Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0382 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0383 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0384 : BasePool := (.node gPool1p54_pool54Part0382
    gPool1p54_pool54Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0385 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0386 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0387 : BasePool := (.node gPool1p54_pool54Part0385
    gPool1p54_pool54Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0388 : BasePool := (.node gPool1p54_pool54Part0384
    gPool1p54_pool54Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0389 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0390 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0391 : BasePool := (.node gPool1p54_pool54Part0389
    gPool1p54_pool54Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0392 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0393 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0394 : BasePool := (.node gPool1p54_pool54Part0392
    gPool1p54_pool54Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0395 : BasePool := (.node gPool1p54_pool54Part0391
    gPool1p54_pool54Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0396 : BasePool := (.node gPool1p54_pool54Part0388
    gPool1p54_pool54Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0397 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0398 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0399 : BasePool := (.node gPool1p54_pool54Part0397
    gPool1p54_pool54Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0400 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0401 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0402 : BasePool := (.node gPool1p54_pool54Part0400
    gPool1p54_pool54Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0403 : BasePool := (.node gPool1p54_pool54Part0399
    gPool1p54_pool54Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0404 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0405 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0406 : BasePool := (.node gPool1p54_pool54Part0404
    gPool1p54_pool54Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0407 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0408 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0409 : BasePool := (.node gPool1p54_pool54Part0407
    gPool1p54_pool54Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0410 : BasePool := (.node gPool1p54_pool54Part0406
    gPool1p54_pool54Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0411 : BasePool := (.node gPool1p54_pool54Part0403
    gPool1p54_pool54Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0412 : BasePool := (.node gPool1p54_pool54Part0396
    gPool1p54_pool54Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0413 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0414 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0415 : BasePool := (.node gPool1p54_pool54Part0413
    gPool1p54_pool54Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0416 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0417 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0418 : BasePool := (.node gPool1p54_pool54Part0416
    gPool1p54_pool54Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0419 : BasePool := (.node gPool1p54_pool54Part0415
    gPool1p54_pool54Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0420 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0421 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0422 : BasePool := (.node gPool1p54_pool54Part0420
    gPool1p54_pool54Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0423 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0424 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0425 : BasePool := (.node gPool1p54_pool54Part0423
    gPool1p54_pool54Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0426 : BasePool := (.node gPool1p54_pool54Part0422
    gPool1p54_pool54Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0427 : BasePool := (.node gPool1p54_pool54Part0419
    gPool1p54_pool54Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0428 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0429 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0430 : BasePool := (.node gPool1p54_pool54Part0428
    gPool1p54_pool54Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0431 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0432 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0433 : BasePool := (.node gPool1p54_pool54Part0431
    gPool1p54_pool54Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0434 : BasePool := (.node gPool1p54_pool54Part0430
    gPool1p54_pool54Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0435 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0436 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0437 : BasePool := (.node gPool1p54_pool54Part0435
    gPool1p54_pool54Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0438 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0439 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0440 : BasePool := (.node gPool1p54_pool54Part0438
    gPool1p54_pool54Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0441 : BasePool := (.node gPool1p54_pool54Part0437
    gPool1p54_pool54Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0442 : BasePool := (.node gPool1p54_pool54Part0434
    gPool1p54_pool54Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0443 : BasePool := (.node gPool1p54_pool54Part0427
    gPool1p54_pool54Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0444 : BasePool := (.node gPool1p54_pool54Part0412
    gPool1p54_pool54Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0445 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0446 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0447 : BasePool := (.node gPool1p54_pool54Part0445
    gPool1p54_pool54Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0448 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0449 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0450 : BasePool := (.node gPool1p54_pool54Part0448
    gPool1p54_pool54Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0451 : BasePool := (.node gPool1p54_pool54Part0447
    gPool1p54_pool54Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0452 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0453 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0454 : BasePool := (.node gPool1p54_pool54Part0452
    gPool1p54_pool54Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0455 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0456 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0457 : BasePool := (.node gPool1p54_pool54Part0455
    gPool1p54_pool54Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0458 : BasePool := (.node gPool1p54_pool54Part0454
    gPool1p54_pool54Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0459 : BasePool := (.node gPool1p54_pool54Part0451
    gPool1p54_pool54Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0460 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0461 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0462 : BasePool := (.node gPool1p54_pool54Part0460
    gPool1p54_pool54Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0463 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0464 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0465 : BasePool := (.node gPool1p54_pool54Part0463
    gPool1p54_pool54Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0466 : BasePool := (.node gPool1p54_pool54Part0462
    gPool1p54_pool54Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0467 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0468 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0469 : BasePool := (.node gPool1p54_pool54Part0467
    gPool1p54_pool54Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0470 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0471 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0472 : BasePool := (.node gPool1p54_pool54Part0470
    gPool1p54_pool54Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0473 : BasePool := (.node gPool1p54_pool54Part0469
    gPool1p54_pool54Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0474 : BasePool := (.node gPool1p54_pool54Part0466
    gPool1p54_pool54Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0475 : BasePool := (.node gPool1p54_pool54Part0459
    gPool1p54_pool54Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0476 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0477 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0478 : BasePool := (.node gPool1p54_pool54Part0476
    gPool1p54_pool54Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0479 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0480 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0481 : BasePool := (.node gPool1p54_pool54Part0479
    gPool1p54_pool54Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0482 : BasePool := (.node gPool1p54_pool54Part0478
    gPool1p54_pool54Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0483 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0484 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0485 : BasePool := (.node gPool1p54_pool54Part0483
    gPool1p54_pool54Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0486 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0487 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0488 : BasePool := (.node gPool1p54_pool54Part0486
    gPool1p54_pool54Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0489 : BasePool := (.node gPool1p54_pool54Part0485
    gPool1p54_pool54Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0490 : BasePool := (.node gPool1p54_pool54Part0482
    gPool1p54_pool54Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0491 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0492 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0493 : BasePool := (.node gPool1p54_pool54Part0491
    gPool1p54_pool54Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0494 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0495 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0496 : BasePool := (.node gPool1p54_pool54Part0494
    gPool1p54_pool54Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0497 : BasePool := (.node gPool1p54_pool54Part0493
    gPool1p54_pool54Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0498 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0499 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0500 : BasePool := (.node gPool1p54_pool54Part0498
    gPool1p54_pool54Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0501 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0502 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0503 : BasePool := (.node gPool1p54_pool54Part0501
    gPool1p54_pool54Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0504 : BasePool := (.node gPool1p54_pool54Part0500
    gPool1p54_pool54Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0505 : BasePool := (.node gPool1p54_pool54Part0497
    gPool1p54_pool54Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0506 : BasePool := (.node gPool1p54_pool54Part0490
    gPool1p54_pool54Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0507 : BasePool := (.node gPool1p54_pool54Part0475
    gPool1p54_pool54Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0508 : BasePool := (.node gPool1p54_pool54Part0444
    gPool1p54_pool54Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0509 : BasePool := (.node gPool1p54_pool54Part0381
    gPool1p54_pool54Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54Part0510 : BasePool := (.node gPool1p54_pool54Part0254
    gPool1p54_pool54Part0509)

/-- Generated certificate root. -/
noncomputable def pool54 : BasePool := gPool1p54_pool54Part0510

theorem pool54_ok : poolValid 17 19 dirs17 dirs19 pool54 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
