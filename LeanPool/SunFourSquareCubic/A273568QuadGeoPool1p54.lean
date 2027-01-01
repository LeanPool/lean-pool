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
noncomputable abbrev gPool1p54_pool54_part_0000 : BasePool := (.leaf ⟨((595, -4760, 680), (-1400,
    -827, -4564), (4600, 364, -1477)), 2, 6, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0001 : BasePool := (.leaf ⟨((-1507, -3476, 3020), (-476,
    -3043,
    -3740), (4580, -1460, 605)), 3, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0002 : BasePool := (.node gPool1p54_pool54_part_0000
    gPool1p54_pool54_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0003 : BasePool := (.leaf ⟨((3859, 2912, -320), (2720,
    -3365,
    2180), (1088, -1916, -4315)), 3, 1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0004 : BasePool := (.leaf ⟨((3685, 368, -3124), (880,
    4499,
    1568),
    (3020, -1760, 3355)), 4, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0005 : BasePool := (.node gPool1p54_pool54_part_0003
    gPool1p54_pool54_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0006 : BasePool := (.node gPool1p54_pool54_part_0002
    gPool1p54_pool54_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0007 : BasePool := (.leaf ⟨((2125, 4232, 1024), (3400,
    -901,
    -3332), (-2720, 2180, -3365)), 3, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0008 : BasePool := (.leaf ⟨((-4765, -620, 620), (868,
    -2851,
    3820),
    (-124, 3868, 2915)), 3, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0009 : BasePool := (.node gPool1p54_pool54_part_0007
    gPool1p54_pool54_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0010 : BasePool := (.leaf ⟨((-2747, 3560, 1804), (2840,
    205,
    3920),
    (2804, 3280, -2203)), 3, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0011 : BasePool := (.leaf ⟨((283, 4244, 2320), (4756,
    -667,
    640), (880,
    2240, -4205)), 3, 1, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0012 : BasePool := (.node gPool1p54_pool54_part_0010
    gPool1p54_pool54_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0013 : BasePool := (.node gPool1p54_pool54_part_0009
    gPool1p54_pool54_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0014 : BasePool := (.node gPool1p54_pool54_part_0006
    gPool1p54_pool54_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0015 : BasePool := (.leaf ⟨((-59, -4840, -212), (488,
    205,
    -4816), (4820, -80, 485)), 3, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0016 : BasePool := (.leaf ⟨((187, -4216, -2380), (4616,
    -563, 1360),
    (-1460, -2320, 3995)), 4, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0017 : BasePool := (.node gPool1p54_pool54_part_0015
    gPool1p54_pool54_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0018 : BasePool := (.leaf ⟨((-4195, 1108, -2156), (1340,
    -2531,
    -3908), (-2020, -3980, 1885)), 4, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0019 : BasePool := (.leaf ⟨((2405, -1760, 3820), (4000,
    -403,
    -2704), (1300, 4496, 1253)), 4, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0020 : BasePool := (.node gPool1p54_pool54_part_0018
    gPool1p54_pool54_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0021 : BasePool := (.node gPool1p54_pool54_part_0017
    gPool1p54_pool54_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0022 : BasePool := (.leaf ⟨((2221, -4280, 472),
    (-4072, -1915, 1796), (-1400, -1220, -4475)), 1, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0023 : BasePool := (.leaf ⟨((-221, 4828, 340), (-340,
    -355, 4820), (4828, 196, 355)), 1, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0024 : BasePool := (.node gPool1p54_pool54_part_0022
    gPool1p54_pool54_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0025 : BasePool := (.leaf ⟨((-2555, -1720, -3740),
    (-3656,
    -1075, 2992), (-1892, 4400, -731)), 3, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0026 : BasePool := (.leaf ⟨((-3475, -800, 3280), (-32,
    -4699,
    -1180), (3376, -868, 3365)), 4, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0027 : BasePool := (.node gPool1p54_pool54_part_0025
    gPool1p54_pool54_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0028 : BasePool := (.node gPool1p54_pool54_part_0024
    gPool1p54_pool54_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0029 : BasePool := (.node gPool1p54_pool54_part_0021
    gPool1p54_pool54_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0030 : BasePool := (.node gPool1p54_pool54_part_0014
    gPool1p54_pool54_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0031 : BasePool := (.leaf ⟨((1075, 968,
    4624), (3400, -3451, -68), (3280, 3260, -1445)), 3, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0032 : BasePool := (.leaf ⟨((-1445, -3740, -2720),
    (4580, -763, -1384), (640, -2984, 3763)), 1, 5, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0033 : BasePool := (.node gPool1p54_pool54_part_0031
    gPool1p54_pool54_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0034 : BasePool := (.leaf ⟨((-605, -2684, 3988),
    (-3020, -2915, -2420), (3740, -2788, -1309)), 1, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0035 : BasePool := (.leaf ⟨((-1915, -1796, -4072),
    (1220, -4475, 1400), (-4280, -472, 2221)), 3, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0036 : BasePool := (.node gPool1p54_pool54_part_0034
    gPool1p54_pool54_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0037 : BasePool := (.node gPool1p54_pool54_part_0033
    gPool1p54_pool54_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0038 : BasePool := (.leaf ⟨((3013,
    -3400, -1684), (-2840, -595, -3880), (2516, 3400, -2363)), 4, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0039 : BasePool := (.leaf ⟨((-1459,
    4000, 2312), (-4288, -2075, 884), (1720, -1780, 4165)), 3, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0040 : BasePool := (.node gPool1p54_pool54_part_0038
    gPool1p54_pool54_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0041 : BasePool := (.leaf ⟨((4165,
    -520, -2420), (1496, -3245, 3272), (-1972, -3560, -2629)), 3, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0042 : BasePool := (.leaf ⟨((1565, 3796,
    2572), (1220, 2275, -4100), (-4420, 1972, -221)), 4, 6, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0043 : BasePool := (.node gPool1p54_pool54_part_0041
    gPool1p54_pool54_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0044 : BasePool := (.node gPool1p54_pool54_part_0040
    gPool1p54_pool54_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0045 : BasePool := (.node gPool1p54_pool54_part_0037
    gPool1p54_pool54_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0046 : BasePool := (.leaf ⟨((-1565, 4268, 1676), (220,
    -1699, 4532), (4580, 1540, 355)), 4, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0047 : BasePool := (.leaf ⟨((-2555,
    1960, 3620), (-680, -4403, 1904), (4060, 496, 2597)), 2, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0048 : BasePool := (.node gPool1p54_pool54_part_0046
    gPool1p54_pool54_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0049 : BasePool := (.leaf ⟨((901,
    1340, 4568), (-68, -4645, 1376), (4760, -320, -845)), 4, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0050 : BasePool := (.leaf ⟨((2053, -3896,
    2020), (2296, -947, -4160), (3740, 2720, 1445)), 1, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0051 : BasePool := (.node gPool1p54_pool54_part_0049
    gPool1p54_pool54_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0052 : BasePool := (.node gPool1p54_pool54_part_0048
    gPool1p54_pool54_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0053 : BasePool := (.leaf ⟨((4645,
    -1244, 592), (-220, -2725, -4000), (1360, 3808, -2669)), 1, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0054 : BasePool := (.leaf ⟨((2779, -3740,
    1328), (3428, 1445, -3104), (2000, 2720, 3475)), 2, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0055 : BasePool := (.node gPool1p54_pool54_part_0053
    gPool1p54_pool54_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0056 : BasePool := (.leaf ⟨((283, -2320,
    -4244), (-880, -4205, 2240), (-4756, 640, -667)), 3, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0057 : BasePool := (.leaf ⟨((-3859, -2240,
    -1888), (1088, -3995, 2516), (-2720, 1580, 3685)), 3, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0058 : BasePool := (.node gPool1p54_pool54_part_0056
    gPool1p54_pool54_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0059 : BasePool := (.node gPool1p54_pool54_part_0055
    gPool1p54_pool54_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0060 : BasePool := (.node gPool1p54_pool54_part_0052
    gPool1p54_pool54_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0061 : BasePool := (.node gPool1p54_pool54_part_0045
    gPool1p54_pool54_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0062 : BasePool := (.node gPool1p54_pool54_part_0030
    gPool1p54_pool54_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0063 : BasePool := (.leaf ⟨((4301, 1360, 1768), (-368,
    -3355, 3476), (2200, -3220, -2875)), 4, 2,
    14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0064 : BasePool := (.leaf ⟨((-2149, -1868, -3920), (2380,
    -4165, 680), (-3632, -1624, 2765)), 4, 4, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0065 : BasePool := (.node gPool1p54_pool54_part_0063
    gPool1p54_pool54_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0066 : BasePool := (.leaf ⟨((-2885, -1036, 3752), (2380,
    -4165, 680), (3080, 2248, 2989)), 4, 5, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0067 : BasePool := (.leaf ⟨((205, -488, 4816), (4840,
    -59,
    -212), (80, 4820, 485)), 1, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0068 : BasePool := (.node gPool1p54_pool54_part_0066
    gPool1p54_pool54_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0069 : BasePool := (.node gPool1p54_pool54_part_0065
    gPool1p54_pool54_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0070 : BasePool := (.leaf ⟨((-3397, -1720, -2996),
    (-3160,
    3245, 1720), (1396, 3160, -3397)), 2, 2, 13,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0071 : BasePool := (.leaf ⟨((-3995, 80, -2740), (1360,
    -4147, -2104), (-2380, -2504, 3397)), 4, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0072 : BasePool := (.node gPool1p54_pool54_part_0070
    gPool1p54_pool54_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0073 : BasePool := (.leaf ⟨((-595, -2312, 4216), (-2840,
    -3259, -2188), (3880, -2740, -955)), 4, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0074 : BasePool := (.leaf ⟨((-3619, -92, -3220), (-3220,
    -35, 3620), (-92, 4844, -35)), 3, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0075 : BasePool := (.node gPool1p54_pool54_part_0073
    gPool1p54_pool54_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0076 : BasePool := (.node gPool1p54_pool54_part_0072
    gPool1p54_pool54_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0077 : BasePool := (.node gPool1p54_pool54_part_0069
    gPool1p54_pool54_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0078 : BasePool := (.leaf ⟨((-35, 4580, 1580), (-4436,
    605,
    -1852), (-1948, -1460, 4189)), 4, 3, 9,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0079 : BasePool := (.leaf ⟨((-221, -340, 4828), (-4828,
    355,
    -196), (-340, -4820, -355)), 3, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0080 : BasePool := (.node gPool1p54_pool54_part_0078
    gPool1p54_pool54_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0081 : BasePool := (.leaf ⟨((595, -680, 4760), (-56,
    4795,
    692), (-4808, -140, 581)), 2, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0082 : BasePool := (.leaf ⟨((-355, -196, 4828), (4820,
    -355,
    340), (340, 4828, 221)), 2, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0083 : BasePool := (.node gPool1p54_pool54_part_0081
    gPool1p54_pool54_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0084 : BasePool := (.node gPool1p54_pool54_part_0080
    gPool1p54_pool54_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0085 : BasePool := (.leaf ⟨((-4445, 980, -1660), (1660,
    4067, -2044), (980, -2444, -4067)), 4, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0086 : BasePool := (.leaf ⟨((-4165, 2380, -680), (2444,
    4165, -392), (392, -680, -4781)), 4, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0087 : BasePool := (.node gPool1p54_pool54_part_0085
    gPool1p54_pool54_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0088 : BasePool := (.leaf ⟨((-3013, 2840, 2516), (3400,
    595,
    3400), (1684, 3880, -2363)), 1, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0089 : BasePool := (.leaf ⟨((4613,
    -484, 1400), (1316, -763, -4600), (680, 4760, -595)), 1, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0090 : BasePool := (.node gPool1p54_pool54_part_0088
    gPool1p54_pool54_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0091 : BasePool := (.node gPool1p54_pool54_part_0087
    gPool1p54_pool54_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0092 : BasePool := (.node gPool1p54_pool54_part_0084
    gPool1p54_pool54_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0093 : BasePool := (.node gPool1p54_pool54_part_0077
    gPool1p54_pool54_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0094 : BasePool := (.leaf ⟨((3749, 3068, 80), (-2300,
    2725,
    3280), (2032, -2576, 3565)), 1, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0095 : BasePool := (.leaf ⟨((-59, 212, 4840), (4820,
    -485,
    80), (488, 4816, -205)), 3, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0096 : BasePool := (.node gPool1p54_pool54_part_0094
    gPool1p54_pool54_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0097 : BasePool := (.leaf ⟨((-563, 4784, -520), (4784,
    613,
    460), (520, -460, -4795)), 4, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0098 : BasePool := (.leaf ⟨((1955, 340,
    4420), (-3740, -2467, 1844), (2380, -4156, -733)), 4, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0099 : BasePool := (.node gPool1p54_pool54_part_0097
    gPool1p54_pool54_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0100 : BasePool := (.node gPool1p54_pool54_part_0096
    gPool1p54_pool54_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0101 : BasePool := (.leaf ⟨((1885, -1972, 4004), (-4420,
    -221, 1972), (-620, -4420, -1885)), 4, 5, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0102 : BasePool := (.leaf ⟨((2917, -3860, -256), (3220,
    2245, 2840), (-2144, -1880, 3917)), 2, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0103 : BasePool := (.node gPool1p54_pool54_part_0101
    gPool1p54_pool54_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0104 : BasePool := (.leaf ⟨((-485, 4820, -80), (-4564,
    -485,
    -1552), (-1552, -80, 4589)), 3, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0105 : BasePool := (.leaf ⟨((3365,
    3332, -1024), (-2180, 901, -4232), (-2720, 3400, 2125)), 1, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0106 : BasePool := (.node gPool1p54_pool54_part_0104
    gPool1p54_pool54_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0107 : BasePool := (.node gPool1p54_pool54_part_0103
    gPool1p54_pool54_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0108 : BasePool := (.node gPool1p54_pool54_part_0100
    gPool1p54_pool54_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0109 : BasePool := (.leaf ⟨((-1445, -4540, 880), (68,
    901,
    4760), (-4624, 1432, -205)), 3, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0110 : BasePool := (.leaf ⟨((-4795, -680, 140), (-680,
    4403,
    -1904), (140, -1904, -4453)), 3, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0111 : BasePool := (.node gPool1p54_pool54_part_0109
    gPool1p54_pool54_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0112 : BasePool := (.leaf ⟨((-2011, -1852, -4000), (700,
    -4475, 1720), (-4352, 136, 2125)), 1, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0113 : BasePool := (.leaf ⟨((2405, -3700, 2000), (-3980,
    -2747, -296), (1360, -1496, -4403)), 1, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0114 : BasePool := (.node gPool1p54_pool54_part_0112
    gPool1p54_pool54_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0115 : BasePool := (.node gPool1p54_pool54_part_0111
    gPool1p54_pool54_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0116 : BasePool := (.leaf ⟨((485, 3980, 2720), (2956,
    -2405,
    2992), (3808, 1360, -2669)), 1, 3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0117 : BasePool := (.leaf ⟨((4301, 2200, 368), (1768,
    -2875,
    -3476), (-1360, 3220, -3355)), 3, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0118 : BasePool := (.node gPool1p54_pool54_part_0116
    gPool1p54_pool54_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0119 : BasePool := (.leaf ⟨((-3923, -136, -2840), (2264,
    -3077, -2980), (-1720, -3740, 2555)), 3, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0120 : BasePool := (.leaf ⟨((2765, 3032, 2576), (-680,
    3451,
    -3332), (-3920, 1540, 2395)), 1, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0121 : BasePool := (.node gPool1p54_pool54_part_0119
    gPool1p54_pool54_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0122 : BasePool := (.node gPool1p54_pool54_part_0118
    gPool1p54_pool54_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0123 : BasePool := (.node gPool1p54_pool54_part_0115
    gPool1p54_pool54_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0124 : BasePool := (.node gPool1p54_pool54_part_0108
    gPool1p54_pool54_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0125 : BasePool := (.node gPool1p54_pool54_part_0093
    gPool1p54_pool54_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0126 : BasePool := (.node gPool1p54_pool54_part_0062
    gPool1p54_pool54_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0127 : BasePool := (.leaf ⟨((1757, 3124, 3260), (4324,
    -157,
    -2180),
    (-1300, 3700, -2845)), 3, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0128 : BasePool := (.leaf ⟨((-851, 3832, -2840), (-2200,
    -2875, -3220),
    (-4232, 724, 2245)), 1, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0129 : BasePool := (.node gPool1p54_pool54_part_0127
    gPool1p54_pool54_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0130 : BasePool := (.leaf ⟨((2885, 56, -3892), (-3080,
    2995,
    -2240),
    (2380, 3808, 1819)), 1, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0131 : BasePool := (.leaf ⟨((-563, -2320, 4216), (1360,
    3995, 2380), (-4616,
    1460, 187)), 3, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0132 : BasePool := (.node gPool1p54_pool54_part_0130
    gPool1p54_pool54_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0133 : BasePool := (.node gPool1p54_pool54_part_0129
    gPool1p54_pool54_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0134 : BasePool := (.leaf ⟨((-3451, -3332, -680), (-1540,
    2395,
    -3920), (3032, -2576, -2765)), 4, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0135 : BasePool := (.leaf ⟨((595, -680, 4760), (-4600,
    -1477, 364),
    (1400, -4564, -827)), 2, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0136 : BasePool := (.node gPool1p54_pool54_part_0134
    gPool1p54_pool54_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0137 : BasePool := (.leaf ⟨((-3355, 3020, 1760), (2380,
    187,
    4216),
    (2560, 3784, -1613)), 1, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0138 : BasePool := (.leaf ⟨((2917, -2144, -3220), (-256,
    3917, -2840),
    (3860, 1880, 2245)), 2, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0139 : BasePool := (.node gPool1p54_pool54_part_0137
    gPool1p54_pool54_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0140 : BasePool := (.node gPool1p54_pool54_part_0136
    gPool1p54_pool54_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0141 : BasePool := (.node gPool1p54_pool54_part_0133
    gPool1p54_pool54_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0142 : BasePool := (.leaf ⟨((-37, -4420, -1984), (3260,
    1445, -3280), (3584, -1360, 2963)), 1, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0143 : BasePool := (.leaf ⟨((-4315, -1564, -1552), (2020,
    -1445, -4160), (880, -4352, 1939)), 1, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0144 : BasePool := (.node gPool1p54_pool54_part_0142
    gPool1p54_pool54_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0145 : BasePool := (.leaf ⟨((-2765, 3032, -2576),
    (-680, -3451, -3332), (-3920, -1540, 2395)), 3, 6, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0146 : BasePool := (.leaf ⟨((-1507, 3476, 3020),
    (476, -3043, 3740), (4580, 1460, 605)), 1, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0147 : BasePool := (.node gPool1p54_pool54_part_0145
    gPool1p54_pool54_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0148 : BasePool := (.node gPool1p54_pool54_part_0144
    gPool1p54_pool54_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0149 : BasePool := (.leaf ⟨((-667, -4756,
    640), (-4244, 283, -2320), (2240, -880, -4205)), 2, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0150 : BasePool := (.leaf ⟨((773, -3364, -3400),
    (1564, -3077, 3400), (-4520, -1640, 595)), 1, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0151 : BasePool := (.node gPool1p54_pool54_part_0149
    gPool1p54_pool54_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0152 : BasePool := (.leaf ⟨((283, 4244, -2320),
    (4756, -667, -640), (-880, -2240, -4205)), 4, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0153 : BasePool := (.leaf ⟨((2405, -3980, 1360), (-3700,
    -2747, -1496), (2000, -296, -4403)), 4, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0154 : BasePool := (.node gPool1p54_pool54_part_0152
    gPool1p54_pool54_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0155 : BasePool := (.node gPool1p54_pool54_part_0151
    gPool1p54_pool54_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0156 : BasePool := (.node gPool1p54_pool54_part_0148
    gPool1p54_pool54_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0157 : BasePool := (.node gPool1p54_pool54_part_0141
    gPool1p54_pool54_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0158 : BasePool := (.leaf ⟨((3805, 1220, -2740), (-340,
    4573, 1564), (2980, -1036, 3677)), 4, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0159 : BasePool := (.leaf ⟨((-4315, 2020, 880), (1564,
    1445,
    4352), (1552, 4160, -1939)), 4, 2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0160 : BasePool := (.node gPool1p54_pool54_part_0158
    gPool1p54_pool54_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0161 : BasePool := (.leaf ⟨((-731, 4708, 880), (-3740,
    -5,
    -3080), (-2992, -1144, 3635)), 1, 4, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0162 : BasePool := (.leaf ⟨((3589,
    -2020, 2552), (-1052, -4315, -1936), (3080, 880, -3635)), 4, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0163 : BasePool := (.node gPool1p54_pool54_part_0161
    gPool1p54_pool54_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0164 : BasePool := (.node gPool1p54_pool54_part_0160
    gPool1p54_pool54_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0165 : BasePool := (.leaf ⟨((2333, 4060, -1244), (-2740,
    355, -3980), (-3244, 2620, 2467)), 4, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0166 : BasePool := (.leaf ⟨((4685, 1120, 520), (-1088,
    4709,
    -340), (-584, 212, 4805)), 4, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0167 : BasePool := (.node gPool1p54_pool54_part_0165
    gPool1p54_pool54_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0168 : BasePool := (.leaf ⟨((-2075, -3280, -2900),
    (-3824,
    -205, 2968), (-2132, 3560, -2501)), 3, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0169 : BasePool := (.leaf ⟨((-3397, 1720, 2996), (3160,
    3245, 1720), (-1396, 3160, -3397)), 3, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0170 : BasePool := (.node gPool1p54_pool54_part_0168
    gPool1p54_pool54_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0171 : BasePool := (.node gPool1p54_pool54_part_0167
    gPool1p54_pool54_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0172 : BasePool := (.node gPool1p54_pool54_part_0164
    gPool1p54_pool54_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0173 : BasePool := (.leaf ⟨((-3323, -3236, 1400), (1564,
    -3077, -3400), (3160, -1880, 3155)), 2, 4,
    7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0174 : BasePool := (.leaf ⟨((4685, -1120, 520), (1088,
    4709,
    340), (-584, -212, 4805)), 2, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0175 : BasePool := (.node gPool1p54_pool54_part_0173
    gPool1p54_pool54_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0176 : BasePool := (.leaf ⟨((3805, -1220, 2740), (340,
    4573,
    1564), (-2980, -1036, 3677)), 1, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0177 : BasePool := (.leaf ⟨((2275, 4100, -1220), (3092,
    -2531, -2740), (-2956, 508, -3805)), 3, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0178 : BasePool := (.node gPool1p54_pool54_part_0176
    gPool1p54_pool54_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0179 : BasePool := (.node gPool1p54_pool54_part_0175
    gPool1p54_pool54_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0180 : BasePool := (.leaf ⟨((-3763, -640, -2984), (2720,
    1445, -3740), (1384, -4580, -763)), 2, 2,
    13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0181 : BasePool := (.leaf ⟨((-1339, 4652, 200), (980,
    485,
    -4720), (-4552, -1264, -1075)), 1, 4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0182 : BasePool := (.node gPool1p54_pool54_part_0180
    gPool1p54_pool54_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0183 : BasePool := (.leaf ⟨((4165, -2420, 520), (-1972,
    -2629, 3560), (-1496, -3272, -3245)), 1, 4, 18,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0184 : BasePool := (.leaf ⟨((4445, -1780, 740), (-1916,
    -3875, 2188), (-212, -2300, -4259)), 1, 3, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0185 : BasePool := (.node gPool1p54_pool54_part_0183
    gPool1p54_pool54_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0186 : BasePool := (.node gPool1p54_pool54_part_0182
    gPool1p54_pool54_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0187 : BasePool := (.node gPool1p54_pool54_part_0179
    gPool1p54_pool54_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0188 : BasePool := (.node gPool1p54_pool54_part_0172
    gPool1p54_pool54_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0189 : BasePool := (.node gPool1p54_pool54_part_0157
    gPool1p54_pool54_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0190 : BasePool := (.leaf ⟨((4765, -620, -620), (868,
    2851,
    3820),
    (-124, -3868, 2915)), 1, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0191 : BasePool := (.leaf ⟨((2275, -700, 4220), (4012,
    -1309, -2380), (1484,
    4612, -35)), 4, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0192 : BasePool := (.node gPool1p54_pool54_part_0190
    gPool1p54_pool54_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0193 : BasePool := (.leaf ⟨((4709, -800, -812), (1088,
    2125,
    4216), (-340,
    -4280, 2245)), 4, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0194 : BasePool := (.leaf ⟨((3805, -1220, 2740), (-2956,
    -2275, 3092), (508, -4100,
    -2531)), 1, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0195 : BasePool := (.node gPool1p54_pool54_part_0193
    gPool1p54_pool54_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0196 : BasePool := (.node gPool1p54_pool54_part_0192
    gPool1p54_pool54_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0197 : BasePool := (.leaf ⟨((187, 4084, -2600), (884,
    -2587,
    -4000),
    (-4760, -320, -845)), 1, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0198 : BasePool := (.leaf ⟨((-157, 3076, -3740), (2924,
    3043, 2380), (3860,
    -2180, -1955)), 4, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0199 : BasePool := (.node gPool1p54_pool54_part_0197
    gPool1p54_pool54_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0200 : BasePool := (.leaf ⟨((-4475, -1220, 1400), (1796,
    -1915, 4072),
    (-472, 4280, 2221)), 2, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0201 : BasePool := (.leaf ⟨((1309, 4220, -1988), (-4012,
    -35, -2716), (-2380,
    2380, 3485)), 3, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0202 : BasePool := (.node gPool1p54_pool54_part_0200
    gPool1p54_pool54_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0203 : BasePool := (.node gPool1p54_pool54_part_0199
    gPool1p54_pool54_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0204 : BasePool := (.node gPool1p54_pool54_part_0196
    gPool1p54_pool54_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0205 : BasePool := (.leaf ⟨((-1445, 4112, 2116), (-1360,
    1741, -4312), (-4420, -1880, 635)), 3, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0206 : BasePool := (.leaf ⟨((1445, -880, -4540), (-1360,
    -4627, 464), (-4420, 1136, -1627)), 1, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0207 : BasePool := (.node gPool1p54_pool54_part_0205
    gPool1p54_pool54_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0208 : BasePool := (.leaf ⟨((3805, -2740, -1220),
    (2980, 3677, 1036), (340, -1564, 4573)), 3, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0209 : BasePool := (.leaf ⟨((-2125, -4216, -1088), (1720,
    -1925, 4100), (-4000, 1412, 2341)), 2, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0210 : BasePool := (.node gPool1p54_pool54_part_0208
    gPool1p54_pool54_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0211 : BasePool := (.node gPool1p54_pool54_part_0207
    gPool1p54_pool54_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0212 : BasePool := (.leaf ⟨((1133, 4144, 2240),
    (-1456, -1883, 4220), (4480, -1660, 805)), 3, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0213 : BasePool := (.leaf ⟨((1885, -772, 4396), (-620,
    -4771, -572), (4420, -340, -1955)), 3, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0214 : BasePool := (.node gPool1p54_pool54_part_0212
    gPool1p54_pool54_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0215 : BasePool := (.leaf ⟨((773, -3400, -3364),
    (-4520, 595, -1640), (1564, 3400, -3077)), 1, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0216 : BasePool := (.leaf ⟨((-563, -520, -4784), (-520,
    4795, -460), (4784, 460, -613)), 3, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0217 : BasePool := (.node gPool1p54_pool54_part_0215
    gPool1p54_pool54_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0218 : BasePool := (.node gPool1p54_pool54_part_0214
    gPool1p54_pool54_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0219 : BasePool := (.node gPool1p54_pool54_part_0211
    gPool1p54_pool54_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0220 : BasePool := (.node gPool1p54_pool54_part_0204
    gPool1p54_pool54_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0221 : BasePool := (.leaf ⟨((37,
    3260, -3584), (-4420, -1445, -1360), (-1984, 3280, 2963)), 3, 2, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0222 : BasePool := (.leaf ⟨((2629, 3272,
    2420), (-3560, 3245, -520), (-1972, -1496, 4165)), 4, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0223 : BasePool := (.node gPool1p54_pool54_part_0221
    gPool1p54_pool54_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0224 : BasePool := (.leaf ⟨((-3485,
    -3220, 980), (-3332, 3101, -1660), (476, -1868, -4445)), 4, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0225 : BasePool := (.leaf ⟨((-1339, -4652,
    -200), (-980, 485, -4720), (4552, -1264, -1075)), 4, 1, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0226 : BasePool := (.node gPool1p54_pool54_part_0224
    gPool1p54_pool54_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0227 : BasePool := (.node gPool1p54_pool54_part_0223
    gPool1p54_pool54_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0228 : BasePool := (.leaf ⟨((2333,
    -4060, 1244), (2740, 355, -3980), (3244, 2620, 2467)), 1, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0229 : BasePool := (.leaf ⟨((2149, -3920,
    -1868), (3632, 2765, -1624), (2380, -680, 4165)), 1, 2, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0230 : BasePool := (.node gPool1p54_pool54_part_0228
    gPool1p54_pool54_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0231 : BasePool := (.leaf ⟨((1445,
    -4160, -2020), (2720, -947, 3896), (-3740, -2296, 2053)), 3, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0232 : BasePool := (.leaf ⟨((3995, 1580,
    -2240), (2516, -3685, 1888), (-1088, -2720, -3859)), 2, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0233 : BasePool := (.node gPool1p54_pool54_part_0231
    gPool1p54_pool54_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0234 : BasePool := (.node gPool1p54_pool54_part_0230
    gPool1p54_pool54_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0235 : BasePool := (.node gPool1p54_pool54_part_0227
    gPool1p54_pool54_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0236 : BasePool := (.leaf ⟨((2765, 880, 3880), (-2896,
    3685,
    1228), (-2728, -3020, 2629)), 4, 3, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0237 : BasePool := (.leaf ⟨((2125, -4280, -800), (4216,
    2245, -812), (1088, -340, 4709)), 1, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0238 : BasePool := (.node gPool1p54_pool54_part_0236
    gPool1p54_pool54_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0239 : BasePool := (.leaf ⟨((1885, 4004, 1972), (-620,
    -1885, 4420), (4420, -1972, -221)), 3, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0240 : BasePool := (.leaf ⟨((-4301,
    -368, -2200), (1360, 3355, -3220), (1768, -3476, -2875)), 2, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0241 : BasePool := (.node gPool1p54_pool54_part_0239
    gPool1p54_pool54_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0242 : BasePool := (.node gPool1p54_pool54_part_0238
    gPool1p54_pool54_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0243 : BasePool := (.leaf ⟨((581, -4660, -1192), (4492,
    955,
    -1544), (1720, -920, 4435)), 1, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0244 : BasePool := (.leaf ⟨((-2747,
    -3700, 1496), (-3980, 2405, -1360), (296, -2000, -4403)), 4, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0245 : BasePool := (.node gPool1p54_pool54_part_0243
    gPool1p54_pool54_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0246 : BasePool := (.leaf ⟨((-2851, 620, -3868), (-868,
    -4765, -124), (-3820, 620, 2915)), 1, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0247 : BasePool := (.leaf ⟨((2693,
    -2600, -3076), (3640, 3155, 520), (1724, -2600, 3707)), 3, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0248 : BasePool := (.node gPool1p54_pool54_part_0246
    gPool1p54_pool54_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0249 : BasePool := (.node gPool1p54_pool54_part_0245
    gPool1p54_pool54_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0250 : BasePool := (.node gPool1p54_pool54_part_0242
    gPool1p54_pool54_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0251 : BasePool := (.node gPool1p54_pool54_part_0235
    gPool1p54_pool54_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0252 : BasePool := (.node gPool1p54_pool54_part_0220
    gPool1p54_pool54_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0253 : BasePool := (.node gPool1p54_pool54_part_0189
    gPool1p54_pool54_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0254 : BasePool := (.node gPool1p54_pool54_part_0126
    gPool1p54_pool54_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0255 : BasePool := (.leaf ⟨((4645, -1340, 320), (-68,
    901,
    4760), (-1376,
    -4568, 845)), 2, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0256 : BasePool := (.leaf ⟨((-4475, 1400, 1220), (-472,
    2221, -4280), (-1796, -4072,
    -1915)), 4, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0257 : BasePool := (.node gPool1p54_pool54_part_0255
    gPool1p54_pool54_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0258 : BasePool := (.leaf ⟨((-4315, 1552, 1564), (-880,
    1939, -4352), (-2020,
    -4160, -1445)), 4, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0259 : BasePool := (.leaf ⟨((2221, 4072, -1400), (-4280,
    1915, -1220), (-472, 1796,
    4475)), 1, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0260 : BasePool := (.node gPool1p54_pool54_part_0258
    gPool1p54_pool54_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0261 : BasePool := (.node gPool1p54_pool54_part_0257
    gPool1p54_pool54_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0262 : BasePool := (.leaf ⟨((1477, 364, -4600), (4564,
    -827,
    1400), (-680,
    -4760, -595)), 2, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0263 : BasePool := (.leaf ⟨((-4709, -1120, -212), (1088,
    -4685, 584), (-340, 520,
    4805)), 3, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0264 : BasePool := (.node gPool1p54_pool54_part_0262
    gPool1p54_pool54_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0265 : BasePool := (.leaf ⟨((-1075, 4168, 2224), (3400,
    -901, 3332), (3280, 2300,
    -2725)), 4, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0266 : BasePool := (.leaf ⟨((-4195, 1628, -1796), (-140,
    3421, 3428), (2420, 3020,
    -2915)), 2, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0267 : BasePool := (.node gPool1p54_pool54_part_0265
    gPool1p54_pool54_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0268 : BasePool := (.node gPool1p54_pool54_part_0264
    gPool1p54_pool54_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0269 : BasePool := (.node gPool1p54_pool54_part_0261
    gPool1p54_pool54_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0270 : BasePool := (.leaf ⟨((-955, 920, 4660), (3880,
    2893,
    224),
    (-2740, 3776, -1307)), 2, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0271 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0272 : BasePool := (.node gPool1p54_pool54_part_0270
    gPool1p54_pool54_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0273 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0274 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0275 : BasePool := (.node gPool1p54_pool54_part_0273
    gPool1p54_pool54_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0276 : BasePool := (.node gPool1p54_pool54_part_0272
    gPool1p54_pool54_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0277 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0278 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0279 : BasePool := (.node gPool1p54_pool54_part_0277
    gPool1p54_pool54_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0280 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0281 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0282 : BasePool := (.node gPool1p54_pool54_part_0280
    gPool1p54_pool54_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0283 : BasePool := (.node gPool1p54_pool54_part_0279
    gPool1p54_pool54_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0284 : BasePool := (.node gPool1p54_pool54_part_0276
    gPool1p54_pool54_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0285 : BasePool := (.node gPool1p54_pool54_part_0269
    gPool1p54_pool54_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0286 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0287 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0288 : BasePool := (.node gPool1p54_pool54_part_0286
    gPool1p54_pool54_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0289 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0290 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0291 : BasePool := (.node gPool1p54_pool54_part_0289
    gPool1p54_pool54_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0292 : BasePool := (.node gPool1p54_pool54_part_0288
    gPool1p54_pool54_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0293 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0294 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0295 : BasePool := (.node gPool1p54_pool54_part_0293
    gPool1p54_pool54_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0296 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0297 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0298 : BasePool := (.node gPool1p54_pool54_part_0296
    gPool1p54_pool54_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0299 : BasePool := (.node gPool1p54_pool54_part_0295
    gPool1p54_pool54_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0300 : BasePool := (.node gPool1p54_pool54_part_0292
    gPool1p54_pool54_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0301 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0302 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0303 : BasePool := (.node gPool1p54_pool54_part_0301
    gPool1p54_pool54_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0304 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0305 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0306 : BasePool := (.node gPool1p54_pool54_part_0304
    gPool1p54_pool54_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0307 : BasePool := (.node gPool1p54_pool54_part_0303
    gPool1p54_pool54_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0308 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0309 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0310 : BasePool := (.node gPool1p54_pool54_part_0308
    gPool1p54_pool54_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0311 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0312 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0313 : BasePool := (.node gPool1p54_pool54_part_0311
    gPool1p54_pool54_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0314 : BasePool := (.node gPool1p54_pool54_part_0310
    gPool1p54_pool54_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0315 : BasePool := (.node gPool1p54_pool54_part_0307
    gPool1p54_pool54_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0316 : BasePool := (.node gPool1p54_pool54_part_0300
    gPool1p54_pool54_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0317 : BasePool := (.node gPool1p54_pool54_part_0285
    gPool1p54_pool54_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0318 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0319 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0320 : BasePool := (.node gPool1p54_pool54_part_0318
    gPool1p54_pool54_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0321 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0322 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0323 : BasePool := (.node gPool1p54_pool54_part_0321
    gPool1p54_pool54_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0324 : BasePool := (.node gPool1p54_pool54_part_0320
    gPool1p54_pool54_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0325 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0326 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0327 : BasePool := (.node gPool1p54_pool54_part_0325
    gPool1p54_pool54_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0328 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0329 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0330 : BasePool := (.node gPool1p54_pool54_part_0328
    gPool1p54_pool54_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0331 : BasePool := (.node gPool1p54_pool54_part_0327
    gPool1p54_pool54_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0332 : BasePool := (.node gPool1p54_pool54_part_0324
    gPool1p54_pool54_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0333 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0334 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0335 : BasePool := (.node gPool1p54_pool54_part_0333
    gPool1p54_pool54_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0336 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0337 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0338 : BasePool := (.node gPool1p54_pool54_part_0336
    gPool1p54_pool54_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0339 : BasePool := (.node gPool1p54_pool54_part_0335
    gPool1p54_pool54_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0340 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0341 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0342 : BasePool := (.node gPool1p54_pool54_part_0340
    gPool1p54_pool54_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0343 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0344 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0345 : BasePool := (.node gPool1p54_pool54_part_0343
    gPool1p54_pool54_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0346 : BasePool := (.node gPool1p54_pool54_part_0342
    gPool1p54_pool54_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0347 : BasePool := (.node gPool1p54_pool54_part_0339
    gPool1p54_pool54_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0348 : BasePool := (.node gPool1p54_pool54_part_0332
    gPool1p54_pool54_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0349 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0350 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0351 : BasePool := (.node gPool1p54_pool54_part_0349
    gPool1p54_pool54_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0352 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0353 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0354 : BasePool := (.node gPool1p54_pool54_part_0352
    gPool1p54_pool54_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0355 : BasePool := (.node gPool1p54_pool54_part_0351
    gPool1p54_pool54_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0356 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0357 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0358 : BasePool := (.node gPool1p54_pool54_part_0356
    gPool1p54_pool54_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0359 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0360 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0361 : BasePool := (.node gPool1p54_pool54_part_0359
    gPool1p54_pool54_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0362 : BasePool := (.node gPool1p54_pool54_part_0358
    gPool1p54_pool54_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0363 : BasePool := (.node gPool1p54_pool54_part_0355
    gPool1p54_pool54_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0364 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0365 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0366 : BasePool := (.node gPool1p54_pool54_part_0364
    gPool1p54_pool54_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0367 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0368 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0369 : BasePool := (.node gPool1p54_pool54_part_0367
    gPool1p54_pool54_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0370 : BasePool := (.node gPool1p54_pool54_part_0366
    gPool1p54_pool54_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0371 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0372 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0373 : BasePool := (.node gPool1p54_pool54_part_0371
    gPool1p54_pool54_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0374 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0375 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0376 : BasePool := (.node gPool1p54_pool54_part_0374
    gPool1p54_pool54_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0377 : BasePool := (.node gPool1p54_pool54_part_0373
    gPool1p54_pool54_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0378 : BasePool := (.node gPool1p54_pool54_part_0370
    gPool1p54_pool54_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0379 : BasePool := (.node gPool1p54_pool54_part_0363
    gPool1p54_pool54_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0380 : BasePool := (.node gPool1p54_pool54_part_0348
    gPool1p54_pool54_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0381 : BasePool := (.node gPool1p54_pool54_part_0317
    gPool1p54_pool54_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0382 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0383 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0384 : BasePool := (.node gPool1p54_pool54_part_0382
    gPool1p54_pool54_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0385 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0386 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0387 : BasePool := (.node gPool1p54_pool54_part_0385
    gPool1p54_pool54_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0388 : BasePool := (.node gPool1p54_pool54_part_0384
    gPool1p54_pool54_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0389 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0390 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0391 : BasePool := (.node gPool1p54_pool54_part_0389
    gPool1p54_pool54_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0392 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0393 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0394 : BasePool := (.node gPool1p54_pool54_part_0392
    gPool1p54_pool54_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0395 : BasePool := (.node gPool1p54_pool54_part_0391
    gPool1p54_pool54_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0396 : BasePool := (.node gPool1p54_pool54_part_0388
    gPool1p54_pool54_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0397 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0398 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0399 : BasePool := (.node gPool1p54_pool54_part_0397
    gPool1p54_pool54_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0400 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0401 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0402 : BasePool := (.node gPool1p54_pool54_part_0400
    gPool1p54_pool54_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0403 : BasePool := (.node gPool1p54_pool54_part_0399
    gPool1p54_pool54_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0404 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0405 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0406 : BasePool := (.node gPool1p54_pool54_part_0404
    gPool1p54_pool54_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0407 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0408 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0409 : BasePool := (.node gPool1p54_pool54_part_0407
    gPool1p54_pool54_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0410 : BasePool := (.node gPool1p54_pool54_part_0406
    gPool1p54_pool54_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0411 : BasePool := (.node gPool1p54_pool54_part_0403
    gPool1p54_pool54_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0412 : BasePool := (.node gPool1p54_pool54_part_0396
    gPool1p54_pool54_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0413 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0414 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0415 : BasePool := (.node gPool1p54_pool54_part_0413
    gPool1p54_pool54_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0416 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0417 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0418 : BasePool := (.node gPool1p54_pool54_part_0416
    gPool1p54_pool54_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0419 : BasePool := (.node gPool1p54_pool54_part_0415
    gPool1p54_pool54_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0420 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0421 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0422 : BasePool := (.node gPool1p54_pool54_part_0420
    gPool1p54_pool54_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0423 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0424 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0425 : BasePool := (.node gPool1p54_pool54_part_0423
    gPool1p54_pool54_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0426 : BasePool := (.node gPool1p54_pool54_part_0422
    gPool1p54_pool54_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0427 : BasePool := (.node gPool1p54_pool54_part_0419
    gPool1p54_pool54_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0428 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0429 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0430 : BasePool := (.node gPool1p54_pool54_part_0428
    gPool1p54_pool54_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0431 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0432 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0433 : BasePool := (.node gPool1p54_pool54_part_0431
    gPool1p54_pool54_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0434 : BasePool := (.node gPool1p54_pool54_part_0430
    gPool1p54_pool54_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0435 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0436 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0437 : BasePool := (.node gPool1p54_pool54_part_0435
    gPool1p54_pool54_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0438 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0439 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0440 : BasePool := (.node gPool1p54_pool54_part_0438
    gPool1p54_pool54_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0441 : BasePool := (.node gPool1p54_pool54_part_0437
    gPool1p54_pool54_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0442 : BasePool := (.node gPool1p54_pool54_part_0434
    gPool1p54_pool54_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0443 : BasePool := (.node gPool1p54_pool54_part_0427
    gPool1p54_pool54_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0444 : BasePool := (.node gPool1p54_pool54_part_0412
    gPool1p54_pool54_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0445 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0446 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0447 : BasePool := (.node gPool1p54_pool54_part_0445
    gPool1p54_pool54_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0448 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0449 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0450 : BasePool := (.node gPool1p54_pool54_part_0448
    gPool1p54_pool54_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0451 : BasePool := (.node gPool1p54_pool54_part_0447
    gPool1p54_pool54_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0452 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0453 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0454 : BasePool := (.node gPool1p54_pool54_part_0452
    gPool1p54_pool54_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0455 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0456 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0457 : BasePool := (.node gPool1p54_pool54_part_0455
    gPool1p54_pool54_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0458 : BasePool := (.node gPool1p54_pool54_part_0454
    gPool1p54_pool54_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0459 : BasePool := (.node gPool1p54_pool54_part_0451
    gPool1p54_pool54_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0460 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0461 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0462 : BasePool := (.node gPool1p54_pool54_part_0460
    gPool1p54_pool54_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0463 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0464 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0465 : BasePool := (.node gPool1p54_pool54_part_0463
    gPool1p54_pool54_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0466 : BasePool := (.node gPool1p54_pool54_part_0462
    gPool1p54_pool54_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0467 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0468 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0469 : BasePool := (.node gPool1p54_pool54_part_0467
    gPool1p54_pool54_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0470 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0471 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0472 : BasePool := (.node gPool1p54_pool54_part_0470
    gPool1p54_pool54_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0473 : BasePool := (.node gPool1p54_pool54_part_0469
    gPool1p54_pool54_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0474 : BasePool := (.node gPool1p54_pool54_part_0466
    gPool1p54_pool54_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0475 : BasePool := (.node gPool1p54_pool54_part_0459
    gPool1p54_pool54_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0476 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0477 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0478 : BasePool := (.node gPool1p54_pool54_part_0476
    gPool1p54_pool54_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0479 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0480 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0481 : BasePool := (.node gPool1p54_pool54_part_0479
    gPool1p54_pool54_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0482 : BasePool := (.node gPool1p54_pool54_part_0478
    gPool1p54_pool54_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0483 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0484 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0485 : BasePool := (.node gPool1p54_pool54_part_0483
    gPool1p54_pool54_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0486 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0487 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0488 : BasePool := (.node gPool1p54_pool54_part_0486
    gPool1p54_pool54_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0489 : BasePool := (.node gPool1p54_pool54_part_0485
    gPool1p54_pool54_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0490 : BasePool := (.node gPool1p54_pool54_part_0482
    gPool1p54_pool54_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0491 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0492 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0493 : BasePool := (.node gPool1p54_pool54_part_0491
    gPool1p54_pool54_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0494 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0495 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0496 : BasePool := (.node gPool1p54_pool54_part_0494
    gPool1p54_pool54_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0497 : BasePool := (.node gPool1p54_pool54_part_0493
    gPool1p54_pool54_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0498 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0499 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0500 : BasePool := (.node gPool1p54_pool54_part_0498
    gPool1p54_pool54_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0501 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0502 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0503 : BasePool := (.node gPool1p54_pool54_part_0501
    gPool1p54_pool54_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0504 : BasePool := (.node gPool1p54_pool54_part_0500
    gPool1p54_pool54_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0505 : BasePool := (.node gPool1p54_pool54_part_0497
    gPool1p54_pool54_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0506 : BasePool := (.node gPool1p54_pool54_part_0490
    gPool1p54_pool54_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0507 : BasePool := (.node gPool1p54_pool54_part_0475
    gPool1p54_pool54_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0508 : BasePool := (.node gPool1p54_pool54_part_0444
    gPool1p54_pool54_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0509 : BasePool := (.node gPool1p54_pool54_part_0381
    gPool1p54_pool54_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p54_pool54_part_0510 : BasePool := (.node gPool1p54_pool54_part_0254
    gPool1p54_pool54_part_0509)

/-- Generated certificate root. -/
noncomputable def pool54 : BasePool := gPool1p54_pool54_part_0510

theorem pool54_ok : poolValid 17 19 dirs17 dirs19 pool54 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
