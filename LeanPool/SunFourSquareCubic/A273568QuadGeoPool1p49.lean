/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p49 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool49` for the quad geo pool1p49 case. -/
noncomputable abbrev gPool1p49_pool49_part_0000 : BasePool := (.leaf ⟨((-805, 4324, 2032), (-4580,
    -1285, 920), (1360, -1768, 4301)), 4, 5, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0001 : BasePool := (.leaf ⟨((-595, -2312, 4216), (1640,
    -4091,
    -2012), (4520, 1180, 1285)), 4, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0002 : BasePool := (.node gPool1p49_pool49_part_0000
    gPool1p49_pool49_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0003 : BasePool := (.leaf ⟨((-605, -3020, 3740), (-2684,
    -2915,
    -2788), (3988, -2420, -1309)), 2, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0004 : BasePool := (.leaf ⟨((-563, 2320, -4216), (-1360,
    3995, 2380),
    (4616, 1460, 187)), 2, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0005 : BasePool := (.node gPool1p49_pool49_part_0003
    gPool1p49_pool49_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0006 : BasePool := (.node gPool1p49_pool49_part_0002
    gPool1p49_pool49_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0007 : BasePool := (.leaf ⟨((-1979, -3400, -2828),
    (-1928,
    -2125, 3904), (-3980, 2720, -485)), 3, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0008 : BasePool := (.leaf ⟨((-2075, 2900, 3280), (-2132,
    2501,
    -3560), (-3824, -2968, 205)), 3, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0009 : BasePool := (.node gPool1p49_pool49_part_0007
    gPool1p49_pool49_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0010 : BasePool := (.leaf ⟨((2509, -520, 4112), (2312,
    4165,
    -884), (-3440, 2420, 2405)), 4, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0011 : BasePool := (.leaf ⟨((-3375, -714, -3402), (-3150,
    -1377,
    3414), (-1470, 4590, 495)), 0, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0012 : BasePool := (.node gPool1p49_pool49_part_0010
    gPool1p49_pool49_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0013 : BasePool := (.node gPool1p49_pool49_part_0009
    gPool1p49_pool49_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0014 : BasePool := (.node gPool1p49_pool49_part_0006
    gPool1p49_pool49_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0015 : BasePool := (.leaf ⟨((1445, 640, 4580),
    (2720, 3763, -1384), (-3740, 2984, 763)), 3, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0016 : BasePool := (.leaf ⟨((1955, -2380, -3740), (-4316,
    -1955, -1012), (-1012, 3740, -2909)), 2, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0017 : BasePool := (.node gPool1p49_pool49_part_0015
    gPool1p49_pool49_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0018 : BasePool := (.leaf ⟨((-3365, -1916, 2912),
    (-2180, 4315, 320), (-2720, -1088, -3859)), 2, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0019 : BasePool := (.leaf ⟨((4301, -2200, -368),
    (-1768, -2875, -3476), (1360, 3220, -3355)), 2, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0020 : BasePool := (.node gPool1p49_pool49_part_0018
    gPool1p49_pool49_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0021 : BasePool := (.node gPool1p49_pool49_part_0017
    gPool1p49_pool49_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0022 : BasePool := (.leaf ⟨((2725,
    -3280, 2300), (2224, -1075, -4168), (3332, 3400, 901)), 4, 2, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0023 : BasePool := (.leaf ⟨((349, 980,
    -4732), (3332, -3485, -476), (-3500, -3220, -925)), 4, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0024 : BasePool := (.node gPool1p49_pool49_part_0022
    gPool1p49_pool49_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0025 : BasePool := (.leaf ⟨((1713,
    -4266, 1530), (-4050, -2175, -1530), (2034, -738, -4335)), 0, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0026 : BasePool := (.leaf ⟨((581, -1192,
    -4660), (-1720, -4435, 920), (-4492, 1544, -955)), 1, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0027 : BasePool := (.node gPool1p49_pool49_part_0025
    gPool1p49_pool49_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0028 : BasePool := (.node gPool1p49_pool49_part_0024
    gPool1p49_pool49_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0029 : BasePool := (.node gPool1p49_pool49_part_0021
    gPool1p49_pool49_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0030 : BasePool := (.node gPool1p49_pool49_part_0014
    gPool1p49_pool49_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0031 : BasePool := (.leaf ⟨((1715, 4520, 320), (3992,
    -1669,
    2180), (2144, -508, -4315)), 1, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0032 : BasePool := (.leaf ⟨((-1741, 1880, 4112), (-4312,
    635, -2116), (-1360, -4420, 1445)), 1, 2, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0033 : BasePool := (.node gPool1p49_pool49_part_0031
    gPool1p49_pool49_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0034 : BasePool := (.leaf ⟨((485, 2720, 3980), (3808,
    -2669,
    1360), (2956, 2992, -2405)), 1, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0035 : BasePool := (.leaf ⟨((1019, 1208, 4580), (-520,
    4685,
    -1120), (-4708, -256, 1115)), 1, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0036 : BasePool := (.node gPool1p49_pool49_part_0034
    gPool1p49_pool49_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0037 : BasePool := (.node gPool1p49_pool49_part_0033
    gPool1p49_pool49_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0038 : BasePool := (.leaf ⟨((2125, 3400, 2720), (2168,
    -3451, 2620), (3776, 68, -3035)), 2, 1, 3,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0039 : BasePool := (.leaf ⟨((749, -2368, -4160), (-4160,
    -2405, 620), (-2368, 3476, -2405)), 2, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0040 : BasePool := (.node gPool1p49_pool49_part_0038
    gPool1p49_pool49_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0041 : BasePool := (.leaf ⟨((-1445, 4540, -880), (-68,
    901,
    4760), (4624, 1432, -205)), 2, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0042 : BasePool := (.leaf ⟨((1379, -2900, -3628), (772,
    3875, -2804), (4580, 220, 1565)), 3, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0043 : BasePool := (.node gPool1p49_pool49_part_0041
    gPool1p49_pool49_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0044 : BasePool := (.node gPool1p49_pool49_part_0040
    gPool1p49_pool49_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0045 : BasePool := (.node gPool1p49_pool49_part_0037
    gPool1p49_pool49_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0046 : BasePool := (.leaf ⟨((-1307, -4624, -620), (-3376,
    493, 3440), (-3220, 1360, -3355)), 3, 4,
    2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0047 : BasePool := (.leaf ⟨((1285, 4580, 920), (2908,
    -1531,
    3560), (3656, -392, -3155)), 4, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0048 : BasePool := (.node gPool1p49_pool49_part_0046
    gPool1p49_pool49_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0049 : BasePool := (.leaf ⟨((355, -2620, -4060), (-1516,
    3805, -2588), (4588, 1460, -541)), 4, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0050 : BasePool := (.leaf ⟨((-4315, 1936, -1052), (-880,
    -3635, -3080), (-2020, -2552, 3589)), 4, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0051 : BasePool := (.node gPool1p49_pool49_part_0049
    gPool1p49_pool49_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0052 : BasePool := (.node gPool1p49_pool49_part_0048
    gPool1p49_pool49_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0053 : BasePool := (.leaf ⟨((635, 4732, -824), (-4420,
    901,
    1768), (1880, 520, 4435)), 4, 5, 11,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0054 : BasePool := (.leaf ⟨((-2995, -3584, 1288), (1120,
    -2395, -4060), (3640, -2212, 2309)), 4, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0055 : BasePool := (.node gPool1p49_pool49_part_0053
    gPool1p49_pool49_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0056 : BasePool := (.leaf ⟨((-205, 2152, 4336), (2840,
    -3461, 1852), (3920, 2620, -1115)), 4, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0057 : BasePool := (.leaf ⟨((3485, -1148, -3164), (-2380,
    -4061, -1148), (-2380, 2380, -3485)), 4, 5, 18,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0058 : BasePool := (.node gPool1p49_pool49_part_0056
    gPool1p49_pool49_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0059 : BasePool := (.node gPool1p49_pool49_part_0055
    gPool1p49_pool49_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0060 : BasePool := (.node gPool1p49_pool49_part_0052
    gPool1p49_pool49_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0061 : BasePool := (.node gPool1p49_pool49_part_0045
    gPool1p49_pool49_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0062 : BasePool := (.node gPool1p49_pool49_part_0030
    gPool1p49_pool49_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0063 : BasePool := (.leaf ⟨((2875, 1720, -3500), (-1256,
    4525, 1192),
    (3692, 200, 3131)), 1, 2, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0064 : BasePool := (.leaf ⟨((2075, 4364, 352), (-1780,
    485,
    4480), (4000,
    -2048, 1811)), 2, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0065 : BasePool := (.node gPool1p49_pool49_part_0063
    gPool1p49_pool49_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0066 : BasePool := (.leaf ⟨((2725, -220, -4000), (-1244,
    -4645, -592),
    (-3808, 1360, -2669)), 4, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0067 : BasePool := (.leaf ⟨((3995, 2380, 1360), (-2636,
    3995, 752), (-752,
    -1360, 4589)), 4, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0068 : BasePool := (.node gPool1p49_pool49_part_0066
    gPool1p49_pool49_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0069 : BasePool := (.node gPool1p49_pool49_part_0065
    gPool1p49_pool49_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0070 : BasePool := (.leaf ⟨((-2203, 3920, -1804), (3280,
    205, -3560),
    (-2804, -2840, -2747)), 1, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0071 : BasePool := (.leaf ⟨((-2011, 2980, -3248), (3748,
    3035, 464), (2320,
    -2320, -3565)), 4, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0072 : BasePool := (.node gPool1p49_pool49_part_0070
    gPool1p49_pool49_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0073 : BasePool := (.leaf ⟨((1309, -2420, -3988), (2788,
    -2915, 2684),
    (-3740, -3020, 605)), 2, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0074 : BasePool := (.leaf ⟨((3245, 3160, -1720), (-1720,
    3397, 2996), (3160,
    -1396, 3397)), 3, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0075 : BasePool := (.node gPool1p49_pool49_part_0073
    gPool1p49_pool49_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0076 : BasePool := (.node gPool1p49_pool49_part_0072
    gPool1p49_pool49_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0077 : BasePool := (.node gPool1p49_pool49_part_0069
    gPool1p49_pool49_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0078 : BasePool := (.leaf ⟨((-1619, -3880, 2408), (-1592,
    -1915, -4156), (4280, -2180, -635)), 4, 2, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0079 : BasePool := (.leaf ⟨((-1885, -3980, 2020), (620,
    -2405,
    -4160), (4420, -1360, 1445)), 4, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0080 : BasePool := (.node gPool1p49_pool49_part_0078
    gPool1p49_pool49_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0081 : BasePool := (.leaf ⟨((3355, -3440, 620), (1760,
    2405,
    3820), (-3020, -2420, 2915)), 2, 0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0082 : BasePool := (.leaf ⟨((-3043, -724, -3700), (-476,
    -4643,
    1300), (-3740, 1180, 2845)), 1, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0083 : BasePool := (.node gPool1p49_pool49_part_0081
    gPool1p49_pool49_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0084 : BasePool := (.node gPool1p49_pool49_part_0080
    gPool1p49_pool49_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0085 : BasePool := (.leaf ⟨((1253, -3820, -2704),
    (1300, -2405, 4000), (-4496, -1760, 403)), 1, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0086 : BasePool := (.leaf ⟨((-3995, 2608, 844), (-1360,
    -3181, 3392), (2380, 2560, 3355)), 1, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0087 : BasePool := (.node gPool1p49_pool49_part_0085
    gPool1p49_pool49_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0088 : BasePool := (.leaf ⟨((2405, 4160, 620), (-4000,
    2483, -1144), (-1300, 56, 4667)), 1, 6, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0089 : BasePool := (.leaf ⟨((205, 4336, 2152), (3920,
    1115,
    -2620), (-2840, 1852, -3461)), 1, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0090 : BasePool := (.node gPool1p49_pool49_part_0088
    gPool1p49_pool49_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0091 : BasePool := (.node gPool1p49_pool49_part_0087
    gPool1p49_pool49_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0092 : BasePool := (.node gPool1p49_pool49_part_0084
    gPool1p49_pool49_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0093 : BasePool := (.node gPool1p49_pool49_part_0077
    gPool1p49_pool49_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0094 : BasePool := (.leaf ⟨((-2845,
    3740, 1180), (-212, 1309, -4660), (-3916, -2788, -605)), 2, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0095 : BasePool := (.leaf ⟨((-35, -1580,
    4580), (-1948, -4189, -1460), (4436, -1852, -605)), 2, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0096 : BasePool := (.node gPool1p49_pool49_part_0094
    gPool1p49_pool49_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0097 : BasePool := (.leaf ⟨((989, 2300,
    -4148), (-2452, 3875, 1564), (4060, 1780, 1955)), 2, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0098 : BasePool := (.leaf ⟨((-4475, 1720, -700),
    (1816, 4435, -712), (388, -920, -4741)), 2, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0099 : BasePool := (.node gPool1p49_pool49_part_0097
    gPool1p49_pool49_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0100 : BasePool := (.node gPool1p49_pool49_part_0096
    gPool1p49_pool49_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0101 : BasePool := (.leaf ⟨((1019, 4580,
    -1208), (-4708, 1115, 256), (520, 1120, 4685)), 2, 2, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0102 : BasePool := (.leaf ⟨((-187, -4840, -116),
    (4760, -205, 880), (-884, -80, 4763)), 2, 2, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0103 : BasePool := (.node gPool1p49_pool49_part_0101
    gPool1p49_pool49_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0104 : BasePool := (.leaf ⟨((-947, -2720, 3896),
    (4160, 1445, 2020), (-2296, 3740, 2053)), 2, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0105 : BasePool := (.leaf ⟨((-2555, 4060, 680), (-3620,
    -2597, 1904), (1960, 496, 4403)), 2, 5, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0106 : BasePool := (.node gPool1p49_pool49_part_0104
    gPool1p49_pool49_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0107 : BasePool := (.node gPool1p49_pool49_part_0103
    gPool1p49_pool49_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0108 : BasePool := (.node gPool1p49_pool49_part_0100
    gPool1p49_pool49_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0109 : BasePool := (.leaf ⟨((35, -4612,
    -1484), (2380, 1309, -4012), (4220, -700, 2275)), 2, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0110 : BasePool := (.leaf ⟨((-973, -4664, -880),
    (4664, -773, -1060), (880, -1060, 4645)), 3, 1, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0111 : BasePool := (.node gPool1p49_pool49_part_0109
    gPool1p49_pool49_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0112 : BasePool := (.leaf ⟨((3805, -2620,
    -1460), (-1516, 355, -4588), (2588, 4060, -541)), 3, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0113 : BasePool := (.leaf ⟨((1811, 4480, -352),
    (2048, -485, 4364), (4000, -1780, -2075)), 3, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0114 : BasePool := (.node gPool1p49_pool49_part_0112
    gPool1p49_pool49_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0115 : BasePool := (.node gPool1p49_pool49_part_0111
    gPool1p49_pool49_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0116 : BasePool := (.leaf ⟨((1715,
    -4520, 320), (-3176, -955, 3532), (-3232, -1460, -3301)), 3, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0117 : BasePool := (.leaf ⟨((-1915,
    -3224, 3068), (-520, -3155, -3640), (4420, -1768, 901)), 3, 5, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0118 : BasePool := (.node gPool1p49_pool49_part_0116
    gPool1p49_pool49_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0119 : BasePool := (.leaf ⟨((2765, -3632, -1624), (3920,
    2149, 1868), (-680, -2380, 4165)), 3, 6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0120 : BasePool := (.leaf ⟨((635,
    4312, -2116), (1880, 1741, 4112), (4420, -1360, -1445)), 3, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0121 : BasePool := (.node gPool1p49_pool49_part_0119
    gPool1p49_pool49_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0122 : BasePool := (.node gPool1p49_pool49_part_0118
    gPool1p49_pool49_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0123 : BasePool := (.node gPool1p49_pool49_part_0115
    gPool1p49_pool49_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0124 : BasePool := (.node gPool1p49_pool49_part_0108
    gPool1p49_pool49_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0125 : BasePool := (.node gPool1p49_pool49_part_0093
    gPool1p49_pool49_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0126 : BasePool := (.node gPool1p49_pool49_part_0062
    gPool1p49_pool49_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0127 : BasePool := (.leaf ⟨((4165, -2380, 680), (308,
    1819,
    4480), (-2456, -3808,
    1715)), 4, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0128 : BasePool := (.leaf ⟨((-35, 3620, -3220), (-1268,
    3101, 3500), (4676, 868, 925)), 4,
    1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0129 : BasePool := (.node gPool1p49_pool49_part_0127
    gPool1p49_pool49_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0130 : BasePool := (.leaf ⟨((-1115, -2620, 3920), (-1852,
    -3461, -2840), (4336, -2152,
    -205)), 4, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0131 : BasePool := (.leaf ⟨((-1955, 3860, 2180), (3332,
    2851, -2060), (-2924, 668, -3805)),
    4, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0132 : BasePool := (.node gPool1p49_pool49_part_0130
    gPool1p49_pool49_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0133 : BasePool := (.node gPool1p49_pool49_part_0129
    gPool1p49_pool49_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0134 : BasePool := (.leaf ⟨((-4627, 880, -1136), (-1360,
    -1445, 4420), (464, 4540,
    1627)), 4, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0135 : BasePool := (.leaf ⟨((-3565, 2320, 2320), (464,
    -3035, 3748), (3248, 2980, 2011)),
    4, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0136 : BasePool := (.node gPool1p49_pool49_part_0134
    gPool1p49_pool49_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0137 : BasePool := (.leaf ⟨((-955, -4748, 136), (2060,
    -539,
    -4352), (4280, -800, 2125)), 4,
    5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0138 : BasePool := (.leaf ⟨((205, -4624, -1432), (880,
    1445,
    -4540), (4760, -68, 901)), 4, 5, 2,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0139 : BasePool := (.node gPool1p49_pool49_part_0137
    gPool1p49_pool49_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0140 : BasePool := (.node gPool1p49_pool49_part_0136
    gPool1p49_pool49_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0141 : BasePool := (.node gPool1p49_pool49_part_0133
    gPool1p49_pool49_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0142 : BasePool := (.leaf ⟨((1925, 4216, -1412), (-1720,
    2125, 4000), (4100, -1088,
    2341)), 4, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0143 : BasePool := (.leaf ⟨((-1075, -4664, -752), (4280,
    -635, -2180), (2000, -1148, 4261)),
    4, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0144 : BasePool := (.node gPool1p49_pool49_part_0142
    gPool1p49_pool49_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0145 : BasePool := (.leaf ⟨((1955, 1564, -4148), (-1780,
    -3875, -2300), (-4060, 2452,
    -989)), 4, 5, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0146 : BasePool := (.leaf ⟨((355, -3652, 3164), (2740,
    -2461, -3148), (3980, 2020, 1885)),
    4, 5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0147 : BasePool := (.node gPool1p49_pool49_part_0145
    gPool1p49_pool49_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0148 : BasePool := (.node gPool1p49_pool49_part_0144
    gPool1p49_pool49_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0149 : BasePool := (.leaf ⟨((-955, 136, -4748), (4280,
    2125,
    -800), (2060, -4352,
    -539)), 4, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0150 : BasePool := (.leaf ⟨((845, -2600, 4000), (1640,
    3973,
    2236), (-4480, 964, 1573)), 4,
    6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0151 : BasePool := (.node gPool1p49_pool49_part_0149
    gPool1p49_pool49_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0152 : BasePool := (.leaf ⟨((-1955, 2180, 3860), (-2924,
    -3805, 668), (3332, -2060, 2851)), 4,
    2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0153 : BasePool := (.leaf ⟨((3397, -3160, -1396), (1720,
    3245, -3160), (2996, 1720, 3397)), 4, 3, 7,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0154 : BasePool := (.node gPool1p49_pool49_part_0152
    gPool1p49_pool49_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0155 : BasePool := (.node gPool1p49_pool49_part_0151
    gPool1p49_pool49_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0156 : BasePool := (.node gPool1p49_pool49_part_0148
    gPool1p49_pool49_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0157 : BasePool := (.node gPool1p49_pool49_part_0141
    gPool1p49_pool49_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0158 : BasePool := (.leaf ⟨((2693, -2600, 3076), (3640,
    3155, -520), (-1724,
    2600, 3707)), 4, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0159 : BasePool := (.leaf ⟨((2875, -1720, 3500), (1256,
    4525, 1192), (-3692, 200,
    3131)), 4, 3, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0160 : BasePool := (.node gPool1p49_pool49_part_0158
    gPool1p49_pool49_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0161 : BasePool := (.leaf ⟨((-283, 880, 4756), (-2320,
    -4205, 640), (4244, -2240,
    667)), 4, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0162 : BasePool := (.leaf ⟨((3077, 2980, -2264), (-3740,
    2555, -1720), (136, 2840, 3923)), 4,
    2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0163 : BasePool := (.node gPool1p49_pool49_part_0161
    gPool1p49_pool49_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0164 : BasePool := (.node gPool1p49_pool49_part_0160
    gPool1p49_pool49_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0165 : BasePool := (.leaf ⟨((35, 1580, 4580), (2380,
    -3995,
    1360), (4220, 2240,
    -805)), 1, 0, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0166 : BasePool := (.leaf ⟨((-3155, 3160, -1880), (1400,
    3323, 3236), (3400, 1564, -3077)),
    1, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0167 : BasePool := (.node gPool1p49_pool49_part_0165
    gPool1p49_pool49_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0168 : BasePool := (.leaf ⟨((1123, 4420, -1636), (-1780,
    1955, 4060), (4364, -340, 2077)),
    2, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0169 : BasePool := (.leaf ⟨((485, 3980, -2720), (2956,
    -2405, -2992), (-3808, -1360, -2669)), 2, 2,
    4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0170 : BasePool := (.node gPool1p49_pool49_part_0168
    gPool1p49_pool49_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0171 : BasePool := (.node gPool1p49_pool49_part_0167
    gPool1p49_pool49_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0172 : BasePool := (.node gPool1p49_pool49_part_0164
    gPool1p49_pool49_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0173 : BasePool := (.leaf ⟨((-2333, -2740, -3244), (4060,
    -355, -2620), (1244,
    -3980, 2467)), 4, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0174 : BasePool := (.leaf ⟨((2847, -2754, 2790), (-3510,
    -255, 3330), (-1746, -3978,
    -2145)), 0, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0175 : BasePool := (.node gPool1p49_pool49_part_0173
    gPool1p49_pool49_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0176 : BasePool := (.leaf ⟨((-3875, 2452, -1564), (-2300,
    -989, 4148), (1780, 4060,
    1955)), 2, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0177 : BasePool := (.leaf ⟨((-1115, 4336, -1852), (-3920,
    205, 2840), (2620, 2152, 3461)),
    2, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0178 : BasePool := (.node gPool1p49_pool49_part_0176
    gPool1p49_pool49_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0179 : BasePool := (.node gPool1p49_pool49_part_0175
    gPool1p49_pool49_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0180 : BasePool := (.leaf ⟨((-3245, -2552, -2536),
    (-3160,
    389, 3652), (-1720,
    4100, -1925)), 2, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0181 : BasePool := (.leaf ⟨((-3355, 2560, 2380), (-3392,
    -3181, -1360), (844,
    -2608, 3995)), 4, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0182 : BasePool := (.node gPool1p49_pool49_part_0180
    gPool1p49_pool49_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0183 : BasePool := (.leaf ⟨((-2611, 1360, -3848), (4048,
    1445, -2236), (520,
    -4420, -1915)), 4, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0184 : BasePool := (.leaf ⟨((-2963, -3280, -1984), (1360,
    1445, -4420), (3584,
    -3260, 37)), 4, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0185 : BasePool := (.node gPool1p49_pool49_part_0183
    gPool1p49_pool49_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0186 : BasePool := (.node gPool1p49_pool49_part_0182
    gPool1p49_pool49_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0187 : BasePool := (.node gPool1p49_pool49_part_0179
    gPool1p49_pool49_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0188 : BasePool := (.node gPool1p49_pool49_part_0172
    gPool1p49_pool49_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0189 : BasePool := (.node gPool1p49_pool49_part_0157
    gPool1p49_pool49_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0190 : BasePool := (.leaf ⟨((3485, 2716,
    -1988), (-2380, -35, -4220), (-2380, 4012, 1309)), 4, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0191 : BasePool := (.leaf ⟨((-355, 2620, 4060),
    (-3980, -2467, 1244), (2740, -3244, 2333)), 4, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0192 : BasePool := (.node gPool1p49_pool49_part_0190
    gPool1p49_pool49_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0193 : BasePool := (.leaf ⟨((3035, -464, 3748),
    (2320, -3565, -2320), (2980, 3248, -2011)), 4, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0194 : BasePool := (.leaf ⟨((-563, -4784, 520), (-4784,
    613, 460), (-520, -460, -4795)), 1, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0195 : BasePool := (.node gPool1p49_pool49_part_0193
    gPool1p49_pool49_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0196 : BasePool := (.node gPool1p49_pool49_part_0192
    gPool1p49_pool49_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0197 : BasePool := (.leaf ⟨((3155, 1400, -3400),
    (920, 4037, 2516), (3560, -2284, 2363)), 1, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0198 : BasePool := (.leaf ⟨((845, 320, 4760), (-4000,
    -2587, 884), (2600, -4084, -187)), 1, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0199 : BasePool := (.node gPool1p49_pool49_part_0197
    gPool1p49_pool49_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0200 : BasePool := (.leaf ⟨((4195, 460, 2380), (-2020,
    3293, 2924), (-1340, -3524, 3043)), 1, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0201 : BasePool := (.leaf ⟨((5, 4004, -2728), (-220,
    -2725,
    -4000), (-4840, 128, 179)), 1, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0202 : BasePool := (.node gPool1p49_pool49_part_0200
    gPool1p49_pool49_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0203 : BasePool := (.node gPool1p49_pool49_part_0199
    gPool1p49_pool49_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0204 : BasePool := (.node gPool1p49_pool49_part_0196
    gPool1p49_pool49_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0205 : BasePool := (.leaf ⟨((-3859, 320, -2912),
    (1088, -4315, -1916), (-2720, -2180, 3365)), 2, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0206 : BasePool := (.leaf ⟨((-3763, -2984, -640),
    (1384, -763, -4580), (2720, -3740, 1445)), 3, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0207 : BasePool := (.node gPool1p49_pool49_part_0205
    gPool1p49_pool49_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0208 : BasePool := (.leaf ⟨((-3685, -3020,
    -880), (3124, -3355, -1568), (368, -1760, 4499)), 3, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0209 : BasePool := (.leaf ⟨((2915, 3868, 124),
    (3820, -2851, -868), (-620, 620, -4765)), 4, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0210 : BasePool := (.node gPool1p49_pool49_part_0208
    gPool1p49_pool49_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0211 : BasePool := (.node gPool1p49_pool49_part_0207
    gPool1p49_pool49_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0212 : BasePool := (.leaf ⟨((3397, 2996,
    1720), (1396, -3397, 3160), (3160, -1720, -3245)), 3, 1, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0213 : BasePool := (.leaf ⟨((-2125, -2720,
    -3400), (3776, -3035, 68), (-2168, -2620, 3451)), 3, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0214 : BasePool := (.node gPool1p49_pool49_part_0212
    gPool1p49_pool49_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0215 : BasePool := (.leaf ⟨((2555, -3740,
    1720), (-4060, -1955, 1780), (-680, -2380, -4165)), 4, 0, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0216 : BasePool := (.leaf ⟨((-2669, 1360, 3808),
    (592, 4645, -1244), (-4000, -220, -2725)), 1, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0217 : BasePool := (.node gPool1p49_pool49_part_0215
    gPool1p49_pool49_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0218 : BasePool := (.node gPool1p49_pool49_part_0214
    gPool1p49_pool49_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0219 : BasePool := (.node gPool1p49_pool49_part_0211
    gPool1p49_pool49_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0220 : BasePool := (.node gPool1p49_pool49_part_0204
    gPool1p49_pool49_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0221 : BasePool := (.leaf ⟨((3101, 3500, 1268), (-868,
    -925,
    4676), (3620, -3220, 35)), 1, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0222 : BasePool := (.leaf ⟨((805, 2032, 4324), (-1360,
    4301,
    -1768), (-4580, -920, 1285)), 1, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0223 : BasePool := (.node gPool1p49_pool49_part_0221
    gPool1p49_pool49_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0224 : BasePool := (.leaf ⟨((-3923, 136, 2840), (-2264,
    -3077, -2980), (1720, -3740, 2555)), 2, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0225 : BasePool := (.leaf ⟨((4685, -1120, 520), (256,
    -1115,
    -4708), (1208, 4580, -1019)), 2, 3, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0226 : BasePool := (.node gPool1p49_pool49_part_0224
    gPool1p49_pool49_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0227 : BasePool := (.node gPool1p49_pool49_part_0223
    gPool1p49_pool49_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0228 : BasePool := (.leaf ⟨((-925, -4732, -476), (-3500,
    349, 3332), (-3220, 980, -3485)), 2, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0229 : BasePool := (.leaf ⟨((3995, -340, -2720), (1580,
    -3643, 2776), (-2240, -3176, -2893)), 2, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0230 : BasePool := (.node gPool1p49_pool49_part_0228
    gPool1p49_pool49_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0231 : BasePool := (.leaf ⟨((4165, -2312, 884), (1720,
    1459,
    -4288), (1780, 4000, 2075)), 2, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0232 : BasePool := (.leaf ⟨((1445, -4540, 880), (-4420,
    -1627, -1136), (1360, -464, -4627)), 2, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0233 : BasePool := (.node gPool1p49_pool49_part_0231
    gPool1p49_pool49_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0234 : BasePool := (.node gPool1p49_pool49_part_0230
    gPool1p49_pool49_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0235 : BasePool := (.node gPool1p49_pool49_part_0227
    gPool1p49_pool49_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0236 : BasePool := (.leaf ⟨((-2483, 56, 4160), (1144,
    4667,
    620), (-4000, 1300, -2405)), 4,
    1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0237 : BasePool := (.leaf ⟨((-485, -1780, -4480), (3188,
    3259, -1640), (3616, -3112, 845)), 4, 1, 15,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0238 : BasePool := (.node gPool1p49_pool49_part_0236
    gPool1p49_pool49_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0239 : BasePool := (.leaf ⟨((2125, 3776, 2168), (2720,
    -3035, 2620), (3400, 68, -3451)), 4, 5, 17,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0240 : BasePool := (.leaf ⟨((2363, -2516, 3400), (2284,
    4037, 1400), (-3560, 920, 3155)), 4, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0241 : BasePool := (.node gPool1p49_pool49_part_0239
    gPool1p49_pool49_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0242 : BasePool := (.node gPool1p49_pool49_part_0238
    gPool1p49_pool49_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0243 : BasePool := (.leaf ⟨((-4699, -32, 1180), (-800,
    -3475, -3280), (868, -3376, 3365)), 4, 1,
    16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0244 : BasePool := (.leaf ⟨((-2461, -2020, 3652), (3148,
    1885, 3164), (-2740, 3980, 355)), 2, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0245 : BasePool := (.node gPool1p49_pool49_part_0243
    gPool1p49_pool49_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0246 : BasePool := (.leaf ⟨((-2125, 136, -4352), (-4280,
    -955, 2060), (-800, 4748, 539)), 4, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0247 : BasePool := (.leaf ⟨((-3355, 3220, 1360), (-620,
    1307, -4624), (-3440, -3376, -493)), 4, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0248 : BasePool := (.node gPool1p49_pool49_part_0246
    gPool1p49_pool49_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0249 : BasePool := (.node gPool1p49_pool49_part_0245
    gPool1p49_pool49_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0250 : BasePool := (.node gPool1p49_pool49_part_0242
    gPool1p49_pool49_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0251 : BasePool := (.node gPool1p49_pool49_part_0235
    gPool1p49_pool49_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0252 : BasePool := (.node gPool1p49_pool49_part_0220
    gPool1p49_pool49_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0253 : BasePool := (.node gPool1p49_pool49_part_0189
    gPool1p49_pool49_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0254 : BasePool := (.node gPool1p49_pool49_part_0126
    gPool1p49_pool49_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0255 : BasePool := (.leaf ⟨((-3451, 3260, 968), (68,
    1445,
    -4624), (-3400, -3280, -1075)), 1, 3, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0256 : BasePool := (.leaf ⟨((1741, -4312, -1360), (1880,
    -635,
    4420), (-4112, -2116, 1445)), 4, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0257 : BasePool := (.node gPool1p49_pool49_part_0255
    gPool1p49_pool49_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0258 : BasePool := (.leaf ⟨((595, -4600, 1400), (-4760,
    -763,
    -484), (680, -1316, -4613)), 4, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0259 : BasePool := (.leaf ⟨((-4445, -980, 1660), (-1660,
    4067, -2044),
    (-980, -2444, -4067)), 1, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0260 : BasePool := (.node gPool1p49_pool49_part_0258
    gPool1p49_pool49_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0261 : BasePool := (.node gPool1p49_pool49_part_0257
    gPool1p49_pool49_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0262 : BasePool := (.leaf ⟨((-2995, 1120, 3640), (2240,
    -3227, 2836), (3080, 3436, 1477)), 4, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0263 : BasePool := (.leaf ⟨((-3875, -2900, -220), (-772,
    1379,
    -4580), (2804, -3628, -1565)), 2, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0264 : BasePool := (.node gPool1p49_pool49_part_0262
    gPool1p49_pool49_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0265 : BasePool := (.leaf ⟨((-1915, 4280, 1220), (-584,
    1075, -4688), (-4412, -2000, 91)), 1, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0266 : BasePool := (.leaf ⟨((-4165, 2312, -884), (-520,
    -2509,
    -4112), (-2420, -3440, 2405)), 2, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0267 : BasePool := (.node gPool1p49_pool49_part_0265
    gPool1p49_pool49_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0268 : BasePool := (.node gPool1p49_pool49_part_0264
    gPool1p49_pool49_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0269 : BasePool := (.node gPool1p49_pool49_part_0261
    gPool1p49_pool49_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0270 : BasePool := (.leaf ⟨((1445, 3104,
    -3428), (-2720, 3475, 2000), (3740, 1328, 2779)), 2, 5, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0271 : BasePool := (.leaf ⟨((-1285, -920,
    -4580), (3656, -3155, -392), (-2908, -3560, 1531)), 4, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0272 : BasePool := (.node gPool1p49_pool49_part_0270
    gPool1p49_pool49_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0273 : BasePool := (.leaf ⟨((4645,
    -220, -1360), (1244, 2725, 3808), (592, -4000, 2669)), 4, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0274 : BasePool := (.leaf ⟨((-3903, -810,
    -2754), (2754, 255, -3978), (810, -4770, 255)), 0, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0275 : BasePool := (.node gPool1p49_pool49_part_0273
    gPool1p49_pool49_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0276 : BasePool := (.node gPool1p49_pool49_part_0272
    gPool1p49_pool49_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0277 : BasePool := (.leaf ⟨((-2011,
    4352, -700), (-4000, -2125, -1720), (-1852, -136, 4475)), 1, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0278 : BasePool := (.leaf ⟨((-1075, -3400,
    -3280), (968, -3451, 3260), (-4624, 68, 1445)), 1, 1, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0279 : BasePool := (.node gPool1p49_pool49_part_0277
    gPool1p49_pool49_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0280 : BasePool := (.leaf ⟨((-605, 4660,
    1180), (2788, 1309, -3740), (-3916, 212, -2845)), 1, 1, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0281 : BasePool := (.leaf ⟨((1757, -4324, -1300),
    (3124, 157, 3700), (-3260, -2180, 2845)), 1, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0282 : BasePool := (.node gPool1p49_pool49_part_0280
    gPool1p49_pool49_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0283 : BasePool := (.node gPool1p49_pool49_part_0279
    gPool1p49_pool49_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0284 : BasePool := (.node gPool1p49_pool49_part_0276
    gPool1p49_pool49_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0285 : BasePool := (.node gPool1p49_pool49_part_0269
    gPool1p49_pool49_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0286 : BasePool := (.leaf ⟨((3013, 3400, 1684), (2840,
    -595,
    -3880), (-2516, 3400, -2363)), 1, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0287 : BasePool := (.leaf ⟨((-763, -4600, 1316), (-4760,
    595, -680), (484, -1400, -4613)), 1, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0288 : BasePool := (.node gPool1p49_pool49_part_0286
    gPool1p49_pool49_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0289 : BasePool := (.leaf ⟨((2501, 3560, 2132), (-2968,
    -205, 3824), (2900, -3280, 2075)), 1, 3, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0290 : BasePool := (.leaf ⟨((-2333,
    2740, 3244), (-4060, -355, -2620), (-1244, -3980, 2467)), 1, 3, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0291 : BasePool := (.node gPool1p49_pool49_part_0289
    gPool1p49_pool49_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0292 : BasePool := (.node gPool1p49_pool49_part_0288
    gPool1p49_pool49_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0293 : BasePool := (.leaf ⟨((2125, -3776, -2168), (-2720,
    -3035, 2620), (-3400, 68, -3451)), 1, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0294 : BasePool := (.leaf ⟨((-4315, -1552, -1564), (880,
    1939, -4352), (2020, -4160, -1445)), 1, 6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0295 : BasePool := (.node gPool1p49_pool49_part_0293
    gPool1p49_pool49_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0296 : BasePool := (.leaf ⟨((2245, -4280, 340), (1960,
    1363,
    4216), (-3820, -1816, 2363)), 1, 6, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0297 : BasePool := (.leaf ⟨((955, 2740, 3880), (-4660,
    1307,
    224), (-920, -3776, 2893)), 1, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0298 : BasePool := (.node gPool1p49_pool49_part_0296
    gPool1p49_pool49_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0299 : BasePool := (.node gPool1p49_pool49_part_0295
    gPool1p49_pool49_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0300 : BasePool := (.node gPool1p49_pool49_part_0292
    gPool1p49_pool49_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0301 : BasePool := (.leaf ⟨((-3035, 2620, 2720), (-68,
    3451,
    -3400), (-3776, -2168, -2125)), 2, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0302 : BasePool := (.leaf ⟨((2467, 4156, -340), (-1844,
    733,
    -4420), (-3740, 2380, 1955)), 2, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0303 : BasePool := (.node gPool1p49_pool49_part_0301
    gPool1p49_pool49_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0304 : BasePool := (.leaf ⟨((3293, 3524, 460), (-2924,
    3043,
    -2380), (-2020, 1340, 4195)), 2, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0305 : BasePool := (.leaf ⟨((-1339, 200, -4652), (-4552,
    -1075, 1264), (-980, 4720, 485)), 2, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0306 : BasePool := (.node gPool1p49_pool49_part_0304
    gPool1p49_pool49_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0307 : BasePool := (.node gPool1p49_pool49_part_0303
    gPool1p49_pool49_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0308 : BasePool := (.leaf ⟨((-3077, -1640, -3364),
    (-3400,
    -595, 3400), (-1564, 4520, -773)), 2, 3, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0309 : BasePool := (.leaf ⟨((2405, 2000, 3700), (1360,
    -4403, 1496), (3980, 296, -2747)), 2, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0310 : BasePool := (.node gPool1p49_pool49_part_0308
    gPool1p49_pool49_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0311 : BasePool := (.leaf ⟨((3101, -3620, 868), (-1268,
    35,
    4676), (-3500, -3220, -925)), 4, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0312 : BasePool := (.leaf ⟨((2893, -3880, 224), (-920,
    -955,
    -4660), (3776, 2740, -1307)), 4, 2, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0313 : BasePool := (.node gPool1p49_pool49_part_0311
    gPool1p49_pool49_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0314 : BasePool := (.node gPool1p49_pool49_part_0310
    gPool1p49_pool49_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0315 : BasePool := (.node gPool1p49_pool49_part_0307
    gPool1p49_pool49_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0316 : BasePool := (.node gPool1p49_pool49_part_0300
    gPool1p49_pool49_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0317 : BasePool := (.node gPool1p49_pool49_part_0285
    gPool1p49_pool49_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0318 : BasePool := (.leaf ⟨((1115, -3920, 2620), (4336,
    -205, -2152), (1852, 2840,
    3461)), 4, 2, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0319 : BasePool := (.leaf ⟨((403, 1760, 4496), (4000,
    2405,
    -1300), (-2704, 3820, -1253)),
    4, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0320 : BasePool := (.node gPool1p49_pool49_part_0318
    gPool1p49_pool49_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0321 : BasePool := (.leaf ⟨((205, -4336, -2152), (-3920,
    1115, -2620), (2840, 1852, -3461)),
    4, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0322 : BasePool := (.leaf ⟨((-1445, -3260, 3280), (-4420,
    -37, -1984), (1360, -3584, -2963)), 1, 6,
    18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0323 : BasePool := (.node gPool1p49_pool49_part_0321
    gPool1p49_pool49_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0324 : BasePool := (.node gPool1p49_pool49_part_0320
    gPool1p49_pool49_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0325 : BasePool := (.leaf ⟨((-2125, 2720, 3400), (-3776,
    -3035, 68), (2168, -2620,
    3451)), 2, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0326 : BasePool := (.leaf ⟨((-163, -4540, 1684), (4660,
    -605, -1180), (1316, 1580, 4387)),
    2, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0327 : BasePool := (.node gPool1p49_pool49_part_0325
    gPool1p49_pool49_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0328 : BasePool := (.leaf ⟨((-3685, 1580, -2720), (3020,
    605, -3740), (-880, -4540,
    -1445)), 2, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0329 : BasePool := (.leaf ⟨((3485, -3164, -1148), (-2380,
    -3485, 2380), (-2380, -1148,
    -4061)), 4, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0330 : BasePool := (.node gPool1p49_pool49_part_0328
    gPool1p49_pool49_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0331 : BasePool := (.node gPool1p49_pool49_part_0327
    gPool1p49_pool49_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0332 : BasePool := (.node gPool1p49_pool49_part_0324
    gPool1p49_pool49_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0333 : BasePool := (.leaf ⟨((3869, 2900, -308), (-2908,
    3875,
    -44), (220, 220, 4835)), 2, 2, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0334 : BasePool := (.leaf ⟨((2125, 4216, 1088), (-4280,
    2245, -340),
    (-800, -812, 4709)), 2, 5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0335 : BasePool := (.node gPool1p49_pool49_part_0333
    gPool1p49_pool49_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0336 : BasePool := (.leaf ⟨((-635, 4280, 2180), (-4664,
    -1075, 752),
    (1148, -2000, 4261)), 4, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0337 : BasePool := (.leaf ⟨((35, -1484, 4612), (4220,
    2275,
    700), (-2380,
    4012, 1309)), 4, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0338 : BasePool := (.node gPool1p49_pool49_part_0336
    gPool1p49_pool49_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0339 : BasePool := (.node gPool1p49_pool49_part_0335
    gPool1p49_pool49_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0340 : BasePool := (.leaf ⟨((-37, 3584, -3260), (-1984,
    2963, 3280),
    (4420, 1360, 1445)), 2, 1, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0341 : BasePool := (.leaf ⟨((349, -980, -4732), (-3332,
    -3485, 476), (-3500,
    3220, -925)), 2, 3, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0342 : BasePool := (.node gPool1p49_pool49_part_0340
    gPool1p49_pool49_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0343 : BasePool := (.leaf ⟨((35, 4220, 2380), (-4580,
    805,
    -1360), (-1580,
    -2240, 3995)), 2, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0344 : BasePool := (.leaf ⟨((-3181, 3392, -1360), (-2560,
    -3355, -2380), (-2608,
    -844, 3995)), 1, 1, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0345 : BasePool := (.node gPool1p49_pool49_part_0343
    gPool1p49_pool49_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0346 : BasePool := (.node gPool1p49_pool49_part_0342
    gPool1p49_pool49_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0347 : BasePool := (.node gPool1p49_pool49_part_0339
    gPool1p49_pool49_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0348 : BasePool := (.node gPool1p49_pool49_part_0332
    gPool1p49_pool49_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0349 : BasePool := (.leaf ⟨((-205, 80, -4840), (4816,
    -485, -212), (-488, -4820, -59)), 1, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0350 : BasePool := (.leaf ⟨((-1363, -4216, -1960), (1816,
    -2363,
    3820), (-4280, 340, 2245)), 1, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0351 : BasePool := (.node gPool1p49_pool49_part_0349
    gPool1p49_pool49_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0352 : BasePool := (.leaf ⟨((-1669, 2180, -3992), (508,
    4315,
    2144), (4520, 320, -1715)), 2, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0353 : BasePool := (.leaf ⟨((-4315, -1936, -1052), (880,
    -3635, 3080),
    (-2020, 2552, 3589)), 2, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0354 : BasePool := (.node gPool1p49_pool49_part_0352
    gPool1p49_pool49_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0355 : BasePool := (.node gPool1p49_pool49_part_0351
    gPool1p49_pool49_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0356 : BasePool := (.leaf ⟨((205, 2840, -3920), (2152,
    3461,
    2620), (4336, -1852, -1115)), 3, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0357 : BasePool := (.leaf ⟨((-2893, -2240, 3176), (-2720,
    3995,
    340), (-2776, -1580, -3643)), 3, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0358 : BasePool := (.node gPool1p49_pool49_part_0356
    gPool1p49_pool49_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0359 : BasePool := (.leaf ⟨((901, 4568, 1340), (4760,
    -845,
    -320), (-68, 1376, -4645)), 4, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0360 : BasePool := (.leaf ⟨((925, -3220, 3500), (-476,
    3485,
    3332),
    (-4732, -980, 349)), 4, 2, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0361 : BasePool := (.node gPool1p49_pool49_part_0359
    gPool1p49_pool49_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0362 : BasePool := (.node gPool1p49_pool49_part_0358
    gPool1p49_pool49_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0363 : BasePool := (.node gPool1p49_pool49_part_0355
    gPool1p49_pool49_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0364 : BasePool := (.leaf ⟨((2875, 3500, -1720),
    (3692, -3131, -200), (-1256, -1192, -4525)), 4, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0365 : BasePool := (.leaf ⟨((-1955, -4060, -1780),
    (-4148, 989, 2300), (-1564, 2452, -3875)), 4, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0366 : BasePool := (.node gPool1p49_pool49_part_0364
    gPool1p49_pool49_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0367 : BasePool := (.leaf ⟨((-2995, -2240,
    -3080), (1120, 3227, -3436), (3640, -2836, -1477)), 4, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0368 : BasePool := (.leaf ⟨((-805, -740, 4720),
    (-4580, -1243, -976), (1360, -4624, -493)), 4, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0369 : BasePool := (.node gPool1p49_pool49_part_0367
    gPool1p49_pool49_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0370 : BasePool := (.node gPool1p49_pool49_part_0366
    gPool1p49_pool49_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0371 : BasePool := (.leaf ⟨((-2467,
    1844, 3740), (4156, 733, 2380), (340, 4420, -1955)), 1, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0372 : BasePool := (.leaf ⟨((2725, 220, -4000),
    (1244, -4645, 592), (-3808, -1360, -2669)), 2, 2, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0373 : BasePool := (.node gPool1p49_pool49_part_0371
    gPool1p49_pool49_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0374 : BasePool := (.leaf ⟨((2779, 3740,
    -1328), (-3428, 1445, -3104), (-2000, 2720, 3475)), 3, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0375 : BasePool := (.leaf ⟨((-3279, 1278,
    3330), (-3222, 879, -3510), (-1530, -4590, 255)), 0, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0376 : BasePool := (.node gPool1p49_pool49_part_0374
    gPool1p49_pool49_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0377 : BasePool := (.node gPool1p49_pool49_part_0373
    gPool1p49_pool49_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0378 : BasePool := (.node gPool1p49_pool49_part_0370
    gPool1p49_pool49_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0379 : BasePool := (.node gPool1p49_pool49_part_0363
    gPool1p49_pool49_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0380 : BasePool := (.node gPool1p49_pool49_part_0348
    gPool1p49_pool49_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0381 : BasePool := (.node gPool1p49_pool49_part_0317
    gPool1p49_pool49_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0382 : BasePool := (.leaf ⟨((-3245, 3160, 1720), (1720,
    3397, -2996), (-3160, -1396,
    -3397)), 1, 6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0383 : BasePool := (.leaf ⟨((-1445, 3260, -3280), (4420,
    -37, -1984), (-1360, -3584,
    -2963)), 4, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0384 : BasePool := (.node gPool1p49_pool49_part_0382
    gPool1p49_pool49_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0385 : BasePool := (.leaf ⟨((973, 880, 4664), (-880,
    -4645,
    1060), (4664, -1060,
    -773)), 2, 2, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0386 : BasePool := (.leaf ⟨((-4195, 2284, -812), (2180,
    2845, -3260), (-1060, -3188,
    -3491)), 4, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0387 : BasePool := (.node gPool1p49_pool49_part_0385
    gPool1p49_pool49_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0388 : BasePool := (.node gPool1p49_pool49_part_0384
    gPool1p49_pool49_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0389 : BasePool := (.leaf ⟨((3013, 1684, 3400), (2516,
    2363,
    -3400),
    (-2840, 3880, 595)), 1, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0390 : BasePool := (.leaf ⟨((3461, -1852, 2840), (-2620,
    1115, 3920), (-2152,
    -4336, -205)), 1, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0391 : BasePool := (.node gPool1p49_pool49_part_0389
    gPool1p49_pool49_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0392 : BasePool := (.leaf ⟨((-1075, 2000, 4280), (4688,
    -91,
    1220), (584,
    4412, -1915)), 1, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0393 : BasePool := (.leaf ⟨((187, 4216, 2380), (-3784,
    1613,
    -2560), (-3020, -1760,
    3355)), 1, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0394 : BasePool := (.node gPool1p49_pool49_part_0392
    gPool1p49_pool49_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0395 : BasePool := (.node gPool1p49_pool49_part_0391
    gPool1p49_pool49_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0396 : BasePool := (.node gPool1p49_pool49_part_0388
    gPool1p49_pool49_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0397 : BasePool := (.leaf ⟨((-4627, -1360, 464), (880,
    -1445,
    4540), (-1136, 4420, 1627)), 1, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0398 : BasePool := (.leaf ⟨((1565, 1220, -4420), (3796,
    2275, 1972),
    (2572, -4100, -221)), 1, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0399 : BasePool := (.node gPool1p49_pool49_part_0397
    gPool1p49_pool49_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0400 : BasePool := (.leaf ⟨((805, -4220, -2240), (1660,
    -1883, 4144),
    (-4480, -1456, 1133)), 1, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0401 : BasePool := (.leaf ⟨((3475, 976, 3232), (-3280,
    2075,
    2900), (-800,
    -4268, 2149)), 1, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0402 : BasePool := (.node gPool1p49_pool49_part_0400
    gPool1p49_pool49_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0403 : BasePool := (.node gPool1p49_pool49_part_0399
    gPool1p49_pool49_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0404 : BasePool := (.leaf ⟨((-3995, -1088, -2516), (2560,
    109,
    -4112), (980, -4720, 485)), 1, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0405 : BasePool := (.leaf ⟨((2467, -340, 4156), (3740,
    -1955, -2380),
    (1844, 4420, -733)), 3, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0406 : BasePool := (.node gPool1p49_pool49_part_0404
    gPool1p49_pool49_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0407 : BasePool := (.leaf ⟨((485, 4720, 980), (-1264,
    1075,
    -4552),
    (-4652, 200, 1339)), 3, 2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0408 : BasePool := (.leaf ⟨((-2875, 1720, 3500), (3896,
    1075, 2672), (172,
    4400, -2021)), 3, 3, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0409 : BasePool := (.node gPool1p49_pool49_part_0407
    gPool1p49_pool49_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0410 : BasePool := (.node gPool1p49_pool49_part_0406
    gPool1p49_pool49_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0411 : BasePool := (.node gPool1p49_pool49_part_0403
    gPool1p49_pool49_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0412 : BasePool := (.node gPool1p49_pool49_part_0396
    gPool1p49_pool49_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0413 : BasePool := (.leaf ⟨((-3565, -80, -3280),
    (-2032, -3749, 2300), (-2576, 3068, 2725)), 3, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0414 : BasePool := (.leaf ⟨((1565, 220, -4580), (4268,
    1699, 1540), (1676, -4532, 355)), 4, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0415 : BasePool := (.node gPool1p49_pool49_part_0413
    gPool1p49_pool49_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0416 : BasePool := (.leaf ⟨((-3859, -2720, -1088),
    (-1888, 3685, -2516), (2240, -1580, -3995)), 4, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0417 : BasePool := (.leaf ⟨((1285, -1180, 4520),
    (-3484, -3365, 112), (3112, -3280, -1741)), 4, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0418 : BasePool := (.node gPool1p49_pool49_part_0416
    gPool1p49_pool49_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0419 : BasePool := (.node gPool1p49_pool49_part_0415
    gPool1p49_pool49_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0420 : BasePool := (.leaf ⟨((-3101,
    -1268, -3500), (-3620, -35, 3220), (-868, 4676, -925)), 1, 1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0421 : BasePool := (.leaf ⟨((2149, -2900,
    3232), (4268, 2075, -976), (-800, 3280, 3475)), 1, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0422 : BasePool := (.node gPool1p49_pool49_part_0420
    gPool1p49_pool49_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0423 : BasePool := (.leaf ⟨((901, -4760,
    -68), (4568, 845, 1376), (-1340, -320, 4645)), 1, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0424 : BasePool := (.leaf ⟨((-2875, -1720, 3500),
    (-3896, 1075, -2672), (172, -4400, -2021)), 1, 3, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0425 : BasePool := (.node gPool1p49_pool49_part_0423
    gPool1p49_pool49_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0426 : BasePool := (.node gPool1p49_pool49_part_0422
    gPool1p49_pool49_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0427 : BasePool := (.node gPool1p49_pool49_part_0419
    gPool1p49_pool49_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0428 : BasePool := (.leaf ⟨((-3077, -3364, -1640), (1564,
    773, -4520), (3400, -3400, 595)), 3, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0429 : BasePool := (.leaf ⟨((2669, 992, 3920), (-2720,
    -3035, 2620), (2992, -3644, -1115)), 1, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0430 : BasePool := (.node gPool1p49_pool49_part_0428
    gPool1p49_pool49_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0431 : BasePool := (.leaf ⟨((-109, 4112, -2560), (-4720,
    485, 980), (1088, 2516, 3995)), 1, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0432 : BasePool := (.leaf ⟨((-845, -320, 4760), (-4480,
    1715, -680), (-1640, -4520, -595)), 2, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0433 : BasePool := (.node gPool1p49_pool49_part_0431
    gPool1p49_pool49_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0434 : BasePool := (.node gPool1p49_pool49_part_0430
    gPool1p49_pool49_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0435 : BasePool := (.leaf ⟨((-3565, -2320, -2320), (-464,
    -3035, 3748), (-3248, 2980, 2011)), 1, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0436 : BasePool := (.leaf ⟨((485, -4720, 980), (1264,
    1075,
    4552), (-4652, -200, 1339)), 1, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0437 : BasePool := (.node gPool1p49_pool49_part_0435
    gPool1p49_pool49_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0438 : BasePool := (.leaf ⟨((2765, -880, -3880), (2896,
    3685, 1228), (2728, -3020, 2629)), 1, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0439 : BasePool := (.leaf ⟨((1309, -3740, 2788), (-212,
    2845, 3916), (-4660, -1180, 605)), 1, 3, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0440 : BasePool := (.node gPool1p49_pool49_part_0438
    gPool1p49_pool49_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0441 : BasePool := (.node gPool1p49_pool49_part_0437
    gPool1p49_pool49_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0442 : BasePool := (.node gPool1p49_pool49_part_0434
    gPool1p49_pool49_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0443 : BasePool := (.node gPool1p49_pool49_part_0427
    gPool1p49_pool49_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0444 : BasePool := (.node gPool1p49_pool49_part_0412
    gPool1p49_pool49_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0445 : BasePool := (.leaf ⟨((2395, -3920, 1540), (2576,
    2765, 3032), (-3332, -680,
    3451)), 1, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0446 : BasePool := (.leaf ⟨((-2597, 496, 4060), (1904,
    4403,
    680), (-3620, 1960, -2555)), 1,
    4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0447 : BasePool := (.node gPool1p49_pool49_part_0445
    gPool1p49_pool49_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0448 : BasePool := (.leaf ⟨((2363, 2516, -3400), (-2284,
    4037, 1400), (3560, 920, 3155)), 1, 4,
    10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0449 : BasePool := (.leaf ⟨((3397, 2104, 2740), (2504,
    -4147, 80), (2380, 1360, -3995)), 1, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0450 : BasePool := (.node gPool1p49_pool49_part_0448
    gPool1p49_pool49_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0451 : BasePool := (.node gPool1p49_pool49_part_0447
    gPool1p49_pool49_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0452 : BasePool := (.leaf ⟨((-3707, -1724, -2600),
    (-3076,
    2693, 2600), (520, 3640, -3155)), 1, 4,
    16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0453 : BasePool := (.leaf ⟨((-35, 1948, -4436), (-1580,
    4189, 1852), (4580, 1460, 605)), 1, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0454 : BasePool := (.node gPool1p49_pool49_part_0452
    gPool1p49_pool49_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0455 : BasePool := (.leaf ⟨((2597, 1904, -3620), (496,
    -4403, -1960), (-4060, 680, -2555)), 2, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0456 : BasePool := (.leaf ⟨((187, -4616, 1460), (-4216,
    563,
    2320), (-2380, -1360, -3995)), 2, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0457 : BasePool := (.node gPool1p49_pool49_part_0455
    gPool1p49_pool49_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0458 : BasePool := (.node gPool1p49_pool49_part_0454
    gPool1p49_pool49_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0459 : BasePool := (.node gPool1p49_pool49_part_0451
    gPool1p49_pool49_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0460 : BasePool := (.leaf ⟨((2597, -1904, 3620), (-496,
    -4403, -1960), (4060, 680, -2555)),
    3, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0461 : BasePool := (.leaf ⟨((2597, -3620, 1904), (4060,
    2555, -680), (-496, 1960, 4403)), 3, 3, 4,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0462 : BasePool := (.node gPool1p49_pool49_part_0460
    gPool1p49_pool49_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0463 : BasePool := (.leaf ⟨((1741, 4312, 1360), (-1880,
    -635, 4420), (4112, -2116, 1445)), 1, 4, 4,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0464 : BasePool := (.leaf ⟨((2149, 2900, 3232), (-4268,
    2075, 976), (-800, -3280, 3475)), 3, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0465 : BasePool := (.node gPool1p49_pool49_part_0463
    gPool1p49_pool49_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0466 : BasePool := (.node gPool1p49_pool49_part_0462
    gPool1p49_pool49_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0467 : BasePool := (.leaf ⟨((101, 340, 4832), (2732,
    -3995,
    224), (4000, 2720, -275)), 3, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0468 : BasePool := (.leaf ⟨((901, 4760, -68), (-4568,
    845,
    -1376), (-1340, 320, 4645)), 3, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0469 : BasePool := (.node gPool1p49_pool49_part_0467
    gPool1p49_pool49_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0470 : BasePool := (.leaf ⟨((-3077, 3364, -1640), (-1564,
    773, 4520), (3400, 3400, 595)), 1, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0471 : BasePool := (.leaf ⟨((-2669, 3808, 1360), (4000,
    2725, 220), (-592, 1244, -4645)), 1, 1, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0472 : BasePool := (.node gPool1p49_pool49_part_0470
    gPool1p49_pool49_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0473 : BasePool := (.node gPool1p49_pool49_part_0469
    gPool1p49_pool49_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0474 : BasePool := (.node gPool1p49_pool49_part_0466
    gPool1p49_pool49_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0475 : BasePool := (.node gPool1p49_pool49_part_0459
    gPool1p49_pool49_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0476 : BasePool := (.leaf ⟨((-955, -4216, -2188), (3880,
    595, -2840), (2740, -2312, 3259)),
    1, 5, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0477 : BasePool := (.leaf ⟨((-1075, -4168, -2224),
    (-3400,
    -901, 3332), (-3280, 2300, -2725)), 1,
    5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0478 : BasePool := (.node gPool1p49_pool49_part_0476
    gPool1p49_pool49_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0479 : BasePool := (.leaf ⟨((-805, -2848, 3836), (-2240,
    3661, 2248), (-4220, -1400, -1925)),
    1, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0480 : BasePool := (.leaf ⟨((3355, -3476, -368), (-3220,
    -2875, -2200), (1360, 1768, -4301)), 1, 5,
    9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0481 : BasePool := (.node gPool1p49_pool49_part_0479
    gPool1p49_pool49_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0482 : BasePool := (.node gPool1p49_pool49_part_0478
    gPool1p49_pool49_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0483 : BasePool := (.leaf ⟨((595, -4760, -680), (-4600,
    -763, 1316), (-1400, 484,
    -4613)), 1, 5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0484 : BasePool := (.leaf ⟨((-805, -4324, -2032), (4580,
    -1285, 920), (-1360, -1768,
    4301)), 1, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0485 : BasePool := (.node gPool1p49_pool49_part_0483
    gPool1p49_pool49_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0486 : BasePool := (.leaf ⟨((-851, 2840, 3832), (-4232,
    -2245, 724), (2200, -3220,
    2875)), 3, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0487 : BasePool := (.leaf ⟨((-355, 196, -4828), (-4820,
    -355, 340), (-340, 4828, 221)), 3,
    6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0488 : BasePool := (.node gPool1p49_pool49_part_0486
    gPool1p49_pool49_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0489 : BasePool := (.node gPool1p49_pool49_part_0485
    gPool1p49_pool49_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0490 : BasePool := (.node gPool1p49_pool49_part_0482
    gPool1p49_pool49_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0491 : BasePool := (.leaf ⟨((-3875, -1564, 2452), (1780,
    1955, 4060), (-2300,
    4148, -989)), 3, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0492 : BasePool := (.leaf ⟨((2333, 3244, 2740), (1244,
    2467,
    -3980), (-4060, 2620,
    355)), 4, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0493 : BasePool := (.node gPool1p49_pool49_part_0491
    gPool1p49_pool49_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0494 : BasePool := (.leaf ⟨((925, 3500, -3220), (-4732,
    349,
    -980), (-476, 3332,
    3485)), 4, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0495 : BasePool := (.leaf ⟨((581, 1192, 4660), (1720,
    -4435,
    920), (4492, 1544, -955)), 4,
    4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0496 : BasePool := (.node gPool1p49_pool49_part_0494
    gPool1p49_pool49_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0497 : BasePool := (.node gPool1p49_pool49_part_0493
    gPool1p49_pool49_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0498 : BasePool := (.leaf ⟨((2341, 1412, -4000), (-4100,
    1925, -1720), (1088, 4216,
    2125)), 4, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0499 : BasePool := (.leaf ⟨((-3043, -476, -3740), (724,
    4643, -1180), (3700, -1300,
    -2845)), 4, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0500 : BasePool := (.node gPool1p49_pool49_part_0498
    gPool1p49_pool49_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0501 : BasePool := (.leaf ⟨((-595, -56, -4808), (680,
    4795,
    -140), (4760, -692,
    -581)), 4, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0502 : BasePool := (.leaf ⟨((2765, 1624, -3632), (680,
    4165,
    2380), (3920, -1868, 2149)),
    4, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0503 : BasePool := (.node gPool1p49_pool49_part_0501
    gPool1p49_pool49_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0504 : BasePool := (.node gPool1p49_pool49_part_0500
    gPool1p49_pool49_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0505 : BasePool := (.node gPool1p49_pool49_part_0497
    gPool1p49_pool49_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0506 : BasePool := (.node gPool1p49_pool49_part_0490
    gPool1p49_pool49_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0507 : BasePool := (.node gPool1p49_pool49_part_0475
    gPool1p49_pool49_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0508 : BasePool := (.node gPool1p49_pool49_part_0444
    gPool1p49_pool49_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0509 : BasePool := (.node gPool1p49_pool49_part_0381
    gPool1p49_pool49_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p49_pool49_part_0510 : BasePool := (.node gPool1p49_pool49_part_0254
    gPool1p49_pool49_part_0509)

/-- Generated certificate root. -/
noncomputable def pool49 : BasePool := gPool1p49_pool49_part_0510

theorem pool49_ok : poolValid 17 19 dirs17 dirs19 pool49 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
