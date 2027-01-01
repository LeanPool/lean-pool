/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p53 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool53` for the quad geo pool1p53 case. -/
noncomputable abbrev gPool1p53_pool53Part0000 : BasePool := (.leaf ⟨((-3155, -1880, 3160), (3400,
    -3077, 1564), (1400, 3236, 3323)), 1, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0001 : BasePool := (.leaf ⟨((-4805, -584, -212), (-520,
    4685,
    -1120), (340, -1088, -4709)), 1, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0002 : BasePool := (.node gPool1p53_pool53Part0000
    gPool1p53_pool53Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0003 : BasePool := (.leaf ⟨((-4645, 992, 956), (640,
    4531,
    -1592), (-1220, -1400, -4475)), 1, 5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0004 : BasePool := (.leaf ⟨((2765, -1624, 3632), (-680,
    4165,
    2380), (-3920, -1868, 2149)), 1, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0005 : BasePool := (.node gPool1p53_pool53Part0003
    gPool1p53_pool53Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0006 : BasePool := (.node gPool1p53_pool53Part0002
    gPool1p53_pool53Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0007 : BasePool := (.leaf ⟨((3995, -1580, 2240),
    (-2516, -3685, 1888), (1088, -2720, -3859)), 3, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0008 : BasePool := (.leaf ⟨((-2021, -172, -4400),
    (-3500, -2875, 1720), (-2672, 3896, 1075)), 3, 4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0009 : BasePool := (.node gPool1p53_pool53Part0007
    gPool1p53_pool53Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0010 : BasePool := (.leaf ⟨((-2053, 2296,
    -3740), (3896, -947, -2720), (-2020, -4160, -1445)), 4, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0011 : BasePool := (.leaf ⟨((-2597, -496,
    -4060), (-1904, 4403, 680), (3620, 1960, -2555)), 4, 1, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0012 : BasePool := (.node gPool1p53_pool53Part0010
    gPool1p53_pool53Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0013 : BasePool := (.node gPool1p53_pool53Part0009
    gPool1p53_pool53Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0014 : BasePool := (.node gPool1p53_pool53Part0006
    gPool1p53_pool53Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0015 : BasePool := (.leaf ⟨((581, 4808, 140), (-4760,
    595,
    -680), (-692, -56, 4795)), 1, 1, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0016 : BasePool := (.leaf ⟨((1885,
    772, -4396), (620, -4771, -572), (-4420, -340, -1955)), 2, 6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0017 : BasePool := (.node gPool1p53_pool53Part0015
    gPool1p53_pool53Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0018 : BasePool := (.leaf ⟨((2245,
    -1960, 3820), (4280, 1363, -1816), (-340, 4216, 2363)), 3, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0019 : BasePool := (.leaf ⟨((3995, 1360,
    2380), (-752, 4589, -1360), (-2636, 752, 3995)), 4, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0020 : BasePool := (.node gPool1p53_pool53Part0018
    gPool1p53_pool53Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0021 : BasePool := (.node gPool1p53_pool53Part0017
    gPool1p53_pool53Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0022 : BasePool := (.leaf ⟨((-3973,
    -964, 2600), (2236, 1573, 4000), (-1640, 4480, -845)), 1, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0023 : BasePool := (.leaf ⟨((-2555, -3620,
    1960), (-4060, 2597, -496), (-680, -1904, -4403)), 1, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0024 : BasePool := (.node gPool1p53_pool53Part0022
    gPool1p53_pool53Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0025 : BasePool := (.leaf ⟨((205, 4816,
    488), (-80, -485, 4820), (4840, -212, 59)), 2, 5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0026 : BasePool := (.leaf ⟨((4781, -392, 680), (-680,
    -4165, 2380), (392, -2444, -4165)), 3, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0027 : BasePool := (.node gPool1p53_pool53Part0025
    gPool1p53_pool53Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0028 : BasePool := (.node gPool1p53_pool53Part0024
    gPool1p53_pool53Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0029 : BasePool := (.node gPool1p53_pool53Part0021
    gPool1p53_pool53Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0030 : BasePool := (.node gPool1p53_pool53Part0014
    gPool1p53_pool53Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0031 : BasePool := (.leaf ⟨((3245, 3272, 1496), (-3560,
    2629, 1972), (520, -2420, 4165)), 1, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0032 : BasePool := (.leaf ⟨((-4795,
    680, 140), (680, 4403, 1904), (140, 1904, -4453)), 1, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0033 : BasePool := (.node gPool1p53_pool53Part0031
    gPool1p53_pool53Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0034 : BasePool := (.leaf ⟨((-955, 4748,
    -136), (-2060, -539, -4352), (-4280, -800, 2125)), 1, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0035 : BasePool := (.leaf ⟨((485, -3980, 2720),
    (-2956, -2405, -2992), (3808, -1360, -2669)), 3, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0036 : BasePool := (.node gPool1p53_pool53Part0034
    gPool1p53_pool53Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0037 : BasePool := (.node gPool1p53_pool53Part0033
    gPool1p53_pool53Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0038 : BasePool := (.leaf ⟨((-2747,
    3980, 296), (3700, 2405, 2000), (1496, 1360, -4403)), 4, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0039 : BasePool := (.leaf ⟨((-3875, -1564,
    -2452), (1780, 1955, -4060), (2300, -4148, -989)), 4, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0040 : BasePool := (.node gPool1p53_pool53Part0038
    gPool1p53_pool53Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0041 : BasePool := (.leaf ⟨((2995, -1288,
    3584), (3640, 2309, -2212), (-1120, 4060, 2395)), 4, 6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0042 : BasePool := (.leaf ⟨((3643, 340, -3176),
    (1580, 3995, 2240), (2776, -2720, 2893)), 1, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0043 : BasePool := (.node gPool1p53_pool53Part0041
    gPool1p53_pool53Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0044 : BasePool := (.node gPool1p53_pool53Part0040
    gPool1p53_pool53Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0045 : BasePool := (.node gPool1p53_pool53Part0037
    gPool1p53_pool53Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0046 : BasePool := (.leaf ⟨((2461, 2740, 3148), (-3652,
    -355, 3164), (2020, -3980, 1885)), 1, 2, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0047 : BasePool := (.leaf ⟨((-4699, -1180, 32), (-868,
    3365,
    -3376), (800, -3280, -3475)), 1, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0048 : BasePool := (.node gPool1p53_pool53Part0046
    gPool1p53_pool53Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0049 : BasePool := (.leaf ⟨((-187, 884, -4760), (116,
    4763,
    880), (4840, -80, -205)), 2, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0050 : BasePool := (.leaf ⟨((1445,
    2720, -3740), (-3104, 3475, 1328), (3428, 2000, 2779)), 2, 2, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0051 : BasePool := (.node gPool1p53_pool53Part0049
    gPool1p53_pool53Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0052 : BasePool := (.node gPool1p53_pool53Part0048
    gPool1p53_pool53Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0053 : BasePool := (.leaf ⟨((3805, 2620, 1460), (1516,
    355,
    -4588), (-2588, 4060, -541)), 2, 3, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0054 : BasePool := (.leaf ⟨((-2387,
    -4216, 40), (-4184, 2363, -620), (520, -340, -4805)), 3, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0055 : BasePool := (.node gPool1p53_pool53Part0053
    gPool1p53_pool53Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0056 : BasePool := (.leaf ⟨((-2149,
    -3920, 1868), (3632, -2765, -1624), (2380, 680, 4165)), 3, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0057 : BasePool := (.leaf ⟨((-595, -1640,
    4520), (-3400, -3077, -1564), (3400, -3364, -773)), 3, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0058 : BasePool := (.node gPool1p53_pool53Part0056
    gPool1p53_pool53Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0059 : BasePool := (.node gPool1p53_pool53Part0055
    gPool1p53_pool53Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0060 : BasePool := (.node gPool1p53_pool53Part0052
    gPool1p53_pool53Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0061 : BasePool := (.node gPool1p53_pool53Part0045
    gPool1p53_pool53Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0062 : BasePool := (.node gPool1p53_pool53Part0030
    gPool1p53_pool53Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0063 : BasePool := (.leaf ⟨((-1883, -4060, 1856), (-4060,
    2395, 1120), (-1856, -1120, -4333)), 4,
    2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0064 : BasePool := (.leaf ⟨((-851, -2200, 4232), (-3832,
    2875, 724), (-2840, -3220, -2245)), 4, 2, 15,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0065 : BasePool := (.node gPool1p53_pool53Part0063
    gPool1p53_pool53Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0066 : BasePool := (.leaf ⟨((3155, 920, -3560), (-3656,
    1285, -2908), (392, 4580, 1531)), 2, 2, 15,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0067 : BasePool := (.leaf ⟨((-4165, -1720, 1780), (1496,
    -4525, -872), (1972, -200, 4421)), 2, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0068 : BasePool := (.node gPool1p53_pool53Part0066
    gPool1p53_pool53Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0069 : BasePool := (.node gPool1p53_pool53Part0065
    gPool1p53_pool53Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0070 : BasePool := (.leaf ⟨((2125, -3400, 2720), (-4232,
    -901, 2180), (-1024, -3332, -3365)), 4, 1,
    3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0071 : BasePool := (.leaf ⟨((-1363, 1960, 4216), (-4280,
    -2245, -340), (1816, -3820, 2363)), 4, 2, 4,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0072 : BasePool := (.node gPool1p53_pool53Part0070
    gPool1p53_pool53Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0073 : BasePool := (.leaf ⟨((-2851, -3868, 620), (3820,
    -2915, -620), (868, 124, 4765)), 1, 1, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0074 : BasePool := (.leaf ⟨((205, 4624, 1432), (-880,
    1445,
    -4540), (-4760, -68, 901)), 1, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0075 : BasePool := (.node gPool1p53_pool53Part0073
    gPool1p53_pool53Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0076 : BasePool := (.node gPool1p53_pool53Part0072
    gPool1p53_pool53Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0077 : BasePool := (.node gPool1p53_pool53Part0069
    gPool1p53_pool53Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0078 : BasePool := (.leaf ⟨((-973, 4664, 880), (-4664,
    -773,
    -1060), (-880, -1060, 4645)),
    2, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0079 : BasePool := (.leaf ⟨((3859, -2240, 1888), (-1088,
    -3995, -2516), (2720, 1580, -3685)), 1,
    3, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0080 : BasePool := (.node gPool1p53_pool53Part0078
    gPool1p53_pool53Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0081 : BasePool := (.leaf ⟨((3227, -1120, 3436), (-2240,
    2995, 3080), (-2836, -3640, 1477)),
    2, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0082 : BasePool := (.leaf ⟨((-3397, -1396, -3160),
    (-2996,
    3397, 1720), (1720, 3160, -3245)), 1, 1,
    7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0083 : BasePool := (.node gPool1p53_pool53Part0081
    gPool1p53_pool53Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0084 : BasePool := (.node gPool1p53_pool53Part0080
    gPool1p53_pool53Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0085 : BasePool := (.leaf ⟨((1285, -4580, -920), (-2908,
    -1531, 3560), (-3656, -392,
    -3155)), 1, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0086 : BasePool := (.leaf ⟨((4205, 1904, 1472), (-2320,
    3995, 1460), (-640, -1972,
    4379)), 1, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0087 : BasePool := (.node gPool1p53_pool53Part0085
    gPool1p53_pool53Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0088 : BasePool := (.leaf ⟨((-4315, -1936, 1052), (880,
    -3635, -3080), (2020,
    -2552, 3589)), 1, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0089 : BasePool := (.leaf ⟨((485, 4652, -1264), (980,
    -1339,
    -4552), (-4720, 200,
    -1075)), 1, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0090 : BasePool := (.node gPool1p53_pool53Part0088
    gPool1p53_pool53Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0091 : BasePool := (.node gPool1p53_pool53Part0087
    gPool1p53_pool53Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0092 : BasePool := (.node gPool1p53_pool53Part0084
    gPool1p53_pool53Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0093 : BasePool := (.node gPool1p53_pool53Part0077
    gPool1p53_pool53Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0094 : BasePool := (.leaf ⟨((3995, 2240, -1580), (1088,
    -3859, -2720), (-2516, 1888, -3685)), 2, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0095 : BasePool := (.leaf ⟨((-3995, -2720, -340), (2240,
    -2893, -3176), (1580, -2776, 3643)), 2, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0096 : BasePool := (.node gPool1p53_pool53Part0094
    gPool1p53_pool53Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0097 : BasePool := (.leaf ⟨((-2461, -3740, -1852),
    (4148, -1955, -1564), (460, -2380, 4195)), 3, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0098 : BasePool := (.leaf ⟨((3805, 2924, -668), (-2180,
    1955, -3860), (-2060, 3332, 2851)), 3, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0099 : BasePool := (.node gPool1p53_pool53Part0097
    gPool1p53_pool53Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0100 : BasePool := (.node gPool1p53_pool53Part0096
    gPool1p53_pool53Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0101 : BasePool := (.leaf ⟨((-595, 4216, 2312),
    (-3880, 955, -2740), (-2840, -2188, 3259)), 3, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0102 : BasePool := (.leaf ⟨((-2011, 2320, 3748), (-3248,
    -3565, 464), (2980, -2320, 3035)), 4, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0103 : BasePool := (.node gPool1p53_pool53Part0101
    gPool1p53_pool53Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0104 : BasePool := (.leaf ⟨((-3077, -1564, -3400),
    (3364, 773, -3400), (1640, -4520, 595)), 4, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0105 : BasePool := (.leaf ⟨((-605, -3988, 2684), (-3740,
    -1309, -2788), (3020, -2420, -2915)), 4, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0106 : BasePool := (.node gPool1p53_pool53Part0104
    gPool1p53_pool53Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0107 : BasePool := (.node gPool1p53_pool53Part0103
    gPool1p53_pool53Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0108 : BasePool := (.node gPool1p53_pool53Part0100
    gPool1p53_pool53Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0109 : BasePool := (.leaf ⟨((-1285,
    920, 4580), (-3656, -3155, -392), (2908, -3560, 1531)), 1, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0110 : BasePool := (.leaf ⟨((2669, 592,
    4000), (1360, -4645, -220), (3808, 1244, -2725)), 4, 1, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0111 : BasePool := (.node gPool1p53_pool53Part0109
    gPool1p53_pool53Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0112 : BasePool := (.leaf ⟨((-2203,
    -3920, 1804), (-3280, 205, -3560), (2804, -2840, -2747)), 4, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0113 : BasePool := (.leaf ⟨((-2011,
    -2980, 3248), (-3748, 3035, 464), (-2320, -2320, -3565)), 1, 3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0114 : BasePool := (.node gPool1p53_pool53Part0112
    gPool1p53_pool53Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0115 : BasePool := (.node gPool1p53_pool53Part0111
    gPool1p53_pool53Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0116 : BasePool := (.leaf ⟨((1309, 2420, 3988), (-2788,
    -2915, 2684), (3740, -3020, 605)), 3, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0117 : BasePool := (.leaf ⟨((-595,
    3400, -3400), (4520, -773, -1564), (-1640, -3364, -3077)), 3, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0118 : BasePool := (.node gPool1p53_pool53Part0116
    gPool1p53_pool53Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0119 : BasePool := (.leaf ⟨((3995, -1360, 2380), (80,
    -4147,
    -2504), (2740, 2104, -3397)), 2, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0120 : BasePool := (.leaf ⟨((-2915,
    124, 3868), (-620, 4765, -620), (-3820, -868, -2851)), 1, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0121 : BasePool := (.node gPool1p53_pool53Part0119
    gPool1p53_pool53Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0122 : BasePool := (.node gPool1p53_pool53Part0118
    gPool1p53_pool53Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0123 : BasePool := (.node gPool1p53_pool53Part0115
    gPool1p53_pool53Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0124 : BasePool := (.node gPool1p53_pool53Part0108
    gPool1p53_pool53Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0125 : BasePool := (.node gPool1p53_pool53Part0093
    gPool1p53_pool53Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0126 : BasePool := (.node gPool1p53_pool53Part0062
    gPool1p53_pool53Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0127 : BasePool := (.leaf ⟨((1955, -340, -4420), (572,
    -4771, 620), (-4396, -772, -1885)),
    1, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0128 : BasePool := (.leaf ⟨((731, 4400, 1892), (2992,
    1075,
    -3656), (-3740, 1720, -2555)), 1, 3,
    18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0129 : BasePool := (.node gPool1p53_pool53Part0127
    gPool1p53_pool53Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0130 : BasePool := (.leaf ⟨((3355, -368, -3476), (1360,
    -4301, 1768), (-3220, -2200, -2875)), 1,
    6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0131 : BasePool := (.leaf ⟨((3995, 1904, 1972), (80,
    -3565,
    3280), (2740, -2672, -2971)), 2, 5, 14,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0132 : BasePool := (.node gPool1p53_pool53Part0130
    gPool1p53_pool53Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0133 : BasePool := (.node gPool1p53_pool53Part0129
    gPool1p53_pool53Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0134 : BasePool := (.leaf ⟨((-955, 4660, 920), (-2740,
    -1307, 3776), (3880, 224, 2893)), 3,
    6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0135 : BasePool := (.leaf ⟨((-4195, -2180, 1060), (140,
    -2333, -4244), (2420, -3644, 2083)), 4, 5, 13,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0136 : BasePool := (.node gPool1p53_pool53Part0134
    gPool1p53_pool53Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0137 : BasePool := (.leaf ⟨((3365, 1180, 3280), (-3484,
    1285, 3112), (-112, -4520, 1741)), 4, 3, 9,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0138 : BasePool := (.leaf ⟨((-3379, 40, 3472), (472,
    4805,
    404), (-3440, 620, -3355)), 4, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0139 : BasePool := (.node gPool1p53_pool53Part0137
    gPool1p53_pool53Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0140 : BasePool := (.node gPool1p53_pool53Part0136
    gPool1p53_pool53Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0141 : BasePool := (.node gPool1p53_pool53Part0133
    gPool1p53_pool53Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0142 : BasePool := (.leaf ⟨((-1741, -1880, -4112), (4312,
    635, -2116), (1360, -4420, 1445)),
    4, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0143 : BasePool := (.leaf ⟨((-1253, -2704, -3820), (4496,
    403, -1760), (1300, -4000, 2405)), 4, 1,
    9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0144 : BasePool := (.node gPool1p53_pool53Part0142
    gPool1p53_pool53Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0145 : BasePool := (.leaf ⟨((-3485, 3220, -980), (3332,
    3101, -1660), (-476, -1868, -4445)), 1, 1,
    17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0146 : BasePool := (.leaf ⟨((-4709, -212, 1120), (340,
    -4805, 520), (1088, 584, 4685)), 1, 1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0147 : BasePool := (.node gPool1p53_pool53Part0145
    gPool1p53_pool53Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0148 : BasePool := (.node gPool1p53_pool53Part0144
    gPool1p53_pool53Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0149 : BasePool := (.leaf ⟨((2629, -3560, 1972), (3272,
    3245, 1496), (-2420, 520, 4165)), 1, 2, 4,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0150 : BasePool := (.leaf ⟨((-955, -2060, -4280), (1460,
    4027, -2264), (4520, -1736, -173)), 4, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0151 : BasePool := (.node gPool1p53_pool53Part0149
    gPool1p53_pool53Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0152 : BasePool := (.leaf ⟨((3155, 520, 3640), (-2600,
    3707,
    1724), (-2600, -3076, 2693)), 4, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0153 : BasePool := (.leaf ⟨((-4475, -700, 1720), (-388,
    4741, 920), (-1816, 712, -4435)), 3, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0154 : BasePool := (.node gPool1p53_pool53Part0152
    gPool1p53_pool53Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0155 : BasePool := (.node gPool1p53_pool53Part0151
    gPool1p53_pool53Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0156 : BasePool := (.node gPool1p53_pool53Part0148
    gPool1p53_pool53Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0157 : BasePool := (.node gPool1p53_pool53Part0141
    gPool1p53_pool53Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0158 : BasePool := (.leaf ⟨((4253, -2180, 796), (1460,
    3805,
    2620), (-1804, -2060, 3997)),
    4, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0159 : BasePool := (.leaf ⟨((-2851, -3860, 668), (3332,
    -1955, 2924), (-2060, 2180, 3805)), 3, 3,
    9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0160 : BasePool := (.node gPool1p53_pool53Part0158
    gPool1p53_pool53Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0161 : BasePool := (.leaf ⟨((-1309, 1988, -4220), (2380,
    -3485, -2380), (-4012, -2716, -35)), 2,
    1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0162 : BasePool := (.leaf ⟨((2765, -3544, -1808), (3880,
    1915, 2180), (-880, -2692, 3931)), 2, 6, 15,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0163 : BasePool := (.node gPool1p53_pool53Part0161
    gPool1p53_pool53Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0164 : BasePool := (.node gPool1p53_pool53Part0160
    gPool1p53_pool53Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0165 : BasePool := (.leaf ⟨((-595, 2840, 3880), (3400,
    3013,
    -1684), (-3400, 2516, -2363)),
    2, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0166 : BasePool := (.leaf ⟨((2509, 2312, -3440), (520,
    -4165, -2420), (-4112, 884, -2405)), 3, 1,
    2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0167 : BasePool := (.node gPool1p53_pool53Part0165
    gPool1p53_pool53Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0168 : BasePool := (.leaf ⟨((-3475, -1328, 3104), (2000,
    2779, 3428), (-2720, 3740, -1445)), 3, 6,
    9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0169 : BasePool := (.leaf ⟨((605, 1180, 4660), (-3916,
    2845,
    -212), (-2788, -3740, 1309)), 4, 3, 14,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0170 : BasePool := (.node gPool1p53_pool53Part0168
    gPool1p53_pool53Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0171 : BasePool := (.node gPool1p53_pool53Part0167
    gPool1p53_pool53Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0172 : BasePool := (.node gPool1p53_pool53Part0164
    gPool1p53_pool53Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0173 : BasePool := (.leaf ⟨((-4027, 1736, 2060), (-2264,
    -173, -4280), (-1460,
    -4520, 955)), 1, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0174 : BasePool := (.leaf ⟨((3995, -2560, 980), (-2720,
    -3917, 856), (340, -1256,
    -4667)), 1, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0175 : BasePool := (.node gPool1p53_pool53Part0173
    gPool1p53_pool53Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0176 : BasePool := (.leaf ⟨((-2989, 3752, -680), (3080,
    2885, 2380), (2248, 1036,
    -4165)), 2, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0177 : BasePool := (.leaf ⟨((-3475, 800, 3280), (3232,
    2149,
    2900), (-976, 4268, -2075)),
    2, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0178 : BasePool := (.node gPool1p53_pool53Part0176
    gPool1p53_pool53Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0179 : BasePool := (.node gPool1p53_pool53Part0175
    gPool1p53_pool53Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0180 : BasePool := (.leaf ⟨((3859, -2912, 320), (-2720,
    -3365, 2180), (-1088, -1916,
    -4315)), 2, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0181 : BasePool := (.leaf ⟨((-1243, 976, 4580), (4624,
    -493,
    1360), (740, 4720, -805)),
    3, 1, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0182 : BasePool := (.node gPool1p53_pool53Part0180
    gPool1p53_pool53Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0183 : BasePool := (.leaf ⟨((2725, -4000, 220), (-3808,
    -2669, -1360), (1244, 592, -4645)),
    3, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0184 : BasePool := (.leaf ⟨((349, -4732, 980), (3500,
    925,
    3220), (-3332, 476, 3485)), 4, 4, 8,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0185 : BasePool := (.node gPool1p53_pool53Part0183
    gPool1p53_pool53Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0186 : BasePool := (.node gPool1p53_pool53Part0182
    gPool1p53_pool53Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0187 : BasePool := (.node gPool1p53_pool53Part0179
    gPool1p53_pool53Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0188 : BasePool := (.node gPool1p53_pool53Part0172
    gPool1p53_pool53Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0189 : BasePool := (.node gPool1p53_pool53Part0157
    gPool1p53_pool53Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0190 : BasePool := (.leaf ⟨((-3155, 2600, 2600), (-3640,
    -2693,
    -1724), (520, -3076, 3707)), 4, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0191 : BasePool := (.leaf ⟨((-283, -880, -4756), (2320,
    -4205, 640),
    (-4244, -2240, 667)), 1, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0192 : BasePool := (.node gPool1p53_pool53Part0190
    gPool1p53_pool53Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0193 : BasePool := (.leaf ⟨((-1955, 4060, 1780), (340,
    2077,
    -4364),
    (-4420, -1636, -1123)), 1, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0194 : BasePool := (.leaf ⟨((-4445, 1660, 980), (-980,
    -4067, 2444),
    (1660, 2044, 4067)), 2, 5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0195 : BasePool := (.node gPool1p53_pool53Part0193
    gPool1p53_pool53Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0196 : BasePool := (.node gPool1p53_pool53Part0192
    gPool1p53_pool53Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0197 : BasePool := (.leaf ⟨((-2765, 3920, -680), (3632,
    2149,
    -2380), (-1624, -1868, -4165)), 3, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0198 : BasePool := (.leaf ⟨((2125, -800, 4280), (-1088,
    -4709,
    -340), (4216, -812, -2245)), 2, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0199 : BasePool := (.node gPool1p53_pool53Part0197
    gPool1p53_pool53Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0200 : BasePool := (.leaf ⟨((-2747, -3980, 296), (-3700,
    2405, -2000), (1496, -1360, -4403)), 2, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0201 : BasePool := (.leaf ⟨((595, -4760, 680), (4808,
    581,
    -140), (56, 692, 4795)), 2, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0202 : BasePool := (.node gPool1p53_pool53Part0200
    gPool1p53_pool53Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0203 : BasePool := (.node gPool1p53_pool53Part0199
    gPool1p53_pool53Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0204 : BasePool := (.node gPool1p53_pool53Part0196
    gPool1p53_pool53Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0205 : BasePool := (.leaf ⟨((3451, -3400, -68),
    (-2168, -2125, -3776), (2620, 2720, -3035)), 3, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0206 : BasePool := (.leaf ⟨((-1445, -880, 4540),
    (-1360, 4627, 464), (-4420, -1136, -1627)), 3, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0207 : BasePool := (.node gPool1p53_pool53Part0205
    gPool1p53_pool53Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0208 : BasePool := (.leaf ⟨((-3181, -3392,
    1360), (2560, -3355, -2380), (2608, -844, 3995)), 4, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0209 : BasePool := (.leaf ⟨((-3875, -220, -2900),
    (44, -4835, 308), (-2908, 220, 3869)), 3, 3, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0210 : BasePool := (.node gPool1p53_pool53Part0208
    gPool1p53_pool53Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0211 : BasePool := (.node gPool1p53_pool53Part0207
    gPool1p53_pool53Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0212 : BasePool := (.leaf ⟨((2309, -4060,
    -1288), (-2212, -2395, 3584), (-3640, -1120, -2995)), 1, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0213 : BasePool := (.leaf ⟨((-2989, 3080,
    -2248), (3752, 2885, -1036), (680, -2380, -4165)), 1, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0214 : BasePool := (.node gPool1p53_pool53Part0212
    gPool1p53_pool53Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0215 : BasePool := (.leaf ⟨((2467,
    -4156, 340), (1844, 733, -4420), (3740, 2380, 1955)), 3, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0216 : BasePool := (.leaf ⟨((-2845, -3740,
    -1180), (212, 1309, -4660), (3916, -2788, -605)), 3, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0217 : BasePool := (.node gPool1p53_pool53Part0215
    gPool1p53_pool53Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0218 : BasePool := (.node gPool1p53_pool53Part0214
    gPool1p53_pool53Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0219 : BasePool := (.node gPool1p53_pool53Part0211
    gPool1p53_pool53Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0220 : BasePool := (.node gPool1p53_pool53Part0204
    gPool1p53_pool53Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0221 : BasePool := (.leaf ⟨((-3035, -2620, -2720), (68,
    3451, -3400), (3776, -2168, -2125)), 3, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0222 : BasePool := (.leaf ⟨((3995, 1360, -2380), (-80,
    -4147, -2504), (-2740, 2104, -3397)), 3, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0223 : BasePool := (.node gPool1p53_pool53Part0221
    gPool1p53_pool53Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0224 : BasePool := (.leaf ⟨((595, -4808, -56), (4760,
    581,
    692), (-680, -140, 4795)), 1, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0225 : BasePool := (.leaf ⟨((-3875, -2452, 1564), (2300,
    -989, 4148), (-1780, 4060, 1955)), 3, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0226 : BasePool := (.node gPool1p53_pool53Part0224
    gPool1p53_pool53Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0227 : BasePool := (.node gPool1p53_pool53Part0223
    gPool1p53_pool53Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0228 : BasePool := (.leaf ⟨((-2989, -3080, 2248), (-3752,
    2885, -1036), (-680, -2380, -4165)), 4, 2, 14,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0229 : BasePool := (.leaf ⟨((109, -4720, 1088), (-4112,
    485,
    2516), (-2560, -980, -3995)), 4, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0230 : BasePool := (.node gPool1p53_pool53Part0228
    gPool1p53_pool53Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0231 : BasePool := (.leaf ⟨((3805, 2180, -2060), (-2924,
    1955, -3332), (-668, 3860, 2851)), 3, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0232 : BasePool := (.leaf ⟨((-4627, -880, 1136), (1360,
    -1445, 4420), (-464, 4540, 1627)), 1, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0233 : BasePool := (.node gPool1p53_pool53Part0231
    gPool1p53_pool53Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0234 : BasePool := (.node gPool1p53_pool53Part0230
    gPool1p53_pool53Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0235 : BasePool := (.node gPool1p53_pool53Part0227
    gPool1p53_pool53Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0236 : BasePool := (.leaf ⟨((-35, -3620, 3220), (1268,
    3101,
    3500), (-4676, 868, 925)), 1,
    4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0237 : BasePool := (.leaf ⟨((1955, -1564, 4148), (1780,
    -3875, -2300), (4060, 2452, -989)), 1, 5, 9,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0238 : BasePool := (.node gPool1p53_pool53Part0236
    gPool1p53_pool53Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0239 : BasePool := (.leaf ⟨((-2461, 3740, 1852), (-4148,
    -1955, -1564), (-460, -2380, 4195)), 2, 2,
    3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0240 : BasePool := (.leaf ⟨((2765, 2576, -3032), (-3920,
    2395, -1540), (680, 3332, 3451)), 2, 5, 15,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0241 : BasePool := (.node gPool1p53_pool53Part0239
    gPool1p53_pool53Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0242 : BasePool := (.node gPool1p53_pool53Part0238
    gPool1p53_pool53Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0243 : BasePool := (.leaf ⟨((2333, 4060, 1244), (-2740,
    355,
    3980), (3244, -2620, 2467)), 3,
    2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0244 : BasePool := (.leaf ⟨((2341, -1412, 4000), (4100,
    1925, -1720), (-1088, 4216, 2125)), 1, 1, 16,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0245 : BasePool := (.node gPool1p53_pool53Part0243
    gPool1p53_pool53Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0246 : BasePool := (.leaf ⟨((1019, 4580, 1208), (-4708,
    1115, -256), (-520, -1120, 4685)), 1, 3, 10,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0247 : BasePool := (.leaf ⟨((-605, 3988, 2684), (3740,
    -1309, 2788), (3020, 2420, -2915)), 2, 5, 14,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0248 : BasePool := (.node gPool1p53_pool53Part0246
    gPool1p53_pool53Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0249 : BasePool := (.node gPool1p53_pool53Part0245
    gPool1p53_pool53Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0250 : BasePool := (.node gPool1p53_pool53Part0242
    gPool1p53_pool53Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0251 : BasePool := (.node gPool1p53_pool53Part0235
    gPool1p53_pool53Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0252 : BasePool := (.node gPool1p53_pool53Part0220
    gPool1p53_pool53Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0253 : BasePool := (.node gPool1p53_pool53Part0189
    gPool1p53_pool53Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0254 : BasePool := (.node gPool1p53_pool53Part0126
    gPool1p53_pool53Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0255 : BasePool := (.leaf ⟨((-3875, 1564, -2452),
    (-1780, 1955, 4060), (2300, 4148, -989)), 2, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0256 : BasePool := (.leaf ⟨((-563, -1360, 4616), (2320,
    3995, 1460), (-4216, 2380, 187)), 4, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0257 : BasePool := (.node gPool1p53_pool53Part0255
    gPool1p53_pool53Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0258 : BasePool := (.leaf ⟨((1445, -3280, 3260), (-1360,
    2963, 3584), (-4420, -1984, -37)), 1, 5, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0259 : BasePool := (.leaf ⟨((-3259, -2188, -2840),
    (-2740,
    -955, 3880), (-2312, 4216, -595)), 2, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0260 : BasePool := (.node gPool1p53_pool53Part0258
    gPool1p53_pool53Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0261 : BasePool := (.node gPool1p53_pool53Part0257
    gPool1p53_pool53Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0262 : BasePool := (.leaf ⟨((2509, 520, -4112),
    (-2312, 4165, -884), (3440, 2420, 2405)), 1, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0263 : BasePool := (.leaf ⟨((3805, -2180, 2060), (2924,
    1955, -3332), (668, 3860, 2851)), 2, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0264 : BasePool := (.node gPool1p53_pool53Part0262
    gPool1p53_pool53Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0265 : BasePool := (.leaf ⟨((-4795, 56, -692), (680,
    -595, -4760), (-140, -4808, 581)), 2, 5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0266 : BasePool := (.leaf ⟨((1477, -364, 4600), (-4564,
    -827,
    1400), (680, -4760, -595)), 3, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0267 : BasePool := (.node gPool1p53_pool53Part0265
    gPool1p53_pool53Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0268 : BasePool := (.node gPool1p53_pool53Part0264
    gPool1p53_pool53Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0269 : BasePool := (.node gPool1p53_pool53Part0261
    gPool1p53_pool53Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0270 : BasePool := (.leaf ⟨((-2765, -1624,
    -3632), (-680, -4165, 2380), (-3920, 1868, 2149)), 3, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0271 : BasePool := (.leaf ⟨((-2555, -4072,
    -604), (2840, -1229, -3728), (2980, -2320, 3035)), 4, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0272 : BasePool := (.node gPool1p53_pool53Part0270
    gPool1p53_pool53Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0273 : BasePool := (.leaf ⟨((-3995,
    -2608, -844), (1360, -3181, 3392), (-2380, 2560, 3355)), 4, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0274 : BasePool := (.leaf ⟨((-2875, -1720,
    -3500), (-3896, 1075, 2672), (-172, 4400, -2021)), 2, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0275 : BasePool := (.node gPool1p53_pool53Part0273
    gPool1p53_pool53Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0276 : BasePool := (.node gPool1p53_pool53Part0272
    gPool1p53_pool53Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0277 : BasePool := (.leaf ⟨((1285, -4520, -1180), (-4216,
    -595, -2312), (2012, 1640, -4091)), 2, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0278 : BasePool := (.leaf ⟨((-4627, 1360, -464), (-880,
    -1445, 4540), (1136, 4420, 1627)), 4, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0279 : BasePool := (.node gPool1p53_pool53Part0277
    gPool1p53_pool53Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0280 : BasePool := (.leaf ⟨((3013, -1684, -3400), (-2516,
    2363, -3400), (2840, 3880, 595)), 4, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0281 : BasePool := (.leaf ⟨((-1955, -2180, -3860), (2924,
    -3805, 668), (-3332, -2060, 2851)), 1, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0282 : BasePool := (.node gPool1p53_pool53Part0280
    gPool1p53_pool53Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0283 : BasePool := (.node gPool1p53_pool53Part0279
    gPool1p53_pool53Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0284 : BasePool := (.node gPool1p53_pool53Part0276
    gPool1p53_pool53Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0285 : BasePool := (.node gPool1p53_pool53Part0269
    gPool1p53_pool53Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0286 : BasePool := (.leaf ⟨((773, 3364, 3400), (-1564,
    -3077, 3400), (4520, -1640, 595)), 4,
    1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0287 : BasePool := (.leaf ⟨((-3973, 2236, -1640), (-964,
    1573, 4480), (2600, 4000, -845)), 4, 1, 5,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0288 : BasePool := (.node gPool1p53_pool53Part0286
    gPool1p53_pool53Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0289 : BasePool := (.leaf ⟨((2405, 3980, -1360), (-2956,
    485, -3808), (-2992, 2720, 2669)), 1, 2, 1,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0290 : BasePool := (.leaf ⟨((901, -1340, -4568), (68,
    -4645,
    1376), (-4760, -320, -845)), 1, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0291 : BasePool := (.node gPool1p53_pool53Part0289
    gPool1p53_pool53Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0292 : BasePool := (.node gPool1p53_pool53Part0288
    gPool1p53_pool53Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0293 : BasePool := (.leaf ⟨((925, -3500, 3220), (4732,
    349,
    -980), (476, 3332, 3485)), 1, 4, 9,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0294 : BasePool := (.leaf ⟨((2597, 3620, -1904), (-4060,
    2555, -680), (496, 1960, 4403)), 2, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0295 : BasePool := (.node gPool1p53_pool53Part0293
    gPool1p53_pool53Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0296 : BasePool := (.leaf ⟨((1613, -3784, 2560), (4216,
    187,
    -2380), (1760, 3020, 3355)), 2, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0297 : BasePool := (.leaf ⟨((4037, -1400, -2284), (920,
    -3155, 3560), (-2516, -3400, -2363)), 3, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0298 : BasePool := (.node gPool1p53_pool53Part0296
    gPool1p53_pool53Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0299 : BasePool := (.node gPool1p53_pool53Part0295
    gPool1p53_pool53Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0300 : BasePool := (.node gPool1p53_pool53Part0292
    gPool1p53_pool53Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0301 : BasePool := (.leaf ⟨((1477, -2836, 3640), (3436,
    3227, 1120), (-3080, 2240, 2995)),
    3, 4, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0302 : BasePool := (.leaf ⟨((485, 4720, -980), (-1264,
    1075,
    4552), (4652, -200, 1339)), 4, 3, 7,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0303 : BasePool := (.node gPool1p53_pool53Part0301
    gPool1p53_pool53Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0304 : BasePool := (.leaf ⟨((613, 4784, -460), (4784,
    -563,
    520), (460, -520, -4795)), 4, 1, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0305 : BasePool := (.leaf ⟨((-4765, -620, -620), (-124,
    -2915, 3868), (-868, 3820, 2851)), 4, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0306 : BasePool := (.node gPool1p53_pool53Part0304
    gPool1p53_pool53Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0307 : BasePool := (.node gPool1p53_pool53Part0303
    gPool1p53_pool53Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0308 : BasePool := (.leaf ⟨((-3923, -2840, 136), (1720,
    -2555, -3740), (2264, -2980, 3077)), 1, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0309 : BasePool := (.leaf ⟨((-1445, -3740, 2720), (-668,
    -2651, -4000), (4576, -1568, 275)), 2, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0310 : BasePool := (.node gPool1p53_pool53Part0308
    gPool1p53_pool53Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0311 : BasePool := (.leaf ⟨((3995, -1972, -1904), (-2740,
    -2971, -2672), (-80, 3280, -3565)), 2, 6, 9,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0312 : BasePool := (.leaf ⟨((-3973, -2600, 964), (-1640,
    845, -4480), (2236, -4000, -1573)), 4, 3, 16,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0313 : BasePool := (.node gPool1p53_pool53Part0311
    gPool1p53_pool53Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0314 : BasePool := (.node gPool1p53_pool53Part0310
    gPool1p53_pool53Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0315 : BasePool := (.node gPool1p53_pool53Part0307
    gPool1p53_pool53Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0316 : BasePool := (.node gPool1p53_pool53Part0300
    gPool1p53_pool53Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0317 : BasePool := (.node gPool1p53_pool53Part0285
    gPool1p53_pool53Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0318 : BasePool := (.leaf ⟨((2917, 3860, 256), (-3220,
    2245,
    2840),
    (2144, -1880, 3917)), 3, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0319 : BasePool := (.leaf ⟨((-3035, 2320, -2980), (-3728,
    -1229, 2840), (604,
    4072, 2555)), 2, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0320 : BasePool := (.node gPool1p53_pool53Part0318
    gPool1p53_pool53Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0321 : BasePool := (.leaf ⟨((101, 2732, -4000), (-340,
    3995,
    2720), (4832,
    224, 275)), 1, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0322 : BasePool := (.leaf ⟨((389, -3652, -3160), (-4100,
    -1925, 1720), (-2552, 2536,
    -3245)), 1, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0323 : BasePool := (.node gPool1p53_pool53Part0321
    gPool1p53_pool53Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0324 : BasePool := (.node gPool1p53_pool53Part0320
    gPool1p53_pool53Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0325 : BasePool := (.leaf ⟨((3299, -340, 3532), (3332,
    1955,
    -2924),
    (-1220, 4420, 1565)), 2, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0326 : BasePool := (.leaf ⟨((-35, 92, 4844), (3220,
    -3619,
    92), (3620, 3220,
    -35)), 4, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0327 : BasePool := (.node gPool1p53_pool53Part0325
    gPool1p53_pool53Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0328 : BasePool := (.leaf ⟨((955, -2740, -3880), (4660,
    1307, 224), (920, -3776,
    2893)), 4, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0329 : BasePool := (.leaf ⟨((2817, -3006, 2550), (-3930,
    -2385, 1530), (306, -2958,
    -3825)), 0, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0330 : BasePool := (.node gPool1p53_pool53Part0328
    gPool1p53_pool53Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0331 : BasePool := (.node gPool1p53_pool53Part0327
    gPool1p53_pool53Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0332 : BasePool := (.node gPool1p53_pool53Part0324
    gPool1p53_pool53Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0333 : BasePool := (.leaf ⟨((-4165, 680, -2380), (392,
    4781,
    680),
    (2444, 392, -4165)), 1, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0334 : BasePool := (.leaf ⟨((2893, -3776, -920), (-224,
    -1307, 4660), (-3880,
    -2740, -955)), 1, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0335 : BasePool := (.node gPool1p53_pool53Part0333
    gPool1p53_pool53Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0336 : BasePool := (.leaf ⟨((-2075, 4288, 884), (-4000,
    -1459, -2312),
    (-1780, -1720, 4165)), 2, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0337 : BasePool := (.leaf ⟨((-763, 1316, -4600), (-484,
    4613, 1400), (4760,
    680, -595)), 1, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0338 : BasePool := (.node gPool1p53_pool53Part0336
    gPool1p53_pool53Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0339 : BasePool := (.node gPool1p53_pool53Part0335
    gPool1p53_pool53Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0340 : BasePool := (.leaf ⟨((-35, -4580, -1580), (4436,
    605,
    -1852),
    (1948, -1460, 4189)), 1, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0341 : BasePool := (.leaf ⟨((485, -1264, 4652), (4720,
    1075,
    -200), (-980,
    4552, 1339)), 1, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0342 : BasePool := (.node gPool1p53_pool53Part0340
    gPool1p53_pool53Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0343 : BasePool := (.leaf ⟨((-563, 520, 4784), (520,
    4795,
    -460), (-4784, 460,
    -613)), 2, 3, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0344 : BasePool := (.leaf ⟨((-1445, 880, -4540), (1360,
    4627, 464), (4420, -1136, -1627)),
    2, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0345 : BasePool := (.node gPool1p53_pool53Part0343
    gPool1p53_pool53Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0346 : BasePool := (.node gPool1p53_pool53Part0342
    gPool1p53_pool53Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0347 : BasePool := (.node gPool1p53_pool53Part0339
    gPool1p53_pool53Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0348 : BasePool := (.node gPool1p53_pool53Part0332
    gPool1p53_pool53Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0349 : BasePool := (.leaf ⟨((1955, -4316, -1012), (2380,
    1955,
    -3740), (3740, 1012, 2909)), 3, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0350 : BasePool := (.leaf ⟨((-3923, 2840, 136), (-1720,
    -2555, 3740),
    (2264, 2980, 3077)), 3, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0351 : BasePool := (.node gPool1p53_pool53Part0349
    gPool1p53_pool53Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0352 : BasePool := (.leaf ⟨((-2275, 4220, -700), (1484,
    35,
    -4612),
    (-4012, -2380, -1309)), 1, 3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0353 : BasePool := (.leaf ⟨((1885, -1972, -4004), (-4420,
    -221, -1972),
    (620, 4420, -1885)), 3, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0354 : BasePool := (.node gPool1p53_pool53Part0352
    gPool1p53_pool53Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0355 : BasePool := (.node gPool1p53_pool53Part0351
    gPool1p53_pool53Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0356 : BasePool := (.leaf ⟨((2275, 4220, 700), (1484,
    -35,
    -4612), (-4012, 2380, -1309)), 3, 3, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0357 : BasePool := (.leaf ⟨((-2125, 800, 4280), (-4352,
    -539,
    -2060), (136, -4748, 955)), 1, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0358 : BasePool := (.node gPool1p53_pool53Part0356
    gPool1p53_pool53Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0359 : BasePool := (.leaf ⟨((-955, -4660, -920), (-4492,
    581,
    1720), (-1544, 1192, -4435)), 2, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0360 : BasePool := (.leaf ⟨((1955, 2380, 3740), (1564,
    -4195, 1852),
    (4148, 460, -2461)), 3, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0361 : BasePool := (.node gPool1p53_pool53Part0359
    gPool1p53_pool53Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0362 : BasePool := (.node gPool1p53_pool53Part0358
    gPool1p53_pool53Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0363 : BasePool := (.node gPool1p53_pool53Part0355
    gPool1p53_pool53Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0364 : BasePool := (.leaf ⟨((2405, 2420, -3440),
    (3700, 667, 3056), (2000, -4144, -1517)), 2, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0365 : BasePool := (.leaf ⟨((205, -3920, 2840), (-3280,
    -2203, -2804), (3560, -1804, -2747)), 2, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0366 : BasePool := (.node gPool1p53_pool53Part0364
    gPool1p53_pool53Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0367 : BasePool := (.leaf ⟨((-1531, 2908, 3560),
    (-4580, -1285, -920), (392, -3656, 3155)), 3, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0368 : BasePool := (.leaf ⟨((-595, -3880, -2840),
    (4216, 955, -2188), (2312, -2740, 3259)), 2, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0369 : BasePool := (.node gPool1p53_pool53Part0367
    gPool1p53_pool53Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0370 : BasePool := (.node gPool1p53_pool53Part0366
    gPool1p53_pool53Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0371 : BasePool := (.leaf ⟨((4685, 1120,
    -520), (-1088, 4709, 340), (584, -212, 4805)), 3, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0372 : BasePool := (.leaf ⟨((-4645, -992, -956),
    (-640, 4531, -1592), (1220, -1400, -4475)), 4, 5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0373 : BasePool := (.node gPool1p53_pool53Part0371
    gPool1p53_pool53Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0374 : BasePool := (.leaf ⟨((1925, 1720, 4100),
    (2536, 3245, -2552), (-3652, 3160, 389)), 3, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0375 : BasePool := (.leaf ⟨((-2747, -3980, -296), (-3700,
    2405, 2000), (-1496, 1360, -4403)), 1, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0376 : BasePool := (.node gPool1p53_pool53Part0374
    gPool1p53_pool53Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0377 : BasePool := (.node gPool1p53_pool53Part0373
    gPool1p53_pool53Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0378 : BasePool := (.node gPool1p53_pool53Part0370
    gPool1p53_pool53Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0379 : BasePool := (.node gPool1p53_pool53Part0363
    gPool1p53_pool53Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0380 : BasePool := (.node gPool1p53_pool53Part0348
    gPool1p53_pool53Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0381 : BasePool := (.node gPool1p53_pool53Part0317
    gPool1p53_pool53Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0382 : BasePool := (.leaf ⟨((-3475, 2000, 2720), (-1328,
    2779, -3740), (-3104, -3428, -1445)), 1, 4, 1,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0383 : BasePool := (.leaf ⟨((-3763, 2984, 640), (-1384,
    -763, -4580), (-2720, -3740, 1445)), 2, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0384 : BasePool := (.node gPool1p53_pool53Part0382
    gPool1p53_pool53Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0385 : BasePool := (.leaf ⟨((-3101, 1268, 3500), (3620,
    -35,
    3220), (868, 4676, -925)), 4, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0386 : BasePool := (.leaf ⟨((-3973, 964, -2600), (-2236,
    1573, 4000), (1640, 4480, -845)), 4, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0387 : BasePool := (.node gPool1p53_pool53Part0385
    gPool1p53_pool53Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0388 : BasePool := (.node gPool1p53_pool53Part0384
    gPool1p53_pool53Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0389 : BasePool := (.leaf ⟨((-3245, -3160, -1720),
    (-1720,
    3397, -2996), (3160, -1396, -3397)), 4,
    6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0390 : BasePool := (.leaf ⟨((-3763, 640, 2984), (-2720,
    1445, -3740), (-1384, -4580, -763)), 3, 3,
    12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0391 : BasePool := (.node gPool1p53_pool53Part0389
    gPool1p53_pool53Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0392 : BasePool := (.leaf ⟨((2885, -3892, -56), (2380,
    1819,
    -3808), (3080, 2240, 2995)), 2, 5,
    9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0393 : BasePool := (.leaf ⟨((-4795, -140, 680), (-140,
    -4453, -1904), (680, -1904, 4403)), 3, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0394 : BasePool := (.node gPool1p53_pool53Part0392
    gPool1p53_pool53Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0395 : BasePool := (.node gPool1p53_pool53Part0391
    gPool1p53_pool53Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0396 : BasePool := (.node gPool1p53_pool53Part0388
    gPool1p53_pool53Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0397 : BasePool := (.leaf ⟨((3917, -2720, 856), (2560,
    3995,
    980), (-1256, -340, 4667)), 4,
    2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0398 : BasePool := (.leaf ⟨((3995, -2380, -1360), (2636,
    3995, 752), (752, -1360, 4589)), 1, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0399 : BasePool := (.node gPool1p53_pool53Part0397
    gPool1p53_pool53Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0400 : BasePool := (.leaf ⟨((-4315, -880, -2020), (-1552,
    -1939, 4160), (-1564, 4352, 1445)), 1, 4, 15,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0401 : BasePool := (.leaf ⟨((-667, -4244, -2240), (4756,
    -283, -880), (640, -2320, 4205)), 4, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0402 : BasePool := (.node gPool1p53_pool53Part0400
    gPool1p53_pool53Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0403 : BasePool := (.node gPool1p53_pool53Part0399
    gPool1p53_pool53Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0404 : BasePool := (.leaf ⟨((2245, 1880, 3860), (-2296,
    -3155, 2872), (3628, -3160, -571)), 4, 2,
    9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0405 : BasePool := (.leaf ⟨((2245, 1880, -3860), (-2296,
    -3155, -2872), (-3628, 3160, -571)), 3, 3, 10,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0406 : BasePool := (.node gPool1p53_pool53Part0404
    gPool1p53_pool53Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0407 : BasePool := (.leaf ⟨((-635, -2180, -4280), (4156,
    1915, -1592), (2408, -3880, 1619)), 1, 2, 6,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0408 : BasePool := (.leaf ⟨((2309, 1288, 4060), (3640,
    -2995, -1120), (2212, 3584, -2395)), 4, 4, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0409 : BasePool := (.node gPool1p53_pool53Part0407
    gPool1p53_pool53Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0410 : BasePool := (.node gPool1p53_pool53Part0406
    gPool1p53_pool53Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0411 : BasePool := (.node gPool1p53_pool53Part0403
    gPool1p53_pool53Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0412 : BasePool := (.node gPool1p53_pool53Part0396
    gPool1p53_pool53Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0413 : BasePool := (.leaf ⟨((4453, -140, 1904), (-140,
    4795,
    680), (-1904,
    -680, 4403)), 2, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0414 : BasePool := (.leaf ⟨((1075, 4168, -2224), (-3400,
    -901, -3332), (-3280, 2300,
    2725)), 2, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0415 : BasePool := (.node gPool1p53_pool53Part0413
    gPool1p53_pool53Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0416 : BasePool := (.leaf ⟨((-4261, -2048, -1060),
    (-2240,
    4205, 880), (548, 1264,
    -4645)), 3, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0417 : BasePool := (.leaf ⟨((-4709, -812, -800), (-340,
    -2245, 4280), (-1088, 4216,
    2125)), 1, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0418 : BasePool := (.node gPool1p53_pool53Part0416
    gPool1p53_pool53Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0419 : BasePool := (.node gPool1p53_pool53Part0415
    gPool1p53_pool53Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0420 : BasePool := (.leaf ⟨((3299, 3532, -340), (-1220,
    1565, 4420),
    (3332, -2924, 1955)), 3, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0421 : BasePool := (.leaf ⟨((-1819, -2240, -3892),
    (-3808,
    2995, 56), (2380,
    3080, -2885)), 3, 2, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0422 : BasePool := (.node gPool1p53_pool53Part0420
    gPool1p53_pool53Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0423 : BasePool := (.leaf ⟨((4301, -920, -2032), (-1768,
    1285, -4324),
    (1360, 4580, 805)), 3, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0424 : BasePool := (.leaf ⟨((-1819, 3892, 2240), (2380,
    2885, -3080), (-3808,
    -56, -2995)), 3, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0425 : BasePool := (.node gPool1p53_pool53Part0423
    gPool1p53_pool53Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0426 : BasePool := (.node gPool1p53_pool53Part0422
    gPool1p53_pool53Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0427 : BasePool := (.node gPool1p53_pool53Part0419
    gPool1p53_pool53Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0428 : BasePool := (.leaf ⟨((4531, 1592, -640), (1400,
    -4475, -1220), (-992, 956, -4645)), 4, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0429 : BasePool := (.leaf ⟨((-2363, -1816, -3820), (4216,
    -1363, -1960), (-340, -4280, 2245)), 4, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0430 : BasePool := (.node gPool1p53_pool53Part0428
    gPool1p53_pool53Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0431 : BasePool := (.leaf ⟨((1477, -3436, 3080),
    (-2836, -3227, -2240), (3640, -1120, -2995)), 4, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0432 : BasePool := (.leaf ⟨((1885, -3980, 2020),
    (-3164, 355, 3652), (-3148, -2740, -2461)), 1, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0433 : BasePool := (.node gPool1p53_pool53Part0431
    gPool1p53_pool53Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0434 : BasePool := (.node gPool1p53_pool53Part0430
    gPool1p53_pool53Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0435 : BasePool := (.leaf ⟨((-1925,
    4100, 1720), (-3652, -389, -3160), (-2536, -2552, 3245)), 3, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0436 : BasePool := (.leaf ⟨((-4475,
    -1400, -1220), (472, 2221, -4280), (1796, -4072, -1915)), 1, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0437 : BasePool := (.node gPool1p53_pool53Part0435
    gPool1p53_pool53Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0438 : BasePool := (.leaf ⟨((2309, 4060, -1288), (2212,
    -2395, -3584), (-3640, 1120, -2995)), 3, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0439 : BasePool := (.leaf ⟨((-4165, 1720, -1780), (-1496,
    -4525, -872), (-1972, -200, 4421)), 3, 3, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0440 : BasePool := (.node gPool1p53_pool53Part0438
    gPool1p53_pool53Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0441 : BasePool := (.node gPool1p53_pool53Part0437
    gPool1p53_pool53Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0442 : BasePool := (.node gPool1p53_pool53Part0434
    gPool1p53_pool53Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0443 : BasePool := (.node gPool1p53_pool53Part0427
    gPool1p53_pool53Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0444 : BasePool := (.node gPool1p53_pool53Part0412
    gPool1p53_pool53Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0445 : BasePool := (.leaf ⟨((-2989, -3752, -680), (-3080,
    2885, -2380), (2248, -1036,
    -4165)), 4, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0446 : BasePool := (.leaf ⟨((-2363, -3820, -1816), (340,
    -2245, 4280), (-4216, 1960,
    1363)), 4, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0447 : BasePool := (.node gPool1p53_pool53Part0445
    gPool1p53_pool53Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0448 : BasePool := (.leaf ⟨((-4195, 460, 2380), (1852,
    -2461, 3740), (1564, 4148,
    1955)), 4, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0449 : BasePool := (.leaf ⟨((1477, 3080, -3436), (3640,
    -2995, -1120), (-2836, -2240,
    -3227)), 4, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0450 : BasePool := (.node gPool1p53_pool53Part0448
    gPool1p53_pool53Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0451 : BasePool := (.node gPool1p53_pool53Part0447
    gPool1p53_pool53Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0452 : BasePool := (.leaf ⟨((-1885, -2020, 3980), (3148,
    2461, 2740),
    (-3164, 3652, 355)), 1, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0453 : BasePool := (.leaf ⟨((-4195, -1796, -1628), (2420,
    -2915, -3020), (140,
    -3428, 3421)), 4, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0454 : BasePool := (.node gPool1p53_pool53Part0452
    gPool1p53_pool53Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0455 : BasePool := (.leaf ⟨((3685, -1888, 2516), (-2720,
    -3859, 1088),
    (1580, -2240, -3995)), 4, 5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0456 : BasePool := (.leaf ⟨((2765, -3880, -880), (-2728,
    -2629, 3020),
    (-2896, -1228, -3685)), 1, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0457 : BasePool := (.node gPool1p53_pool53Part0455
    gPool1p53_pool53Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0458 : BasePool := (.node gPool1p53_pool53Part0454
    gPool1p53_pool53Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0459 : BasePool := (.node gPool1p53_pool53Part0451
    gPool1p53_pool53Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0460 : BasePool := (.leaf ⟨((733, 4420, -1844),
    (-2380, 1955, 3740), (4156, 340, 2467)), 1, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0461 : BasePool := (.leaf ⟨((1669, -3992, 2180), (-4520,
    -1715, 320), (508, -2144, -4315)), 2, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0462 : BasePool := (.node gPool1p53_pool53Part0460
    gPool1p53_pool53Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0463 : BasePool := (.leaf ⟨((4165, 2420, -520), (1972,
    -2629, 3560), (1496, -3272, -3245)), 4, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0464 : BasePool := (.leaf ⟨((-3475, 3280, -800), (-3376,
    -3365, 868), (32, 1180, 4699)), 4, 3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0465 : BasePool := (.node gPool1p53_pool53Part0463
    gPool1p53_pool53Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0466 : BasePool := (.node gPool1p53_pool53Part0462
    gPool1p53_pool53Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0467 : BasePool := (.leaf ⟨((-4765, 620, -620),
    (-868, -2851, 3820), (124, 3868, 2915)), 2, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0468 : BasePool := (.leaf ⟨((3973, 2236, 1640), (964,
    1573, -4480), (-2600, 4000, 845)), 2, 4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0469 : BasePool := (.node gPool1p53_pool53Part0467
    gPool1p53_pool53Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0470 : BasePool := (.leaf ⟨((-1507, -3020, -3476),
    (-4580, 605, 1460), (-476, 3740, -3043)), 4, 2, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0471 : BasePool := (.leaf ⟨((-563, 1360, 4616), (-2320,
    3995, -1460), (-4216, -2380, 187)), 2, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0472 : BasePool := (.node gPool1p53_pool53Part0470
    gPool1p53_pool53Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0473 : BasePool := (.node gPool1p53_pool53Part0469
    gPool1p53_pool53Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0474 : BasePool := (.node gPool1p53_pool53Part0466
    gPool1p53_pool53Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0475 : BasePool := (.node gPool1p53_pool53Part0459
    gPool1p53_pool53Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0476 : BasePool := (.leaf ⟨((3475, -3232, -976), (800,
    2149,
    -4268), (3280, 2900, 2075)), 4, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0477 : BasePool := (.leaf ⟨((-1819,
    -3808, -2380), (-2240, 2995, -3080), (3892, -56, -2885)), 1, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0478 : BasePool := (.node gPool1p53_pool53Part0476
    gPool1p53_pool53Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0479 : BasePool := (.leaf ⟨((-4379, 1460, 1472), (-1972,
    -3995, -1904), (640, -2320, 4205)), 4, 3, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0480 : BasePool := (.leaf ⟨((-2995, 3080, 2240), (56,
    2885,
    -3892), (-3808, -2380, -1819)), 1, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0481 : BasePool := (.node gPool1p53_pool53Part0479
    gPool1p53_pool53Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0482 : BasePool := (.node gPool1p53_pool53Part0478
    gPool1p53_pool53Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0483 : BasePool := (.leaf ⟨((-205, 80, 4840), (880,
    -4763,
    116), (4760, 884, 187)), 2, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0484 : BasePool := (.leaf ⟨((1477, 364, 4600), (4564,
    -827,
    -1400), (680, 4760, -595)), 1, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0485 : BasePool := (.node gPool1p53_pool53Part0483
    gPool1p53_pool53Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0486 : BasePool := (.leaf ⟨((-403, -4000, -2704), (1760,
    2405, -3820), (4496, -1300, 1253)), 1, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0487 : BasePool := (.leaf ⟨((-1915, 2236, 3848), (-4420,
    -1445, -1360), (520, -4048, 2611)), 3, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0488 : BasePool := (.node gPool1p53_pool53Part0486
    gPool1p53_pool53Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0489 : BasePool := (.node gPool1p53_pool53Part0485
    gPool1p53_pool53Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0490 : BasePool := (.node gPool1p53_pool53Part0482
    gPool1p53_pool53Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0491 : BasePool := (.leaf ⟨((-2555, -2980, -2840),
    (-3740,
    3077, 136), (1720, 2264, -3923)), 3, 5,
    12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0492 : BasePool := (.leaf ⟨((2765, -680, -3920), (3032,
    3451, 1540), (2576, -3332, 2395)), 4, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0493 : BasePool := (.node gPool1p53_pool53Part0491
    gPool1p53_pool53Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0494 : BasePool := (.leaf ⟨((773, 3400, 3364), (4520,
    595,
    -1640), (-1564, 3400, -3077)), 4, 2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0495 : BasePool := (.leaf ⟨((-595, -1640, -4520), (-3400,
    -3077, 1564), (-3400, 3364, -773)), 4, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0496 : BasePool := (.node gPool1p53_pool53Part0494
    gPool1p53_pool53Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0497 : BasePool := (.node gPool1p53_pool53Part0493
    gPool1p53_pool53Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0498 : BasePool := (.leaf ⟨((1757, -3124, -3260), (-4324,
    -157, -2180), (1300, 3700, -2845)), 2, 1,
    5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0499 : BasePool := (.leaf ⟨((-667, 4756, -640), (4244,
    283,
    -2320), (-2240, -880, -4205)), 3, 4, 12,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0500 : BasePool := (.node gPool1p53_pool53Part0498
    gPool1p53_pool53Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0501 : BasePool := (.leaf ⟨((1445, 2020, 4160), (3740,
    2053,
    -2296), (-2720, 3896, -947)), 3, 5, 17,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0502 : BasePool := (.leaf ⟨((-2765, -3032, 2576), (680,
    -3451, -3332), (3920, -1540, 2395)), 2, 6, 13,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0503 : BasePool := (.node gPool1p53_pool53Part0501
    gPool1p53_pool53Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0504 : BasePool := (.node gPool1p53_pool53Part0500
    gPool1p53_pool53Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0505 : BasePool := (.node gPool1p53_pool53Part0497
    gPool1p53_pool53Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0506 : BasePool := (.node gPool1p53_pool53Part0490
    gPool1p53_pool53Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0507 : BasePool := (.node gPool1p53_pool53Part0475
    gPool1p53_pool53Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0508 : BasePool := (.node gPool1p53_pool53Part0444
    gPool1p53_pool53Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0509 : BasePool := (.node gPool1p53_pool53Part0381
    gPool1p53_pool53Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p53_pool53Part0510 : BasePool := (.node gPool1p53_pool53Part0254
    gPool1p53_pool53Part0509)

/-- Generated certificate root. -/
noncomputable def pool53 : BasePool := gPool1p53_pool53Part0510

theorem pool53_ok : poolValid 17 19 dirs17 dirs19 pool53 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
