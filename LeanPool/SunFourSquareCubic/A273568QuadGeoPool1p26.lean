/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p26 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool26` for the quad geo pool1p26 case. -/
noncomputable abbrev gPool1p26_pool26Part0000 : BasePool := (.leaf ⟨((-2555, -2840, 2980), (1720,
    -3923, -2264), (3740, -136, 3077)), 1, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0001 : BasePool := (.leaf ⟨((2245, 3220, -2840), (-3860,
    2917,
    256), (1880, 2144, 3917)), 1, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0002 : BasePool := (.node gPool1p26_pool26Part0000
    gPool1p26_pool26Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0003 : BasePool := (.leaf ⟨((-1955, 4396, -572), (-4420,
    -1885,
    620), (340, 772, 4771)), 1, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0004 : BasePool := (.leaf ⟨((-1075, -2992, 3656), (-4400,
    -731, -1892),
    (1720, -3740, -2555)), 1, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0005 : BasePool := (.node gPool1p26_pool26Part0003
    gPool1p26_pool26Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0006 : BasePool := (.node gPool1p26_pool26Part0002
    gPool1p26_pool26Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0007 : BasePool := (.leaf ⟨((-3155, -1400, 3400), (-3160,
    3323, -1564), (-1880, -3236, -3077)), 1, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0008 : BasePool := (.leaf ⟨((-955, -2188, -4216), (2740,
    3259,
    -2312), (3880, -2840, 595)), 1, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0009 : BasePool := (.node gPool1p26_pool26Part0007
    gPool1p26_pool26Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0010 : BasePool := (.leaf ⟨((3035, 992, 3644), (2720,
    2669,
    -2992), (-2620, 3920, 1115)), 1, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0011 : BasePool := (.leaf ⟨((-4315, 1052, -1936), (2020,
    3589,
    -2552), (880, -3080, -3635)), 1, 6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0012 : BasePool := (.node gPool1p26_pool26Part0010
    gPool1p26_pool26Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0013 : BasePool := (.node gPool1p26_pool26Part0009
    gPool1p26_pool26Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0014 : BasePool := (.node gPool1p26_pool26Part0006
    gPool1p26_pool26Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0015 : BasePool := (.leaf ⟨((-355, 1676,
    4532), (-4580, -1565, 220), (1540, -4268, 1699)), 1, 6, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0016 : BasePool := (.leaf ⟨((-3035, 3748, -464),
    (-2980, -2011, 3248), (2320, 2320, 3565)), 1, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0017 : BasePool := (.node gPool1p26_pool26Part0015
    gPool1p26_pool26Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0018 : BasePool := (.leaf ⟨((-2075, -2132,
    -3824), (2900, 2501, -2968), (3280, -3560, 205)), 1, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0019 : BasePool := (.leaf ⟨((2405, -3820, 1760),
    (-1300, 1253, 4496), (-4000, -2704, -403)), 1, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0020 : BasePool := (.node gPool1p26_pool26Part0018
    gPool1p26_pool26Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0021 : BasePool := (.node gPool1p26_pool26Part0017
    gPool1p26_pool26Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0022 : BasePool := (.leaf ⟨((-1955,
    -3332, -2924), (340, -3299, 3532), (-4420, 1220, 1565)), 1, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0023 : BasePool := (.leaf ⟨((5, 3740,
    -3080), (-4708, 731, 880), (1144, 2992, 3635)), 2, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0024 : BasePool := (.node gPool1p26_pool26Part0022
    gPool1p26_pool26Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0025 : BasePool := (.leaf ⟨((605, 3740,
    -3020), (3988, 1309, 2420), (2684, -2788, -2915)), 2, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0026 : BasePool := (.leaf ⟨((-2651, -668, -4000),
    (-3740, -1445, 2720), (-1568, 4576, 275)), 2, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0027 : BasePool := (.node gPool1p26_pool26Part0025
    gPool1p26_pool26Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0028 : BasePool := (.node gPool1p26_pool26Part0024
    gPool1p26_pool26Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0029 : BasePool := (.node gPool1p26_pool26Part0021
    gPool1p26_pool26Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0030 : BasePool := (.node gPool1p26_pool26Part0014
    gPool1p26_pool26Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0031 : BasePool := (.leaf ⟨((-4531, 992, -1400), (-640,
    -4645, -1220), (-1592, -956, 4475)), 2, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0032 : BasePool := (.leaf ⟨((-2011, -3748, 2320), (2980,
    -3035, -2320), (3248, 464, 3565)), 2, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0033 : BasePool := (.node gPool1p26_pool26Part0031
    gPool1p26_pool26Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0034 : BasePool := (.leaf ⟨((-403, -2704, 4000), (4496,
    1253, 1300), (-1760, 3820, 2405)), 2, 1, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0035 : BasePool := (.leaf ⟨((3685,
    880, 3020), (-368, -4499, 1760), (3124, -1568, -3355)), 2, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0036 : BasePool := (.node gPool1p26_pool26Part0034
    gPool1p26_pool26Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0037 : BasePool := (.node gPool1p26_pool26Part0033
    gPool1p26_pool26Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0038 : BasePool := (.leaf ⟨((1627, -464, -4540), (1136,
    -4627, 880), (-4420, -1360, -1445)), 2, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0039 : BasePool := (.leaf ⟨((3365, -3280, 1180), (-112,
    -1741, -4520), (3484, 3112, -1285)), 2, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0040 : BasePool := (.node gPool1p26_pool26Part0038
    gPool1p26_pool26Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0041 : BasePool := (.leaf ⟨((1285, 1180, 4520), (2012,
    4091,
    -1640), (-4216, 2312, 595)), 2, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0042 : BasePool := (.leaf ⟨((-389, -2552, 4100), (-3160,
    3245, 1720), (-3652, -2536, -1925)), 2, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0043 : BasePool := (.node gPool1p26_pool26Part0041
    gPool1p26_pool26Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0044 : BasePool := (.node gPool1p26_pool26Part0040
    gPool1p26_pool26Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0045 : BasePool := (.node gPool1p26_pool26Part0037
    gPool1p26_pool26Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0046 : BasePool := (.leaf ⟨((3365, -1180, 3280), (-868,
    -4699, -800), (3376, -32, -3475)), 2, 1,
    15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0047 : BasePool := (.leaf ⟨((-2995, 2240, -3080), (3808,
    1819, -2380), (56, -3892, -2885)), 2, 1, 15,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0048 : BasePool := (.node gPool1p26_pool26Part0046
    gPool1p26_pool26Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0049 : BasePool := (.leaf ⟨((4195, 1060, 2180), (-812,
    -3491, 3260), (2284, -3188, -2845)), 2, 1,
    16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0050 : BasePool := (.leaf ⟨((485, 80, -4820), (1552,
    -4589,
    80), (-4564, -1552, -485)), 2, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0051 : BasePool := (.node gPool1p26_pool26Part0049
    gPool1p26_pool26Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0052 : BasePool := (.node gPool1p26_pool26Part0048
    gPool1p26_pool26Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0053 : BasePool := (.leaf ⟨((-3043, -724, 3700), (-476,
    -4643, -1300), (3740, -1180, 2845)), 2, 1,
    18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0054 : BasePool := (.leaf ⟨((1253, -1300, -4496), (-3820,
    2405, -1760), (2704, 4000, -403)), 2, 2, 8,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0055 : BasePool := (.node gPool1p26_pool26Part0053
    gPool1p26_pool26Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0056 : BasePool := (.leaf ⟨((-4027, 2060, -1736), (-1460,
    955, 4520), (2264, 4280, -173)), 2, 2, 10,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0057 : BasePool := (.leaf ⟨((2221, -1400, -4072), (-472,
    4475, -1796), (4280, 1220, 1915)), 2, 2, 11,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0058 : BasePool := (.node gPool1p26_pool26Part0056
    gPool1p26_pool26Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0059 : BasePool := (.node gPool1p26_pool26Part0055
    gPool1p26_pool26Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0060 : BasePool := (.node gPool1p26_pool26Part0052
    gPool1p26_pool26Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0061 : BasePool := (.node gPool1p26_pool26Part0045
    gPool1p26_pool26Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0062 : BasePool := (.node gPool1p26_pool26Part0030
    gPool1p26_pool26Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0063 : BasePool := (.leaf ⟨((-1565, 220, 4580), (2804,
    3875,
    772),
    (-3628, 2900, -1379)), 2, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0064 : BasePool := (.leaf ⟨((-1253, 3820, -2704), (-1300,
    2405, 4000),
    (4496, 1760, 403)), 2, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0065 : BasePool := (.node gPool1p26_pool26Part0063
    gPool1p26_pool26Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0066 : BasePool := (.leaf ⟨((733, -1844, -4420), (4156,
    2467, -340),
    (2380, -3740, 1955)), 2, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0067 : BasePool := (.leaf ⟨((2395, 1540, 3920), (-3332,
    3451, 680), (-2576,
    -3032, 2765)), 2, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0068 : BasePool := (.node gPool1p26_pool26Part0066
    gPool1p26_pool26Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0069 : BasePool := (.node gPool1p26_pool26Part0065
    gPool1p26_pool26Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0070 : BasePool := (.leaf ⟨((2501, 2132, -3560), (-2900,
    -2075,
    -3280), (-2968, 3824, 205)), 2, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0071 : BasePool := (.leaf ⟨((-901, -1432, 4540), (-4760,
    205, -880),
    (68, -4624, -1445)), 2, 4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0072 : BasePool := (.node gPool1p26_pool26Part0070
    gPool1p26_pool26Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0073 : BasePool := (.leaf ⟨((2245, -4280, -340), (1960,
    1363, -4216),
    (3820, 1816, 2363)), 2, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0074 : BasePool := (.leaf ⟨((-605, 172, -4804), (-4540,
    1571, 628), (1580,
    4580, -35)), 2, 5, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0075 : BasePool := (.node gPool1p26_pool26Part0073
    gPool1p26_pool26Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0076 : BasePool := (.node gPool1p26_pool26Part0072
    gPool1p26_pool26Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0077 : BasePool := (.node gPool1p26_pool26Part0069
    gPool1p26_pool26Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0078 : BasePool := (.leaf ⟨((3475, 976, -3232), (-3280,
    2075,
    -2900), (800, 4268, 2149)), 2, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0079 : BasePool := (.leaf ⟨((2245, 3628, -2296), (-3860,
    571, -2872),
    (-1880, 3160, 3155)), 2, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0080 : BasePool := (.node gPool1p26_pool26Part0078
    gPool1p26_pool26Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0081 : BasePool := (.leaf ⟨((4165, -308, 2456), (-2380,
    -1819, 3808),
    (680, -4480, -1715)), 2, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0082 : BasePool := (.leaf ⟨((-1955, 1012, 4316), (-3740,
    -2909, -1012),
    (2380, -3740, 1955)), 2, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0083 : BasePool := (.node gPool1p26_pool26Part0081
    gPool1p26_pool26Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0084 : BasePool := (.node gPool1p26_pool26Part0080
    gPool1p26_pool26Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0085 : BasePool := (.leaf ⟨((2125, 1024, 4232), (-2720,
    -3365, 2180), (3400, -3332, -901)), 2, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0086 : BasePool := (.leaf ⟨((2405, 884, -4112), (-2420,
    4165,
    -520), (3440, 2312, 2509)), 2, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0087 : BasePool := (.node gPool1p26_pool26Part0085
    gPool1p26_pool26Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0088 : BasePool := (.leaf ⟨((-355, 4532, -1676), (-1540,
    -1699,
    -4268), (-4580, 220, 1565)), 2, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0089 : BasePool := (.leaf ⟨((-605, -2684, -3988), (-3020,
    -2915,
    2420), (-3740, 2788, -1309)), 2, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0090 : BasePool := (.node gPool1p26_pool26Part0088
    gPool1p26_pool26Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0091 : BasePool := (.node gPool1p26_pool26Part0087
    gPool1p26_pool26Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0092 : BasePool := (.node gPool1p26_pool26Part0084
    gPool1p26_pool26Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0093 : BasePool := (.node gPool1p26_pool26Part0077
    gPool1p26_pool26Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0094 : BasePool := (.leaf ⟨((3155,
    -3640, 520), (2600, 2693, 3076), (-2600, -1724, 3707)), 2, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0095 : BasePool := (.leaf ⟨((-35, 1948,
    4436), (-1580, 4189, -1852), (-4580, -1460, 605)), 2, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0096 : BasePool := (.node gPool1p26_pool26Part0094
    gPool1p26_pool26Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0097 : BasePool := (.leaf ⟨((485,
    -2720, 3980), (-3808, -2669, -1360), (2956, -2992, -2405)), 3, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0098 : BasePool := (.leaf ⟨((733, 1844,
    4420), (-4156, 2467, -340), (-2380, -3740, 1955)), 3, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0099 : BasePool := (.node gPool1p26_pool26Part0097
    gPool1p26_pool26Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0100 : BasePool := (.node gPool1p26_pool26Part0096
    gPool1p26_pool26Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0101 : BasePool := (.leaf ⟨((2845, 3260, -2180), (3188,
    -3491, -1060), (-2284, -812, -4195)), 3, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0102 : BasePool := (.leaf ⟨((1955, 340, -4420), (-572,
    -4771, -620), (-4396, 772, -1885)), 3, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0103 : BasePool := (.node gPool1p26_pool26Part0101
    gPool1p26_pool26Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0104 : BasePool := (.leaf ⟨((485, 4480, -1780), (2048,
    -1811, -4000), (-4364, -352, -2075)), 3, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0105 : BasePool := (.leaf ⟨((4067, -2444, 980), (-2044,
    -4067, -1660), (1660, 980, -4445)), 3, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0106 : BasePool := (.node gPool1p26_pool26Part0104
    gPool1p26_pool26Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0107 : BasePool := (.node gPool1p26_pool26Part0103
    gPool1p26_pool26Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0108 : BasePool := (.node gPool1p26_pool26Part0100
    gPool1p26_pool26Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0109 : BasePool := (.leaf ⟨((4741, -712, 700), (920,
    4435,
    -1720), (-388, 1816, 4475)), 3, 1, 14,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0110 : BasePool := (.leaf ⟨((-2125, -800, 4280), (4352,
    -539, 2060), (136, 4748, 955)), 3, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0111 : BasePool := (.node gPool1p26_pool26Part0109
    gPool1p26_pool26Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0112 : BasePool := (.leaf ⟨((2077, -340, -4364), (-4060,
    -1955, -1780), (-1636, 4420, -1123)), 3, 2, 2,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0113 : BasePool := (.leaf ⟨((2765, 880, -3880), (-2896,
    3685, -1228), (2728, 3020, 2629)), 3, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0114 : BasePool := (.node gPool1p26_pool26Part0112
    gPool1p26_pool26Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0115 : BasePool := (.node gPool1p26_pool26Part0111
    gPool1p26_pool26Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0116 : BasePool := (.leaf ⟨((-3397, 3160, -1396), (1720,
    3245, 3160), (2996, 1720, -3397)), 3, 2,
    8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0117 : BasePool := (.leaf ⟨((-1699, 1540, 4268), (-4532,
    -355, -1676), (-220, -4580, 1565)), 3, 2, 9,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0118 : BasePool := (.node gPool1p26_pool26Part0116
    gPool1p26_pool26Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0119 : BasePool := (.leaf ⟨((955, 4280, -2060), (136,
    -2125,
    -4352), (-4748, 800, -539)), 3, 2, 10,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0120 : BasePool := (.leaf ⟨((2077, -4060, 1636), (340,
    1955,
    4420), (-4364, -1780, 1123)), 3, 2, 12,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0121 : BasePool := (.node gPool1p26_pool26Part0119
    gPool1p26_pool26Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0122 : BasePool := (.node gPool1p26_pool26Part0118
    gPool1p26_pool26Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0123 : BasePool := (.node gPool1p26_pool26Part0115
    gPool1p26_pool26Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0124 : BasePool := (.node gPool1p26_pool26Part0108
    gPool1p26_pool26Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0125 : BasePool := (.node gPool1p26_pool26Part0093
    gPool1p26_pool26Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0126 : BasePool := (.node gPool1p26_pool26Part0062
    gPool1p26_pool26Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0127 : BasePool := (.leaf ⟨((3259, -1780, 3112), (3188,
    -485,
    -3616), (1640, 4480, 845)), 3, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0128 : BasePool := (.leaf ⟨((2611, -520, 4048), (-3848,
    -1915, 2236),
    (1360, -4420, -1445)), 3, 2, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0129 : BasePool := (.node gPool1p26_pool26Part0127
    gPool1p26_pool26Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0130 : BasePool := (.leaf ⟨((1477, 3080, 3436), (3640,
    -2995,
    1120), (2836, 2240, -3227)), 3, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0131 : BasePool := (.leaf ⟨((-1531, -4580, 392), (2908,
    -1285,
    -3656), (3560, -920, 3155)), 3, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0132 : BasePool := (.node gPool1p26_pool26Part0130
    gPool1p26_pool26Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0133 : BasePool := (.node gPool1p26_pool26Part0129
    gPool1p26_pool26Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0134 : BasePool := (.leaf ⟨((-221, -4420, 1972),
    (-1972, 1885, 4004), (-4420, -620, -1885)), 3, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0135 : BasePool := (.leaf ⟨((2765, -3920, 680), (2576,
    2395, 3332), (-3032, -1540, 3451)), 3, 3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0136 : BasePool := (.node gPool1p26_pool26Part0134
    gPool1p26_pool26Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0137 : BasePool := (.leaf ⟨((-1939, 880, 4352), (-1552,
    4315, -1564), (-4160, -2020, -1445)), 3, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0138 : BasePool := (.leaf ⟨((1613, 2560, -3784), (1760,
    3355,
    3020), (4216, -2380, 187)), 3, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0139 : BasePool := (.node gPool1p26_pool26Part0137
    gPool1p26_pool26Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0140 : BasePool := (.node gPool1p26_pool26Part0136
    gPool1p26_pool26Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0141 : BasePool := (.node gPool1p26_pool26Part0133
    gPool1p26_pool26Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0142 : BasePool := (.leaf ⟨((2309, 3640,
    -2212), (1288, -2995, -3584), (-4060, 1120, -2395)), 3, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0143 : BasePool := (.leaf ⟨((731, 2992, 3740),
    (-4400, -1075, 1720), (1892, -3656, 2555)), 3, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0144 : BasePool := (.node gPool1p26_pool26Part0142
    gPool1p26_pool26Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0145 : BasePool := (.leaf ⟨((91, 4412, -2000),
    (-1220, -1915, -4280), (-4688, 584, 1075)), 3, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0146 : BasePool := (.leaf ⟨((3997, -796, 2620), (1804,
    4253, -1460), (-2060, 2180, 3805)), 3, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0147 : BasePool := (.node gPool1p26_pool26Part0145
    gPool1p26_pool26Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0148 : BasePool := (.node gPool1p26_pool26Part0144
    gPool1p26_pool26Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0149 : BasePool := (.leaf ⟨((-4525, -200,
    -1720), (872, -4421, -1780), (-1496, -1972, 4165)), 3, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0150 : BasePool := (.leaf ⟨((3365, 1180,
    -3280), (868, -4699, -800), (-3376, -32, -3475)), 3, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0151 : BasePool := (.node gPool1p26_pool26Part0149
    gPool1p26_pool26Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0152 : BasePool := (.leaf ⟨((4403, -1904,
    680), (496, 2597, 4060), (-1960, -3620, 2555)), 3, 4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0153 : BasePool := (.leaf ⟨((1285, -1180, -4520),
    (-2012, 4091, -1640), (4216, 2312, 595)), 3, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0154 : BasePool := (.node gPool1p26_pool26Part0152
    gPool1p26_pool26Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0155 : BasePool := (.node gPool1p26_pool26Part0151
    gPool1p26_pool26Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0156 : BasePool := (.node gPool1p26_pool26Part0148
    gPool1p26_pool26Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0157 : BasePool := (.node gPool1p26_pool26Part0141
    gPool1p26_pool26Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0158 : BasePool := (.leaf ⟨((-605, -2788, 3916), (4660,
    -1309, -212), (1180, 3740, 2845)), 3, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0159 : BasePool := (.leaf ⟨((-3355, 1360, -3220), (-3440,
    -493, 3376), (620, 4624, 1307)), 3, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0160 : BasePool := (.node gPool1p26_pool26Part0158
    gPool1p26_pool26Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0161 : BasePool := (.leaf ⟨((4205, -1472, 1904), (640,
    4379,
    1972), (-2320, -1460, 3995)), 3, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0162 : BasePool := (.leaf ⟨((-35,
    1484, 4612), (4220, 2275, -700), (-2380, 4012, -1309)), 3, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0163 : BasePool := (.node gPool1p26_pool26Part0161
    gPool1p26_pool26Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0164 : BasePool := (.node gPool1p26_pool26Part0160
    gPool1p26_pool26Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0165 : BasePool := (.leaf ⟨((-1075, -3896, 2672), (-1720,
    2875, 3500), (-4400, -172, -2021)), 3, 5, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0166 : BasePool := (.leaf ⟨((635, -4664, 1148), (4280,
    1075,
    2000), (-2180, 752, 4261)), 3, 5, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0167 : BasePool := (.node gPool1p26_pool26Part0165
    gPool1p26_pool26Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0168 : BasePool := (.leaf ⟨((-2875, -1256, 3692), (1720,
    -4525, -200), (3500, 1192, 3131)), 3, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0169 : BasePool := (.leaf ⟨((3875, -2804, -772), (220,
    1565,
    -4580), (2900, 3628, 1379)), 3, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0170 : BasePool := (.node gPool1p26_pool26Part0168
    gPool1p26_pool26Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0171 : BasePool := (.node gPool1p26_pool26Part0167
    gPool1p26_pool26Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0172 : BasePool := (.node gPool1p26_pool26Part0164
    gPool1p26_pool26Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0173 : BasePool := (.leaf ⟨((3355, -3220, 1360), (620,
    -1307, -4624), (3440, 3376, -493)), 3, 6, 1,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0174 : BasePool := (.leaf ⟨((4685, -1088, 584), (1120,
    4709,
    -212), (-520, 340, 4805)), 3, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0175 : BasePool := (.node gPool1p26_pool26Part0173
    gPool1p26_pool26Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0176 : BasePool := (.leaf ⟨((-2995, 3640, -1120), (3080,
    1477, -3436), (-2240, -2836, -3227)), 3, 6, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0177 : BasePool := (.leaf ⟨((1885, 2156, -3908), (-2020,
    4195, 1340), (3980, 1108, 2531)), 3, 6, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0178 : BasePool := (.node gPool1p26_pool26Part0176
    gPool1p26_pool26Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0179 : BasePool := (.node gPool1p26_pool26Part0175
    gPool1p26_pool26Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0180 : BasePool := (.leaf ⟨((2245, -340, 4280), (-812,
    4709,
    800), (-4216, -1088, 2125)), 4, 1, 2,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0181 : BasePool := (.leaf ⟨((3451, 68, -3400), (-3260,
    1445,
    -3280), (968, 4624, 1075)), 4, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0182 : BasePool := (.node gPool1p26_pool26Part0180
    gPool1p26_pool26Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0183 : BasePool := (.leaf ⟨((2963, 1984, 3280), (3584,
    37,
    -3260), (-1360, 4420, -1445)), 4, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0184 : BasePool := (.leaf ⟨((-3635, -880, 3080), (-2992,
    -731, -3740), (1144, -4708, 5)), 4, 1, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0185 : BasePool := (.node gPool1p26_pool26Part0183
    gPool1p26_pool26Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0186 : BasePool := (.node gPool1p26_pool26Part0182
    gPool1p26_pool26Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0187 : BasePool := (.node gPool1p26_pool26Part0179
    gPool1p26_pool26Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0188 : BasePool := (.node gPool1p26_pool26Part0172
    gPool1p26_pool26Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0189 : BasePool := (.node gPool1p26_pool26Part0157
    gPool1p26_pool26Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0190 : BasePool := (.leaf ⟨((-4261, -1148, -2000), (2180,
    -635, -4280), (752,
    -4664, 1075)), 4, 1, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0191 : BasePool := (.leaf ⟨((2531, 1108, -3980), (1340,
    4195, 2020), (3908, -2156,
    1885)), 4, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0192 : BasePool := (.node gPool1p26_pool26Part0190
    gPool1p26_pool26Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0193 : BasePool := (.leaf ⟨((-1075, -2000, -4280), (752,
    4261, -2180), (4664,
    -1148, -635)), 4, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0194 : BasePool := (.leaf ⟨((1885, 620, -4420), (-4004,
    -1885, -1972), (-1972,
    4420, -221)), 4, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0195 : BasePool := (.node gPool1p26_pool26Part0193
    gPool1p26_pool26Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0196 : BasePool := (.node gPool1p26_pool26Part0192
    gPool1p26_pool26Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0197 : BasePool := (.leaf ⟨((-2989, -680, -3752), (2248,
    -4165,
    -1036), (-3080, -2380, 2885)), 4, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0198 : BasePool := (.leaf ⟨((4805, 520, 340), (-584,
    4685,
    1088),
    (-212, -1120, 4709)), 4, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0199 : BasePool := (.node gPool1p26_pool26Part0197
    gPool1p26_pool26Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0200 : BasePool := (.leaf ⟨((-2083, -2420, -3644),
    (-1060,
    4195,
    -2180), (4244, -140, -2333)), 4, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0201 : BasePool := (.leaf ⟨((2461, -2020, -3652), (-3148,
    1885,
    -3164), (2740, 3980, -355)), 4, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0202 : BasePool := (.node gPool1p26_pool26Part0200
    gPool1p26_pool26Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0203 : BasePool := (.node gPool1p26_pool26Part0199
    gPool1p26_pool26Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0204 : BasePool := (.node gPool1p26_pool26Part0196
    gPool1p26_pool26Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0205 : BasePool := (.leaf ⟨((1115, 1120,
    -4580), (256, 4685, 1208), (4708, -520, 1019)), 4, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0206 : BasePool := (.leaf ⟨((4333, 320, 2144),
    (-320, -4645, 1340), (2144, -1340, -4133)), 4, 2, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0207 : BasePool := (.node gPool1p26_pool26Part0205
    gPool1p26_pool26Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0208 : BasePool := (.leaf ⟨((-389, -3160,
    -3652), (2552, -3245, 2536), (-4100, -1720, 1925)), 4, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0209 : BasePool := (.leaf ⟨((2629, 2420,
    3272), (-1972, 4165, -1496), (-3560, -520, 3245)), 4, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0210 : BasePool := (.node gPool1p26_pool26Part0208
    gPool1p26_pool26Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0211 : BasePool := (.node gPool1p26_pool26Part0207
    gPool1p26_pool26Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0212 : BasePool := (.leaf ⟨((-595, -680, -4760), (4024,
    2555, -868), (2632, -4060, 251)), 4, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0213 : BasePool := (.leaf ⟨((4061,
    700, 2548), (-2548, 2275, 3436), (-700, -4220, 2275)), 4, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0214 : BasePool := (.node gPool1p26_pool26Part0212
    gPool1p26_pool26Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0215 : BasePool := (.leaf ⟨((-2669,
    2720, -2992), (-3808, -485, 2956), (1360, 3980, 2405)), 4, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0216 : BasePool := (.leaf ⟨((157, 3740,
    -3076), (-3860, 1955, 2180), (2924, 2380, 3043)), 4, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0217 : BasePool := (.node gPool1p26_pool26Part0215
    gPool1p26_pool26Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0218 : BasePool := (.node gPool1p26_pool26Part0214
    gPool1p26_pool26Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0219 : BasePool := (.node gPool1p26_pool26Part0211
    gPool1p26_pool26Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0220 : BasePool := (.node gPool1p26_pool26Part0204
    gPool1p26_pool26Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0221 : BasePool := (.leaf ⟨((2467, -340, -4156), (3740,
    -1955, 2380), (-1844, -4420, -733)), 4, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0222 : BasePool := (.leaf ⟨((-901, 3400, -3332), (4232,
    2125, 1024), (2180, -2720, -3365)), 4, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0223 : BasePool := (.node gPool1p26_pool26Part0221
    gPool1p26_pool26Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0224 : BasePool := (.leaf ⟨((-2363, -340, -4216), (620,
    -4805, 40), (-4184, -520, 2387)), 4, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0225 : BasePool := (.leaf ⟨((1955, 2380, -3740), (1564,
    -4195, -1852), (-4148, -460, -2461)), 4, 3, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0226 : BasePool := (.node gPool1p26_pool26Part0224
    gPool1p26_pool26Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0227 : BasePool := (.node gPool1p26_pool26Part0223
    gPool1p26_pool26Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0228 : BasePool := (.leaf ⟨((3293, -2924, 2020), (-3524,
    -3043, 1340), (460, -2380, -4195)), 4, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0229 : BasePool := (.leaf ⟨((-2555, 3740, -1720), (-1892,
    731, 4400), (3656, 2992, 1075)), 4, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0230 : BasePool := (.node gPool1p26_pool26Part0228
    gPool1p26_pool26Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0231 : BasePool := (.leaf ⟨((-3131, -1192, 3500), (-200,
    -4525, -1720), (3692, -1256, 2875)), 4, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0232 : BasePool := (.leaf ⟨((3355, 1760, 3020), (1568,
    -4499, 880), (3124, 368, -3685)), 4, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0233 : BasePool := (.node gPool1p26_pool26Part0231
    gPool1p26_pool26Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0234 : BasePool := (.node gPool1p26_pool26Part0230
    gPool1p26_pool26Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0235 : BasePool := (.node gPool1p26_pool26Part0227
    gPool1p26_pool26Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0236 : BasePool := (.leaf ⟨((955, 2060, 4280), (-4748,
    539,
    800), (-136, -4352, 2125)), 4, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0237 : BasePool := (.leaf ⟨((1133, 1456, 4480), (-4144,
    -1883, 1660), (2240, -4220, 805)), 4, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0238 : BasePool := (.node gPool1p26_pool26Part0236
    gPool1p26_pool26Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0239 : BasePool := (.leaf ⟨((-2555, -1960, 3620), (-4088,
    1709, -1960), (-484, -4088, -2555)), 4, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0240 : BasePool := (.leaf ⟨((4165, -520, 2420), (-2312,
    -2509, 3440), (884, -4112, -2405)), 4, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0241 : BasePool := (.node gPool1p26_pool26Part0239
    gPool1p26_pool26Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0242 : BasePool := (.node gPool1p26_pool26Part0238
    gPool1p26_pool26Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0243 : BasePool := (.leaf ⟨((3805, 668, 2924), (-2060,
    -2851, 3332), (2180, -3860, -1955)), 4, 5,
    4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0244 : BasePool := (.leaf ⟨((-595, 4216, -2312), (4520,
    1285, 1180), (1640, -2012, -4091)), 4, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0245 : BasePool := (.node gPool1p26_pool26Part0243
    gPool1p26_pool26Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0246 : BasePool := (.leaf ⟨((-1115, -1852, -4336), (2620,
    3461, -2152), (3920, -2840, 205)), 4, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0247 : BasePool := (.leaf ⟨((2245, -3220, 2840), (3860,
    2917, 256), (-1880, 2144, 3917)), 4, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0248 : BasePool := (.node gPool1p26_pool26Part0246
    gPool1p26_pool26Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0249 : BasePool := (.node gPool1p26_pool26Part0245
    gPool1p26_pool26Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0250 : BasePool := (.node gPool1p26_pool26Part0242
    gPool1p26_pool26Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0251 : BasePool := (.node gPool1p26_pool26Part0235
    gPool1p26_pool26Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0252 : BasePool := (.node gPool1p26_pool26Part0220
    gPool1p26_pool26Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0253 : BasePool := (.node gPool1p26_pool26Part0189
    gPool1p26_pool26Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0254 : BasePool := (.node gPool1p26_pool26Part0126
    gPool1p26_pool26Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0255 : BasePool := (.leaf ⟨((845, 3112, 3616), (1640,
    3259,
    -3188), (-4480, 1780, -485)), 4, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0256 : BasePool := (.leaf ⟨((-1915, -1796, 4072), (1220,
    -4475,
    -1400), (4280, 472, 2221)), 4, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0257 : BasePool := (.node gPool1p26_pool26Part0255
    gPool1p26_pool26Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0258 : BasePool := (.leaf ⟨((2555, 1960, -3620), (-680,
    4403,
    1904), (4060, -496, 2597)), 4, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0259 : BasePool := (.leaf ⟨((-2125, -1088, 4216), (-4000,
    2341, -1412),
    (-1720, -4100, -1925)), 4, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0260 : BasePool := (.node gPool1p26_pool26Part0258
    gPool1p26_pool26Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0261 : BasePool := (.node gPool1p26_pool26Part0257
    gPool1p26_pool26Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0262 : BasePool := (.leaf ⟨((-2765, 3632, -1624), (3920,
    2149, -1868), (-680, -2380, -4165)), 4, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0263 : BasePool := (.leaf ⟨((-1445, -2116, 4112), (4420,
    635,
    1880), (-1360, 4312, 1741)), 4, 5, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0264 : BasePool := (.node gPool1p26_pool26Part0262
    gPool1p26_pool26Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0265 : BasePool := (.leaf ⟨((1445, -3428, -3104), (3740,
    2779, -1328), (2720, -2000, 3475)), 4, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0266 : BasePool := (.leaf ⟨((-955, 2188, 4216), (-2740,
    3259,
    -2312), (-3880, -2840, 595)), 4, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0267 : BasePool := (.node gPool1p26_pool26Part0265
    gPool1p26_pool26Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0268 : BasePool := (.node gPool1p26_pool26Part0264
    gPool1p26_pool26Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0269 : BasePool := (.node gPool1p26_pool26Part0261
    gPool1p26_pool26Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0270 : BasePool := (.leaf ⟨((1955, 2380,
    -3740), (-2180, -3043, -3076), (-3860, 2924, -157)), 4, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0271 : BasePool := (.leaf ⟨((-1115, 4448,
    -1564), (1120, 1811, 4352), (4580, 640, -1445)), 4, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0272 : BasePool := (.node gPool1p26_pool26Part0270
    gPool1p26_pool26Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0273 : BasePool := (.leaf ⟨((-355, -1676,
    -4532), (4580, -1565, 220), (-1540, -4268, 1699)), 4, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0274 : BasePool := (.leaf ⟨((-1715, -3424,
    -2968), (-4480, 805, 1660), (-680, 3332, -3451)), 4, 6, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0275 : BasePool := (.node gPool1p26_pool26Part0273
    gPool1p26_pool26Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0276 : BasePool := (.node gPool1p26_pool26Part0272
    gPool1p26_pool26Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0277 : BasePool := (.leaf ⟨((4525, -1192, 1256), (-200,
    3131, 3692), (-1720, -3500, 2875)), 4, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0278 : BasePool := (.leaf ⟨((-5,
    -220, -4840), (-3740, 3077, -136), (3080, 3736, -173)), 4, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0279 : BasePool := (.node gPool1p26_pool26Part0277
    gPool1p26_pool26Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0280 : BasePool := (.leaf ⟨((-1075,
    -752, -4664), (2000, 4261, -1148), (4280, -2180, -635)), 4, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0281 : BasePool := (.leaf ⟨((-485, 212,
    -4816), (-4820, 59, 488), (80, 4840, 205)), 4, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0282 : BasePool := (.node gPool1p26_pool26Part0280
    gPool1p26_pool26Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0283 : BasePool := (.node gPool1p26_pool26Part0279
    gPool1p26_pool26Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0284 : BasePool := (.node gPool1p26_pool26Part0276
    gPool1p26_pool26Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0285 : BasePool := (.node gPool1p26_pool26Part0269
    gPool1p26_pool26Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0286 : BasePool := (.leaf ⟨((955, 1544, -4492), (920,
    4435,
    1720), (4660, -1192, 581)), 4, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0287 : BasePool := (.leaf ⟨((2245, -724, 4232), (-3220,
    2875, 2200), (-2840, -3832, 851)), 4, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0288 : BasePool := (.node gPool1p26_pool26Part0286
    gPool1p26_pool26Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0289 : BasePool := (.leaf ⟨((-595, 4600, -1400), (680,
    1477,
    4564), (4760, 364, -827)), 4, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0290 : BasePool := (.leaf ⟨((-221,
    -340, -4828), (-4420, -1955, 340), (-1972, 4420, -221)), 4, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0291 : BasePool := (.node gPool1p26_pool26Part0289
    gPool1p26_pool26Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0292 : BasePool := (.node gPool1p26_pool26Part0288
    gPool1p26_pool26Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0293 : BasePool := (.leaf ⟨((-1615, -1558, -4294), (3230,
    2831, -2242), (3230, -3610, 95)), 1, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0294 : BasePool := (.leaf ⟨((-703, 646, 4750), (3154,
    -3553,
    950), (3610, 3230, 95)), 4, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0295 : BasePool := (.node gPool1p26_pool26Part0293
    gPool1p26_pool26Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0296 : BasePool := (.leaf ⟨((-2831, -1558, -3610),
    (-3230,
    -1615, 3230), (-2242, 4294, -95)), 4, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0297 : BasePool := (.leaf ⟨((595, -680, 4760), (-3880,
    2765,
    880), (-2840, -3920, -205)), 2, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0298 : BasePool := (.node gPool1p26_pool26Part0296
    gPool1p26_pool26Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0299 : BasePool := (.node gPool1p26_pool26Part0295
    gPool1p26_pool26Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0300 : BasePool := (.node gPool1p26_pool26Part0292
    gPool1p26_pool26Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0301 : BasePool := (.leaf ⟨((-703, -3610, -3154), (-4750,
    95, 950), (-646, 3230, -3553)), 1, 2, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0302 : BasePool := (.leaf ⟨((3553, -2090, -2546), (-3230,
    -2945, -2090), (-646, 3230, -3553)), 1, 2, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0303 : BasePool := (.node gPool1p26_pool26Part0301
    gPool1p26_pool26Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0304 : BasePool := (.leaf ⟨((1955, 3740, 2380), (-2924,
    3043, -2380), (-3332, -476, 3485)), 2, 1, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0305 : BasePool := (.leaf ⟨((2075, -1780, -4000), (-2900,
    -3875, 220), (-3280, 2300, -2725)), 1, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0306 : BasePool := (.node gPool1p26_pool26Part0304
    gPool1p26_pool26Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0307 : BasePool := (.node gPool1p26_pool26Part0303
    gPool1p26_pool26Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0308 : BasePool := (.leaf ⟨((2875, -2200, 3220), (-1720,
    2875, 3500), (-3500, -3220, 925)), 3, 0,
    7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0309 : BasePool := (.leaf ⟨((3663, -366, -3150), (810,
    -4545, 1470), (-3066, -1638, -3375)), 0, 1, 11,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0310 : BasePool := (.node gPool1p26_pool26Part0308
    gPool1p26_pool26Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0311 : BasePool := (.leaf ⟨((3951, -282, 2790), (2718,
    -801,
    -3930), (690, 4770, -495)), 0, 1, 11,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0312 : BasePool := (.leaf ⟨((2175, 738, 4266), (-1530,
    -4335, 1530), (4050, -2034, -1713)), 0, 6, 9,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0313 : BasePool := (.node gPool1p26_pool26Part0311
    gPool1p26_pool26Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0314 : BasePool := (.node gPool1p26_pool26Part0310
    gPool1p26_pool26Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0315 : BasePool := (.node gPool1p26_pool26Part0307
    gPool1p26_pool26Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0316 : BasePool := (.node gPool1p26_pool26Part0300
    gPool1p26_pool26Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0317 : BasePool := (.node gPool1p26_pool26Part0285
    gPool1p26_pool26Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0318 : BasePool := (.leaf ⟨((-3805, -2060, -2180),
    (-2740,
    955,
    3880), (-1220, 4280, -1915)), 4, 0, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0319 : BasePool := (.leaf ⟨((-3519, -2142, -2550),
    (-2742,
    3969,
    450), (1890, 1770, -4095)), 0, 1, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0320 : BasePool := (.node gPool1p26_pool26Part0318
    gPool1p26_pool26Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0321 : BasePool := (.leaf ⟨((-63, -1134, -4710), (-4170,
    -2385,
    630), (-2466, 4062, -945)), 0, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0322 : BasePool := (.leaf ⟨((-3825, 1530, 2550), (1902,
    -1935, 4014),
    (2286, 4170, 927)), 0, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0323 : BasePool := (.node gPool1p26_pool26Part0321
    gPool1p26_pool26Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0324 : BasePool := (.node gPool1p26_pool26Part0320
    gPool1p26_pool26Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0325 : BasePool := (.leaf ⟨((-1377, -3714, 2790), (-1530,
    -2385, -3930), (4386, -1998, -495)), 0, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0326 : BasePool := (.leaf ⟨((-4095, 1146, -2322), (-1890,
    1647, 4146), (1770, 4410, -945)), 0, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0327 : BasePool := (.node gPool1p26_pool26Part0325
    gPool1p26_pool26Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0328 : BasePool := (.leaf ⟨((255, -1530, 4590), (4770,
    849, 18), (-810, 4518, 1551)), 0, 6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0329 : BasePool := (.leaf ⟨((2555, 2840, -2980), (1960,
    2245, 3820),
    (3620, -3220, 35)), 1, 0, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0330 : BasePool := (.node gPool1p26_pool26Part0328
    gPool1p26_pool26Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0331 : BasePool := (.node gPool1p26_pool26Part0327
    gPool1p26_pool26Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0332 : BasePool := (.node gPool1p26_pool26Part0324
    gPool1p26_pool26Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0333 : BasePool := (.leaf ⟨((595, -2840, -3880), (4760,
    -205, 880), (-680, -3920, 2765)), 2, 0, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0334 : BasePool := (.leaf ⟨((849, 3582, 3150), (1818,
    -3201,
    3150), (4410, 630, -1905)), 0, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0335 : BasePool := (.node gPool1p26_pool26Part0333
    gPool1p26_pool26Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0336 : BasePool := (.leaf ⟨((-81, -2658, -4050), (4842,
    81,
    -150), (150, -4050, 2655)), 0, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0337 : BasePool := (.leaf ⟨((3519, 2742, -1890), (2142,
    -3969, -1770),
    (-2550, 450, -4095)), 0, 1, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0338 : BasePool := (.node gPool1p26_pool26Part0336
    gPool1p26_pool26Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0339 : BasePool := (.node gPool1p26_pool26Part0335
    gPool1p26_pool26Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0340 : BasePool := (.leaf ⟨((-1647, 3630, 2754), (-4554,
    -1215, -1122), (-150, -2970, 3825)), 0, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0341 : BasePool := (.leaf ⟨((-1071, -2550, -3978),
    (-3150,
    -2655, 2550), (-3522, 3150, -1071)), 0, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0342 : BasePool := (.node gPool1p26_pool26Part0340
    gPool1p26_pool26Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0343 : BasePool := (.leaf ⟨((-1071, 2550, 3978), (3150,
    -2655, 2550), (3522, 3150, -1071)), 0, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0344 : BasePool := (.leaf ⟨((-1647, -3630, -2754), (4554,
    -1215,
    -1122), (150, -2970, 3825)), 0, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0345 : BasePool := (.node gPool1p26_pool26Part0343
    gPool1p26_pool26Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0346 : BasePool := (.node gPool1p26_pool26Part0342
    gPool1p26_pool26Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0347 : BasePool := (.node gPool1p26_pool26Part0339
    gPool1p26_pool26Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0348 : BasePool := (.node gPool1p26_pool26Part0332
    gPool1p26_pool26Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0349 : BasePool := (.leaf ⟨((849,
    -3582, -3150), (-1818, -3201, 3150), (-4410, 630, -1905)), 0, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0350 : BasePool := (.leaf ⟨((-1647,
    -4554, -150), (3630, -1215, -2970), (2754, -1122, 3825)), 0, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0351 : BasePool := (.node gPool1p26_pool26Part0349
    gPool1p26_pool26Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0352 : BasePool := (.leaf ⟨((-947, -3896, -2720), (-2296,
    -2053, 3740), (-4160, 2020, -1445)), 1, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0353 : BasePool := (.leaf ⟨((-635, -1880, 4420), (4312,
    1741, 1360), (-2116, 4112, 1445)), 1, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0354 : BasePool := (.node gPool1p26_pool26Part0352
    gPool1p26_pool26Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0355 : BasePool := (.node gPool1p26_pool26Part0351
    gPool1p26_pool26Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0356 : BasePool := (.leaf ⟨((-605, -3740, -3020), (3988,
    1309, -2420), (2684, -2788, 2915)), 1, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0357 : BasePool := (.leaf ⟨((-3859, 1088, 2720), (2240,
    3995, 1580), (-1888, 2516, -3685)), 1, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0358 : BasePool := (.node gPool1p26_pool26Part0356
    gPool1p26_pool26Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0359 : BasePool := (.leaf ⟨((2629, 1972, -3560), (2420,
    -4165, -520), (-3272, -1496, -3245)), 1, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0360 : BasePool := (.leaf ⟨((-2915, -2420, -3020), (2788,
    1309, -3740), (2684, -3988, 605)), 1, 1, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0361 : BasePool := (.node gPool1p26_pool26Part0359
    gPool1p26_pool26Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0362 : BasePool := (.node gPool1p26_pool26Part0358
    gPool1p26_pool26Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0363 : BasePool := (.node gPool1p26_pool26Part0355
    gPool1p26_pool26Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0364 : BasePool := (.leaf ⟨((-2125, 800, 4280), (1088,
    4709,
    -340), (-4216, 812, -2245)), 1, 1, 17,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0365 : BasePool := (.leaf ⟨((-1075, 2000, 4280), (-752,
    4261, -2180), (-4664, -1148, -635)), 1, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0366 : BasePool := (.node gPool1p26_pool26Part0364
    gPool1p26_pool26Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0367 : BasePool := (.leaf ⟨((-179, -128, 4840), (-4000,
    -2725, -220), (2728, -4004, -5)), 1, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0368 : BasePool := (.leaf ⟨((2245, 3820, 1960), (-340,
    2363,
    -4216), (-4280, 1816, 1363)), 1, 5, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0369 : BasePool := (.node gPool1p26_pool26Part0367
    gPool1p26_pool26Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0370 : BasePool := (.node gPool1p26_pool26Part0366
    gPool1p26_pool26Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0371 : BasePool := (.leaf ⟨((-1115, 1852, 4336), (-2620,
    3461, -2152), (-3920, -2840, 205)), 1, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0372 : BasePool := (.leaf ⟨((-595, -4216, 2312), (-4520,
    1285, 1180), (-1640, -2012, -4091)), 1, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0373 : BasePool := (.node gPool1p26_pool26Part0371
    gPool1p26_pool26Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0374 : BasePool := (.leaf ⟨((-2765, -3632, 1624), (-3920,
    2149, -1868), (680, -2380, -4165)), 1, 5, 11,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0375 : BasePool := (.leaf ⟨((2845, 1300, 3700), (-1180,
    4643, -724), (-3740, -476, 3043)), 1, 6, 16,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0376 : BasePool := (.node gPool1p26_pool26Part0374
    gPool1p26_pool26Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0377 : BasePool := (.node gPool1p26_pool26Part0373
    gPool1p26_pool26Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0378 : BasePool := (.node gPool1p26_pool26Part0370
    gPool1p26_pool26Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0379 : BasePool := (.node gPool1p26_pool26Part0363
    gPool1p26_pool26Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0380 : BasePool := (.node gPool1p26_pool26Part0348
    gPool1p26_pool26Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0381 : BasePool := (.node gPool1p26_pool26Part0317
    gPool1p26_pool26Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0382 : BasePool := (.leaf ⟨((925, -3500, -3220), (-868,
    3101,
    -3620), (4676, 1268, -35)), 2, 1, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0383 : BasePool := (.leaf ⟨((2245, -2840, -3220), (-4232,
    -851,
    -2200), (724, 3832, -2875)), 2, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0384 : BasePool := (.node gPool1p26_pool26Part0382
    gPool1p26_pool26Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0385 : BasePool := (.leaf ⟨((1157, 3560, 3076), (520,
    -3245,
    3560), (4676, -520, -1157)), 2, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0386 : BasePool := (.leaf ⟨((2125, 1720, -4000), (-136,
    4475, 1852),
    (4352, -700, 2011)), 2, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0387 : BasePool := (.node gPool1p26_pool26Part0385
    gPool1p26_pool26Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0388 : BasePool := (.node gPool1p26_pool26Part0384
    gPool1p26_pool26Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0389 : BasePool := (.leaf ⟨((-2531, 1108, 3980), (-1340,
    4195, -2020), (-3908, -2156, -1885)), 2, 4, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0390 : BasePool := (.leaf ⟨((2125, 4000, -1720), (-4352,
    2011, -700), (136, 1852, 4475)), 2, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0391 : BasePool := (.node gPool1p26_pool26Part0389
    gPool1p26_pool26Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0392 : BasePool := (.leaf ⟨((955, -1544, -4492), (-920,
    4435, -1720), (4660, 1192, 581)), 2, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0393 : BasePool := (.leaf ⟨((-605, -4580, 1460), (-3020,
    1507,
    3476), (-3740, -476, -3043)), 2, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0394 : BasePool := (.node gPool1p26_pool26Part0392
    gPool1p26_pool26Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0395 : BasePool := (.node gPool1p26_pool26Part0391
    gPool1p26_pool26Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0396 : BasePool := (.node gPool1p26_pool26Part0388
    gPool1p26_pool26Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0397 : BasePool := (.leaf ⟨((-2915, -1796,
    3428), (2420, -4195, -140), (3020, 1628, 3421)), 2, 6, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0398 : BasePool := (.leaf ⟨((-2125, 1088, 4216),
    (4000, 2341, 1412), (-1720, 4100, -1925)), 2, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0399 : BasePool := (.node gPool1p26_pool26Part0397
    gPool1p26_pool26Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0400 : BasePool := (.leaf ⟨((-4165, 884,
    -2312), (1780, -2075, -4000), (-1720, -4288, 1459)), 2, 6, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0401 : BasePool := (.leaf ⟨((3589, 1052,
    -3080), (-2020, 4315, -880), (2552, 1936, 3635)), 3, 1, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0402 : BasePool := (.node gPool1p26_pool26Part0400
    gPool1p26_pool26Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0403 : BasePool := (.node gPool1p26_pool26Part0399
    gPool1p26_pool26Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0404 : BasePool := (.leaf ⟨((-605, 1460, -4580), (-1852,
    4189, 1580), (4436, 1948, 35)), 3, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0405 : BasePool := (.leaf ⟨((-3077,
    -136, -3740), (2264, -3923, -1720), (-2980, -2840, 2555)), 3, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0406 : BasePool := (.node gPool1p26_pool26Part0404
    gPool1p26_pool26Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0407 : BasePool := (.leaf ⟨((2363, 2284, 3560), (2516,
    -4037, 920), (3400, 1400, -3155)), 3, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0408 : BasePool := (.leaf ⟨((-1565,
    -220, -4580), (-2804, 3875, 772), (3628, 2900, -1379)), 3, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0409 : BasePool := (.node gPool1p26_pool26Part0407
    gPool1p26_pool26Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0410 : BasePool := (.node gPool1p26_pool26Part0406
    gPool1p26_pool26Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0411 : BasePool := (.node gPool1p26_pool26Part0403
    gPool1p26_pool26Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0412 : BasePool := (.node gPool1p26_pool26Part0396
    gPool1p26_pool26Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0413 : BasePool := (.leaf ⟨((-1885, 2020, 3980), (-2156,
    -4195, 1108), (3908, -1340, 2531)), 3, 3,
    15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0414 : BasePool := (.leaf ⟨((485, -80, 4820), (-1552,
    -4589,
    80), (4564, -1552, -485)), 3, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0415 : BasePool := (.node gPool1p26_pool26Part0413
    gPool1p26_pool26Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0416 : BasePool := (.leaf ⟨((-355, 4828, -196), (340,
    221,
    4828), (4820, 340, -355)), 3, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0417 : BasePool := (.leaf ⟨((-2275, -3092, -2956), (4100,
    -2531, -508), (-1220, -2740, 3805)), 3, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0418 : BasePool := (.node gPool1p26_pool26Part0416
    gPool1p26_pool26Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0419 : BasePool := (.node gPool1p26_pool26Part0415
    gPool1p26_pool26Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0420 : BasePool := (.leaf ⟨((-1715, -3424, 2968), (-4480,
    805, -1660), (680, -3332, -3451)), 3, 5, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0421 : BasePool := (.leaf ⟨((-4435, -1544, -1192), (-920,
    -955, 4660), (-1720, 4492, 581)), 3, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0422 : BasePool := (.node gPool1p26_pool26Part0420
    gPool1p26_pool26Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0423 : BasePool := (.leaf ⟨((-2915, -964, 3748), (3820,
    35,
    2980), (-620, 4748, 739)), 3, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0424 : BasePool := (.leaf ⟨((3475, -976, 3232), (3280,
    2075,
    -2900), (-800, 4268, 2149)), 3, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0425 : BasePool := (.node gPool1p26_pool26Part0423
    gPool1p26_pool26Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0426 : BasePool := (.node gPool1p26_pool26Part0422
    gPool1p26_pool26Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0427 : BasePool := (.node gPool1p26_pool26Part0419
    gPool1p26_pool26Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0428 : BasePool := (.leaf ⟨((4165, 392, -2444), (680,
    -4781,
    392), (-2380, -680, -4165)), 3, 5, 18,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0429 : BasePool := (.leaf ⟨((2125, -136, -4352), (4280,
    955,
    2060), (800, -4748, 539)), 3, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0430 : BasePool := (.node gPool1p26_pool26Part0428
    gPool1p26_pool26Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0431 : BasePool := (.leaf ⟨((-2395, -3920, -1540), (3920,
    -1427, -2464), (1540, -2464, 3877)), 3, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0432 : BasePool := (.leaf ⟨((-485, -4816, -212), (80,
    205,
    -4840), (4820, -488, 59)), 3, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0433 : BasePool := (.node gPool1p26_pool26Part0431
    gPool1p26_pool26Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0434 : BasePool := (.node gPool1p26_pool26Part0430
    gPool1p26_pool26Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0435 : BasePool := (.leaf ⟨((-4475, -700, -1720), (-388,
    4741, -920), (1816, -712, -4435)), 4, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0436 : BasePool := (.leaf ⟨((-667, -3056, 3700), (-4144,
    -1517, -2000), (2420, -3440, -2405)), 4, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0437 : BasePool := (.node gPool1p26_pool26Part0435
    gPool1p26_pool26Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0438 : BasePool := (.leaf ⟨((1459, -4000, 2312), (4288,
    2075, 884), (-1720, 1780, 4165)), 4, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0439 : BasePool := (.leaf ⟨((35, 3220, -3620), (4676,
    925,
    868), (1268, -3500, -3101)), 4, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0440 : BasePool := (.node gPool1p26_pool26Part0438
    gPool1p26_pool26Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0441 : BasePool := (.node gPool1p26_pool26Part0437
    gPool1p26_pool26Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0442 : BasePool := (.node gPool1p26_pool26Part0434
    gPool1p26_pool26Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0443 : BasePool := (.node gPool1p26_pool26Part0427
    gPool1p26_pool26Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0444 : BasePool := (.node gPool1p26_pool26Part0412
    gPool1p26_pool26Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0445 : BasePool := (.leaf ⟨((-3875, -2188, 1916), (2300,
    -4259, -212), (1780,
    740, 4445)), 4, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0446 : BasePool := (.leaf ⟨((-3875, 44, -2908), (-220,
    -4835, 220), (-2900, 308,
    3869)), 4, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0447 : BasePool := (.node gPool1p26_pool26Part0445
    gPool1p26_pool26Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0448 : BasePool := (.leaf ⟨((-1915, -584, -4412), (4280,
    1075, -2000), (1220,
    -4688, 91)), 4, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0449 : BasePool := (.leaf ⟨((-1075, 2992, -3656), (4400,
    -731, -1892), (-1720, -3740,
    -2555)), 4, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0450 : BasePool := (.node gPool1p26_pool26Part0448
    gPool1p26_pool26Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0451 : BasePool := (.node gPool1p26_pool26Part0447
    gPool1p26_pool26Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0452 : BasePool := (.leaf ⟨((1615, -3230, 3230), (4370,
    95,
    -2090), (1330,
    3610, 2945)), 2, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0453 : BasePool := (.leaf ⟨((-285, -4788, 684), (3420,
    285,
    3420), (-3420, 684,
    3363)), 0, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0454 : BasePool := (.node gPool1p26_pool26Part0452
    gPool1p26_pool26Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0455 : BasePool := (.leaf ⟨((-95, -3230, 3610), (4294,
    1615,
    1558), (-2242, 3230,
    2831)), 1, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0456 : BasePool := (.leaf ⟨((3743, -2774, -1330), (2926,
    3857, 190), (950, -950, 4655)), 3,
    4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0457 : BasePool := (.node gPool1p26_pool26Part0455
    gPool1p26_pool26Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0458 : BasePool := (.node gPool1p26_pool26Part0454
    gPool1p26_pool26Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0459 : BasePool := (.node gPool1p26_pool26Part0451
    gPool1p26_pool26Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0460 : BasePool := (.leaf ⟨((1715, 320, -4520), (-4480,
    845,
    -1640), (680,
    4760, 595)), 2, 0, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0461 : BasePool := (.leaf ⟨((4795, 460, 520), (-460,
    -613,
    4784), (520, -4784,
    -563)), 1, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0462 : BasePool := (.node gPool1p26_pool26Part0460
    gPool1p26_pool26Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0463 : BasePool := (.leaf ⟨((3155, 3160, 1880), (2872,
    -571,
    -3860), (-2296, 3628,
    -2245)), 3, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0464 : BasePool := (.leaf ⟨((1571, 172, 4580), (4540,
    605,
    -1580), (-628, 4804, 35)), 3, 4,
    9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0465 : BasePool := (.node gPool1p26_pool26Part0463
    gPool1p26_pool26Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0466 : BasePool := (.node gPool1p26_pool26Part0462
    gPool1p26_pool26Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0467 : BasePool := (.leaf ⟨((-3995, 2516, -1088), (-980,
    485, 4720), (2560, 4112, 109)),
    3, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0468 : BasePool := (.leaf ⟨((2363, -3400, 2516), (4216,
    2125, -1088), (-340, 2720, 3995)), 1, 3, 0,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0469 : BasePool := (.node gPool1p26_pool26Part0467
    gPool1p26_pool26Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0470 : BasePool := (.leaf ⟨((-2125, -3400, -2720), (136,
    -3077, 3740), (-4352, 1564, 1445)), 2, 1,
    0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0471 : BasePool := (.leaf ⟨((-3995, -1460, -2320), (-340,
    -3805, 2980), (-2720, 2620, 3035)), 2, 0, 17,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0472 : BasePool := (.node gPool1p26_pool26Part0470
    gPool1p26_pool26Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0473 : BasePool := (.node gPool1p26_pool26Part0469
    gPool1p26_pool26Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0474 : BasePool := (.node gPool1p26_pool26Part0466
    gPool1p26_pool26Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0475 : BasePool := (.node gPool1p26_pool26Part0459
    gPool1p26_pool26Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0476 : BasePool := (.leaf ⟨((-1445, 2720, -3740), (4352,
    2125, -136), (1564,
    -3400, -3077)), 3, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0477 : BasePool := (.leaf ⟨((-1071, -378, 4710), (1122,
    4671, 630), (-4590, 1230,
    -945)), 0, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0478 : BasePool := (.node gPool1p26_pool26Part0476
    gPool1p26_pool26Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0479 : BasePool := (.leaf ⟨((4429, 1960, -128), (-872,
    2245,
    4204), (1760, -3820,
    2405)), 1, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0480 : BasePool := (.leaf ⟨((-4147, 2504, -80), (2104,
    3397,
    -2740), (-1360, -2380,
    -3995)), 2, 1, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0481 : BasePool := (.node gPool1p26_pool26Part0479
    gPool1p26_pool26Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0482 : BasePool := (.node gPool1p26_pool26Part0478
    gPool1p26_pool26Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0483 : BasePool := (.leaf ⟨((-485, 4816, 212), (-80, 205,
    -4840), (-4820,
    -488, 59)), 2, 6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0484 : BasePool := (.leaf ⟨((5, 220, -4840), (-4004,
    -2725,
    -128), (-2728, 4000, 179)),
    3, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0485 : BasePool := (.node gPool1p26_pool26Part0483
    gPool1p26_pool26Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0486 : BasePool := (.leaf ⟨((4795, -520, 460), (-520,
    -563,
    4784), (-460, -4784, -613)), 3,
    6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0487 : BasePool := (.leaf ⟨((-95, 3610, 3230), (-2090,
    -2945, 3230), (4370, -1330, 1615)), 2, 0, 1,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0488 : BasePool := (.node gPool1p26_pool26Part0486
    gPool1p26_pool26Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0489 : BasePool := (.node gPool1p26_pool26Part0485
    gPool1p26_pool26Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0490 : BasePool := (.node gPool1p26_pool26Part0482
    gPool1p26_pool26Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0491 : BasePool := (.leaf ⟨((-703, -646, -4750), (-3154,
    -3553, 950), (-3610, 3230,
    95)), 1, 4, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0492 : BasePool := (.leaf ⟨((-1503, 4554, 690), (-690,
    495,
    -4770), (-4554, -1578, 495)), 0,
    4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0493 : BasePool := (.node gPool1p26_pool26Part0491
    gPool1p26_pool26Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0494 : BasePool := (.leaf ⟨((-495, -1578, -4554), (-4770,
    -495, 690), (-690, 4554, -1503)), 0,
    5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0495 : BasePool := (.leaf ⟨((4545, -810, -1470), (-1470,
    -3969, -2358), (-810, 2658, -3969)), 0, 6,
    11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0496 : BasePool := (.node gPool1p26_pool26Part0494
    gPool1p26_pool26Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0497 : BasePool := (.node gPool1p26_pool26Part0493
    gPool1p26_pool26Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0498 : BasePool := (.leaf ⟨((4061, -700, -2548), (2548,
    2275, 3436), (700, -4220,
    2275)), 1, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0499 : BasePool := (.leaf ⟨((4525, 1192, -1256), (200,
    3131,
    3692), (1720, -3500, 2875)),
    1, 6, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0500 : BasePool := (.node gPool1p26_pool26Part0498
    gPool1p26_pool26Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0501 : BasePool := (.leaf ⟨((-1925, -1720, 4100), (-2536,
    -3245, -2552), (3652, -3160,
    389)), 4, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0502 : BasePool := (.leaf ⟨((2245, -3820, -1960), (340,
    2363, -4216), (4280, 1816, 1363)),
    4, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0503 : BasePool := (.node gPool1p26_pool26Part0501
    gPool1p26_pool26Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0504 : BasePool := (.node gPool1p26_pool26Part0500
    gPool1p26_pool26Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0505 : BasePool := (.node gPool1p26_pool26Part0497
    gPool1p26_pool26Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0506 : BasePool := (.node gPool1p26_pool26Part0490
    gPool1p26_pool26Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0507 : BasePool := (.node gPool1p26_pool26Part0475
    gPool1p26_pool26Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0508 : BasePool := (.node gPool1p26_pool26Part0444
    gPool1p26_pool26Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0509 : BasePool := (.node gPool1p26_pool26Part0381
    gPool1p26_pool26Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p26_pool26Part0510 : BasePool := (.node gPool1p26_pool26Part0254
    gPool1p26_pool26Part0509)

/-- Generated certificate root. -/
noncomputable def pool26 : BasePool := gPool1p26_pool26Part0510

theorem pool26_ok : poolValid 17 19 dirs17 dirs19 pool26 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
