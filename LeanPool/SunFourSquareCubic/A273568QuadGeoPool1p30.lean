/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p30 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool30` for the quad geo pool1p30 case. -/
noncomputable abbrev gPool1p30_pool30_part_0000 : BasePool := (.leaf ⟨((275, 2720, -4000), (-4000,
    -2125, -1720), (-2720, 3400, 2125)), 1, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0001 : BasePool := (.leaf ⟨((1115, 1120, -4580), (-3920,
    -2395,
    -1540), (-2620, 4060, 355)), 4, 0, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0002 : BasePool := (.node gPool1p30_pool30_part_0000
    gPool1p30_pool30_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0003 : BasePool := (.leaf ⟨((1473, 2214, 4050), (-4590,
    255,
    1530), (486, -4302, 2175)), 0, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0004 : BasePool := (.leaf ⟨((1551, 810, 4518), (-4590,
    255,
    1530), (18,
    -4770, 849)), 0, 2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0005 : BasePool := (.node gPool1p30_pool30_part_0003
    gPool1p30_pool30_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0006 : BasePool := (.node gPool1p30_pool30_part_0002
    gPool1p30_pool30_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0007 : BasePool := (.leaf ⟨((609, -2070, 4338), (1170,
    4305,
    1890),
    (-4662, 810, 1041)), 0, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0008 : BasePool := (.leaf ⟨((3969, 450, -2742), (1770,
    -4095, 1890), (-2142,
    -2550, -3519)), 0, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0009 : BasePool := (.node gPool1p30_pool30_part_0007
    gPool1p30_pool30_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0010 : BasePool := (.leaf ⟨((3475, 800, -3280), (-2720,
    -2125, -3400),
    (-2000, 4280, -1075)), 4, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0011 : BasePool := (.leaf ⟨((609, 2070, -4338), (-1170,
    4305, 1890), (4662,
    810, 1041)), 0, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0012 : BasePool := (.node gPool1p30_pool30_part_0010
    gPool1p30_pool30_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0013 : BasePool := (.node gPool1p30_pool30_part_0009
    gPool1p30_pool30_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0014 : BasePool := (.node gPool1p30_pool30_part_0006
    gPool1p30_pool30_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0015 : BasePool := (.leaf ⟨((763, 484, -4760), (-1316,
    -4613,
    -680), (-4600, 1400, -595)), 1, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0016 : BasePool := (.leaf ⟨((3181, 2608, 2560), (-1360,
    3995, -2380),
    (-3392, 844, 3355)), 1, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0017 : BasePool := (.node gPool1p30_pool30_part_0015
    gPool1p30_pool30_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0018 : BasePool := (.leaf ⟨((2333, 1244, -4060), (-3244,
    -2467,
    -2620), (-2740, 3980, -355)), 1, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0019 : BasePool := (.leaf ⟨((4301, 368, -2200), (1360,
    3355,
    3220),
    (1768, -3476, 2875)), 1, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0020 : BasePool := (.node gPool1p30_pool30_part_0018
    gPool1p30_pool30_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0021 : BasePool := (.node gPool1p30_pool30_part_0017
    gPool1p30_pool30_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0022 : BasePool := (.leaf ⟨((-2125, -4000, -1720), (1088,
    -2341, 4100), (-4216, 1412, 1925)), 1, 1, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0023 : BasePool := (.leaf ⟨((-3269, -1580, 3208), (1108,
    3685,
    2944), (-3400, 2720, -2125)), 1, 2, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0024 : BasePool := (.node gPool1p30_pool30_part_0022
    gPool1p30_pool30_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0025 : BasePool := (.leaf ⟨((-851, -2840, 3832), (4232,
    -2245,
    -724), (2200, 3220, 2875)), 1, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0026 : BasePool := (.leaf ⟨((-739, -2980, -3748), (4748,
    35,
    -964),
    (620, -3820, 2915)), 1, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0027 : BasePool := (.node gPool1p30_pool30_part_0025
    gPool1p30_pool30_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0028 : BasePool := (.node gPool1p30_pool30_part_0024
    gPool1p30_pool30_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0029 : BasePool := (.node gPool1p30_pool30_part_0021
    gPool1p30_pool30_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0030 : BasePool := (.node gPool1p30_pool30_part_0014
    gPool1p30_pool30_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0031 : BasePool := (.leaf ⟨((485, 80, 4820),
    (-4816, -205, 488), (212, -4840, 59)), 1, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0032 : BasePool := (.leaf ⟨((187, -2600, 4084), (-4760,
    -845, -320), (884, -4000, -2587)), 1, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0033 : BasePool := (.node gPool1p30_pool30_part_0031
    gPool1p30_pool30_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0034 : BasePool := (.leaf ⟨((-901, -4540, -1432), (-68,
    -1445, 4624), (-4760, 880, 205)), 1, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0035 : BasePool := (.leaf ⟨((3859, -320, -2912), (1088,
    -4315,
    1916), (-2720, -2180, -3365)), 1, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0036 : BasePool := (.node gPool1p30_pool30_part_0034
    gPool1p30_pool30_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0037 : BasePool := (.node gPool1p30_pool30_part_0033
    gPool1p30_pool30_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0038 : BasePool := (.leaf ⟨((-3365, 3376, 868),
    (-3280, -3475, 800), (1180, -32, 4699)), 1, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0039 : BasePool := (.leaf ⟨((2245, 2296, 3628), (1880,
    3155, -3160), (-3860, 2872, 571)), 1, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0040 : BasePool := (.node gPool1p30_pool30_part_0038
    gPool1p30_pool30_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0041 : BasePool := (.leaf ⟨((-4475, 136, 1852), (-1720,
    -2125, -4000), (700, -4352, 2011)), 1, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0042 : BasePool := (.leaf ⟨((-3365, 112, 3484), (-3280,
    -1741,
    -3112), (1180, -4520, 1285)), 1, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0043 : BasePool := (.node gPool1p30_pool30_part_0041
    gPool1p30_pool30_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0044 : BasePool := (.node gPool1p30_pool30_part_0040
    gPool1p30_pool30_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0045 : BasePool := (.node gPool1p30_pool30_part_0037
    gPool1p30_pool30_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0046 : BasePool := (.leaf ⟨((-1715, -3992,
    -2144), (4520, -1669, -508), (-320, -2180, 4315)), 1, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0047 : BasePool := (.leaf ⟨((-1445, -2720,
    -3740), (640, 3763, -2984), (4580, -1384, -763)), 1, 6, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0048 : BasePool := (.node gPool1p30_pool30_part_0046
    gPool1p30_pool30_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0049 : BasePool := (.leaf ⟨((-2651,
    -1568, 3740), (-4000, 275, -2720), (668, -4576, -1445)), 2, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0050 : BasePool := (.leaf ⟨((4195, 460,
    -2380), (-1852, -2461, -3740), (-1564, 4148, -1955)), 2, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0051 : BasePool := (.node gPool1p30_pool30_part_0049
    gPool1p30_pool30_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0052 : BasePool := (.node gPool1p30_pool30_part_0048
    gPool1p30_pool30_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0053 : BasePool := (.leaf ⟨((349, 4732, 980), (-3500,
    925,
    -3220), (-3332, -476, 3485)), 2, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0054 : BasePool := (.leaf ⟨((-1811,
    352, -4480), (-4000, 2075, 1780), (2048, 4364, -485)), 2, 1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0055 : BasePool := (.node gPool1p30_pool30_part_0053
    gPool1p30_pool30_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0056 : BasePool := (.leaf ⟨((-4771,
    -340, 772), (572, 1955, 4396), (-620, 4420, -1885)), 2, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0057 : BasePool := (.leaf ⟨((605, 1580, 4540),
    (-4804, 35, 628), (172, -4580, 1571)), 2, 2, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0058 : BasePool := (.node gPool1p30_pool30_part_0056
    gPool1p30_pool30_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0059 : BasePool := (.node gPool1p30_pool30_part_0055
    gPool1p30_pool30_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0060 : BasePool := (.node gPool1p30_pool30_part_0052
    gPool1p30_pool30_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0061 : BasePool := (.node gPool1p30_pool30_part_0045
    gPool1p30_pool30_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0062 : BasePool := (.node gPool1p30_pool30_part_0030
    gPool1p30_pool30_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0063 : BasePool := (.leaf ⟨((3043, -1340, 3524), (-2380,
    -4195, 460), (2924, -2020, -3293)), 2, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0064 : BasePool := (.leaf ⟨((-901, -3400, -3332), (-4232,
    2125, -1024), (2180, 2720, -3365)), 2, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0065 : BasePool := (.node gPool1p30_pool30_part_0063
    gPool1p30_pool30_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0066 : BasePool := (.leaf ⟨((-2747, 3700, 1496), (3980,
    2405, 1360), (296, 2000, -4403)), 2, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0067 : BasePool := (.leaf ⟨((4147, 2104, -1360), (-2504,
    3397, -2380), (-80, 2740, 3995)), 2, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0068 : BasePool := (.node gPool1p30_pool30_part_0066
    gPool1p30_pool30_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0069 : BasePool := (.node gPool1p30_pool30_part_0065
    gPool1p30_pool30_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0070 : BasePool := (.leaf ⟨((-2875, -2200, 3220), (3832,
    -851, 2840), (-724, 4232, 2245)), 2, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0071 : BasePool := (.leaf ⟨((-2669, 2992, 2720), (-3920,
    -1115, -2620), (-992, -3644, 3035)), 2, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0072 : BasePool := (.node gPool1p30_pool30_part_0070
    gPool1p30_pool30_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0073 : BasePool := (.leaf ⟨((-355, -340, -4820), (-1540,
    -4573, 436), (-4580, 1564, 227)), 2, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0074 : BasePool := (.leaf ⟨((-1565, 3628, 2804), (-4580,
    -1379, -772), (220, -2900, 3875)), 2, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0075 : BasePool := (.node gPool1p30_pool30_part_0073
    gPool1p30_pool30_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0076 : BasePool := (.node gPool1p30_pool30_part_0072
    gPool1p30_pool30_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0077 : BasePool := (.node gPool1p30_pool30_part_0069
    gPool1p30_pool30_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0078 : BasePool := (.leaf ⟨((-275, 4576, 1568), (2720,
    1445,
    -3740), (-4000, 668, -2651)), 2, 5,
    13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0079 : BasePool := (.leaf ⟨((-3995, 2320, 1460), (-1360,
    563, -4616), (-2380, -4216, 187)), 2, 5, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0080 : BasePool := (.node gPool1p30_pool30_part_0078
    gPool1p30_pool30_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0081 : BasePool := (.leaf ⟨((-1115, 2992, 3644), (-3920,
    -2669, 992), (2620, -2720, 3035)), 2, 6, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0082 : BasePool := (.leaf ⟨((605, 3740, -3020), (-1460,
    3043, 3476), (4580, 476, 1507)), 2, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0083 : BasePool := (.node gPool1p30_pool30_part_0081
    gPool1p30_pool30_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0084 : BasePool := (.node gPool1p30_pool30_part_0080
    gPool1p30_pool30_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0085 : BasePool := (.leaf ⟨((2075, 884, 4288), (-1780,
    -4165, 1720), (4000, -2312, -1459)), 2, 6,
    3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0086 : BasePool := (.leaf ⟨((-2555, 604, -4072), (2980,
    -3035, -2320), (-2840, -3728, 1229)), 2, 6, 7,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0087 : BasePool := (.node gPool1p30_pool30_part_0085
    gPool1p30_pool30_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0088 : BasePool := (.leaf ⟨((-845, 3112, -3616), (-1640,
    3259, 3188), (4480, 1780, 485)), 2, 6, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0089 : BasePool := (.leaf ⟨((4165, -2456, 308), (-680,
    -1715, -4480), (2380, 3808, -1819)), 2, 6, 18,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0090 : BasePool := (.node gPool1p30_pool30_part_0088
    gPool1p30_pool30_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0091 : BasePool := (.node gPool1p30_pool30_part_0087
    gPool1p30_pool30_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0092 : BasePool := (.node gPool1p30_pool30_part_0084
    gPool1p30_pool30_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0093 : BasePool := (.node gPool1p30_pool30_part_0077
    gPool1p30_pool30_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0094 : BasePool := (.leaf ⟨((-4573, 1036, 1220), (1564,
    3677, 2740), (-340,
    2980, -3805)), 3, 1, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0095 : BasePool := (.leaf ⟨((-2587, 4000, 884), (-320,
    845,
    -4760), (-4084, -2600,
    -187)), 3, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0096 : BasePool := (.node gPool1p30_pool30_part_0094
    gPool1p30_pool30_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0097 : BasePool := (.leaf ⟨((163, -4660, -1316), (-4540,
    -605, 1580), (-1684, 1180,
    -4387)), 3, 2, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0098 : BasePool := (.leaf ⟨((2917, -3220, -2144), (3860,
    2245, 1880), (-256, -2840, 3917)),
    3, 2, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0099 : BasePool := (.node gPool1p30_pool30_part_0097
    gPool1p30_pool30_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0100 : BasePool := (.node gPool1p30_pool30_part_0096
    gPool1p30_pool30_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0101 : BasePool := (.leaf ⟨((1885, 620, 4420), (-4004,
    -1885, 1972), (1972, -4420,
    -221)), 3, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0102 : BasePool := (.leaf ⟨((1709, 1960, 4088), (4088,
    -2555, -484), (1960, 3620, -2555)),
    3, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0103 : BasePool := (.node gPool1p30_pool30_part_0101
    gPool1p30_pool30_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0104 : BasePool := (.leaf ⟨((613, -460, -4784), (460,
    -4795,
    520), (-4784, -520, -563)),
    3, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0105 : BasePool := (.leaf ⟨((-187, -884, 4760), (4084,
    -2587, -320), (2600, 4000, 845)), 3, 4, 6,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0106 : BasePool := (.node gPool1p30_pool30_part_0104
    gPool1p30_pool30_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0107 : BasePool := (.node gPool1p30_pool30_part_0103
    gPool1p30_pool30_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0108 : BasePool := (.node gPool1p30_pool30_part_0100
    gPool1p30_pool30_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0109 : BasePool := (.leaf ⟨((3661, -2248, -2240), (-1400,
    1925, -4220), (2848, 3836,
    805)), 3, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0110 : BasePool := (.leaf ⟨((-163, 1684, -4540), (-1316,
    -4387, -1580), (-4660, 1180, 605)),
    3, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0111 : BasePool := (.node gPool1p30_pool30_part_0109
    gPool1p30_pool30_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0112 : BasePool := (.leaf ⟨((-901, -3332, -3400), (2300,
    2725, -3280), (4168, -2224,
    1075)), 3, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0113 : BasePool := (.leaf ⟨((35, 2716, -4012), (-2380,
    -3485, -2380), (-4220, 1988,
    1309)), 3, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0114 : BasePool := (.node gPool1p30_pool30_part_0112
    gPool1p30_pool30_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0115 : BasePool := (.node gPool1p30_pool30_part_0111
    gPool1p30_pool30_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0116 : BasePool := (.leaf ⟨((-2245, -812, -4216), (340,
    4709, -1088), (4280,
    -800, -2125)), 3, 5, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0117 : BasePool := (.leaf ⟨((-2555, 3740, 1720), (-2980,
    -3077, 2264), (2840, 136,
    3923)), 3, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0118 : BasePool := (.node gPool1p30_pool30_part_0116
    gPool1p30_pool30_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0119 : BasePool := (.leaf ⟨((-35, 1268, -4676), (3620,
    -3101, -868), (-3220, -3500,
    -925)), 3, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0120 : BasePool := (.leaf ⟨((-2395, -3332, 2576), (-1540,
    3451, 3032), (-3920, 680,
    -2765)), 3, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0121 : BasePool := (.node gPool1p30_pool30_part_0119
    gPool1p30_pool30_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0122 : BasePool := (.node gPool1p30_pool30_part_0118
    gPool1p30_pool30_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0123 : BasePool := (.node gPool1p30_pool30_part_0115
    gPool1p30_pool30_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0124 : BasePool := (.node gPool1p30_pool30_part_0108
    gPool1p30_pool30_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0125 : BasePool := (.node gPool1p30_pool30_part_0093
    gPool1p30_pool30_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0126 : BasePool := (.node gPool1p30_pool30_part_0062
    gPool1p30_pool30_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0127 : BasePool := (.leaf ⟨((-2125, -1088,
    -4216), (-800, 4709, -812), (4280, 340, -2245)), 3, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0128 : BasePool := (.leaf ⟨((-1115, -2992, -3644),
    (3920, -2669, 992), (-2620, -2720, 3035)), 3, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0129 : BasePool := (.node gPool1p30_pool30_part_0127
    gPool1p30_pool30_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0130 : BasePool := (.leaf ⟨((35, 2380, -4220),
    (4612, -1309, -700), (-1484, -4012, -2275)), 4, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0131 : BasePool := (.leaf ⟨((-1229, -4072, -2320),
    (2840, -2555, 2980), (-3728, -604, 3035)), 4, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0132 : BasePool := (.node gPool1p30_pool30_part_0130
    gPool1p30_pool30_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0133 : BasePool := (.node gPool1p30_pool30_part_0129
    gPool1p30_pool30_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0134 : BasePool := (.leaf ⟨((-3875, 2900,
    -220), (2908, 3869, -220), (44, -308, -4835)), 4, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0135 : BasePool := (.leaf ⟨((-2669, -2992, 2720),
    (1360, 2405, 3980), (-3808, 2956, -485)), 4, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0136 : BasePool := (.node gPool1p30_pool30_part_0134
    gPool1p30_pool30_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0137 : BasePool := (.leaf ⟨((1133, -2240, 4144),
    (-4480, 805, 1660), (-1456, -4220, -1883)), 4, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0138 : BasePool := (.leaf ⟨((-109, 2560, -4112),
    (-1088, 3995, 2516), (4720, 980, 485)), 4, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0139 : BasePool := (.node gPool1p30_pool30_part_0137
    gPool1p30_pool30_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0140 : BasePool := (.node gPool1p30_pool30_part_0136
    gPool1p30_pool30_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0141 : BasePool := (.node gPool1p30_pool30_part_0133
    gPool1p30_pool30_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0142 : BasePool := (.leaf ⟨((1565,
    220, -4580), (-2804, 3875, -772), (3628, 2900, 1379)), 4, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0143 : BasePool := (.leaf ⟨((187, 2600,
    -4084), (4760, -845, -320), (-884, -4000, -2587)), 4, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0144 : BasePool := (.node gPool1p30_pool30_part_0142
    gPool1p30_pool30_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0145 : BasePool := (.leaf ⟨((3293, 1780,
    3076), (-740, 4445, -1780), (-3476, 740, 3293)), 4, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0146 : BasePool := (.leaf ⟨((2245, -340, 4280),
    (3820, 2363, -1816), (-1960, 4216, 1363)), 4, 5, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0147 : BasePool := (.node gPool1p30_pool30_part_0145
    gPool1p30_pool30_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0148 : BasePool := (.node gPool1p30_pool30_part_0144
    gPool1p30_pool30_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0149 : BasePool := (.leaf ⟨((-3155, 920,
    3560), (-1400, 4037, -2284), (-3400, -2516, -2363)), 4, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0150 : BasePool := (.leaf ⟨((1955, -3860,
    -2180), (-3740, -157, -3076), (2380, 2924, -3043)), 4, 5, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0151 : BasePool := (.node gPool1p30_pool30_part_0149
    gPool1p30_pool30_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0152 : BasePool := (.leaf ⟨((-35,
    1268, 4676), (3620, -3101, 868), (3220, 3500, -925)), 4, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0153 : BasePool := (.leaf ⟨((-1955, -2380,
    3740), (4420, -733, 1844), (-340, 4156, 2467)), 4, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0154 : BasePool := (.node gPool1p30_pool30_part_0152
    gPool1p30_pool30_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0155 : BasePool := (.node gPool1p30_pool30_part_0151
    gPool1p30_pool30_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0156 : BasePool := (.node gPool1p30_pool30_part_0148
    gPool1p30_pool30_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0157 : BasePool := (.node gPool1p30_pool30_part_0141
    gPool1p30_pool30_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0158 : BasePool := (.leaf ⟨((3857, -950, -2774), (-190,
    -4655, 1330), (-2926, -950, -3743)), 4, 2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0159 : BasePool := (.leaf ⟨((-1955, -3740, 2380), (-4060,
    2555, 680), (-1780, -1720, -4165)), 1, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0160 : BasePool := (.node gPool1p30_pool30_part_0158
    gPool1p30_pool30_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0161 : BasePool := (.leaf ⟨((-3155, 2600, -2600), (2600,
    -845, -4000), (-2600, -4000, -845)), 3, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0162 : BasePool := (.leaf ⟨((1075, -3280, 3400), (-2000,
    -3475, -2720), (4280, -800, -2125)), 3, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0163 : BasePool := (.node gPool1p30_pool30_part_0161
    gPool1p30_pool30_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0164 : BasePool := (.node gPool1p30_pool30_part_0160
    gPool1p30_pool30_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0165 : BasePool := (.leaf ⟨((-595, 3880, 2840), (-680,
    2765,
    -3920), (-4760, -880, 205)), 3, 0, 17,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0166 : BasePool := (.leaf ⟨((945, -1230, -4590), (4698,
    945,
    714), (714, -4590, 1377)), 0, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0167 : BasePool := (.node gPool1p30_pool30_part_0165
    gPool1p30_pool30_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0168 : BasePool := (.leaf ⟨((3519, -3330, 42), (-2550,
    -2655, 3150), (-2142, -2310, -3681)), 0, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0169 : BasePool := (.leaf ⟨((2175, -486, 4302), (-4050,
    1473, 2214), (-1530, -4590, 255)), 0, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0170 : BasePool := (.node gPool1p30_pool30_part_0168
    gPool1p30_pool30_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0171 : BasePool := (.node gPool1p30_pool30_part_0167
    gPool1p30_pool30_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0172 : BasePool := (.node gPool1p30_pool30_part_0164
    gPool1p30_pool30_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0173 : BasePool := (.leaf ⟨((-1935, 1902, 4014), (1530,
    -3825, 2550), (4170, 2286, 927)), 0, 6, 7,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0174 : BasePool := (.leaf ⟨((1229, -2320, -4072), (3728,
    3035, -604), (2840, -2980, 2555)), 1, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0175 : BasePool := (.node gPool1p30_pool30_part_0173
    gPool1p30_pool30_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0176 : BasePool := (.leaf ⟨((595, -4760, -680), (4808,
    581,
    140), (-56, -692, 4795)), 1, 4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0177 : BasePool := (.leaf ⟨((-571, 2872, 3860), (3160,
    3155,
    -1880), (-3628, 2296, -2245)), 3, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0178 : BasePool := (.node gPool1p30_pool30_part_0176
    gPool1p30_pool30_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0179 : BasePool := (.node gPool1p30_pool30_part_0175
    gPool1p30_pool30_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0180 : BasePool := (.leaf ⟨((3043, 1340, -3524), (2380,
    -4195, 460), (-2924, -2020, -3293)), 3, 3,
    17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0181 : BasePool := (.leaf ⟨((-3995, 80, 2740), (1360,
    -4147,
    2104), (2380, 2504, 3397)), 3, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0182 : BasePool := (.node gPool1p30_pool30_part_0180
    gPool1p30_pool30_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0183 : BasePool := (.leaf ⟨((3685, -1888, -2516), (-2720,
    -3859, -1088), (-1580, 2240, -3995)), 3, 6, 1,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0184 : BasePool := (.leaf ⟨((-845, 2600, 4000), (-4760,
    -187, -884), (-320, -4084, 2587)), 3, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0185 : BasePool := (.node gPool1p30_pool30_part_0183
    gPool1p30_pool30_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0186 : BasePool := (.node gPool1p30_pool30_part_0182
    gPool1p30_pool30_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0187 : BasePool := (.node gPool1p30_pool30_part_0179
    gPool1p30_pool30_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0188 : BasePool := (.node gPool1p30_pool30_part_0172
    gPool1p30_pool30_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0189 : BasePool := (.node gPool1p30_pool30_part_0157
    gPool1p30_pool30_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0190 : BasePool := (.leaf ⟨((2669, -3920, -992), (2992,
    1115, 3644), (-2720,
    -2620, 3035)), 4, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0191 : BasePool := (.leaf ⟨((3155, 3640, 520), (-2600,
    2693,
    -3076), (-2600, 1724,
    3707)), 4, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0192 : BasePool := (.node gPool1p30_pool30_part_0190
    gPool1p30_pool30_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0193 : BasePool := (.leaf ⟨((2275, 1484, -4012), (-4220,
    35,
    -2380), (-700, 4612,
    1309)), 4, 6, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0194 : BasePool := (.leaf ⟨((355, -2740, 3980), (-340,
    -3995, -2720), (4820, -80, -485)),
    4, 0, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0195 : BasePool := (.node gPool1p30_pool30_part_0193
    gPool1p30_pool30_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0196 : BasePool := (.node gPool1p30_pool30_part_0192
    gPool1p30_pool30_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0197 : BasePool := (.leaf ⟨((-2405, -4000, 1300), (4160,
    -2483, 56), (620, 1144,
    4667)), 3, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0198 : BasePool := (.leaf ⟨((-1715, 3992, 2144), (-4520,
    -1669, -508), (320, -2180, 4315)),
    4, 6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0199 : BasePool := (.node gPool1p30_pool30_part_0197
    gPool1p30_pool30_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0200 : BasePool := (.leaf ⟨((-3155, -3640, 520), (-3640,
    2995, -1120), (520, -1120,
    -4685)), 3, 0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0201 : BasePool := (.leaf ⟨((-2275, -4220, -700), (-3436,
    2275, -2548), (2548, -700,
    -4061)), 3, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0202 : BasePool := (.node gPool1p30_pool30_part_0200
    gPool1p30_pool30_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0203 : BasePool := (.node gPool1p30_pool30_part_0199
    gPool1p30_pool30_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0204 : BasePool := (.node gPool1p30_pool30_part_0196
    gPool1p30_pool30_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0205 : BasePool := (.leaf ⟨((2405, 3820, 1760), (-4204,
    2245,
    872), (-128, -1960, 4429)), 3, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0206 : BasePool := (.leaf ⟨((-1715, -3808, -2456),
    (-4480,
    1819, 308),
    (680, 2380, -4165)), 3, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0207 : BasePool := (.node gPool1p30_pool30_part_0205
    gPool1p30_pool30_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0208 : BasePool := (.leaf ⟨((2483, -4160, -56), (4000,
    2405,
    -1300),
    (1144, 620, 4667)), 4, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0209 : BasePool := (.leaf ⟨((-1445, 4352, -1564), (-4160,
    -1939, -1552), (-2020,
    880, 4315)), 4, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0210 : BasePool := (.node gPool1p30_pool30_part_0208
    gPool1p30_pool30_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0211 : BasePool := (.node gPool1p30_pool30_part_0207
    gPool1p30_pool30_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0212 : BasePool := (.leaf ⟨((-2845, 1300, -3700), (3700,
    2405, -2000),
    (1300, -4000, -2405)), 3, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0213 : BasePool := (.leaf ⟨((2145, 2790, 3330), (1746,
    2847,
    -3510), (-3978,
    2754, 255)), 0, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0214 : BasePool := (.node gPool1p30_pool30_part_0212
    gPool1p30_pool30_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0215 : BasePool := (.leaf ⟨((2845, 3260, 2180), (1300,
    1757,
    -4324), (-3700,
    3124, 157)), 4, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0216 : BasePool := (.leaf ⟨((-4275, 1824, -1368), (0,
    -2907,
    -3876), (-2280, -3420,
    2565)), 0, 5, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0217 : BasePool := (.node gPool1p30_pool30_part_0215
    gPool1p30_pool30_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0218 : BasePool := (.node gPool1p30_pool30_part_0214
    gPool1p30_pool30_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0219 : BasePool := (.node gPool1p30_pool30_part_0211
    gPool1p30_pool30_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0220 : BasePool := (.node gPool1p30_pool30_part_0204
    gPool1p30_pool30_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0221 : BasePool := (.leaf ⟨((1915, -3880, 2180), (-4280,
    -955, 2060), (-1220, -2740, -3805)), 4, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0222 : BasePool := (.leaf ⟨((-4655, -1330, 190), (-646,
    1615,
    -4522), (1178, -4370, -1729)), 3, 3, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0223 : BasePool := (.node gPool1p30_pool30_part_0221
    gPool1p30_pool30_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0224 : BasePool := (.leaf ⟨((-2245, -3820, -1960),
    (-3220,
    35, 3620), (-2840, 2980, -2555)), 1, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0225 : BasePool := (.leaf ⟨((-1075, 2000, 4280), (-3280,
    -3475,
    800), (3400, -2720, 2125)), 1, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0226 : BasePool := (.node gPool1p30_pool30_part_0224
    gPool1p30_pool30_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0227 : BasePool := (.node gPool1p30_pool30_part_0223
    gPool1p30_pool30_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0228 : BasePool := (.leaf ⟨((-495, 1470, 4590), (-3402,
    -3375, 714), (3414, -3150, 1377)), 0, 2, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0229 : BasePool := (.leaf ⟨((-609, -2070, -4338), (1170,
    -4305,
    1890), (-4662, -810, 1041)), 0, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0230 : BasePool := (.node gPool1p30_pool30_part_0228
    gPool1p30_pool30_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0231 : BasePool := (.leaf ⟨((945, -4710, 630), (-2466,
    63,
    4170), (-4062, -1134, -2385)), 0, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0232 : BasePool := (.leaf ⟨((3105, -3090, 2070), (2826,
    207,
    -3930),
    (2418, 3726, 1935)), 0, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0233 : BasePool := (.node gPool1p30_pool30_part_0231
    gPool1p30_pool30_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0234 : BasePool := (.node gPool1p30_pool30_part_0230
    gPool1p30_pool30_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0235 : BasePool := (.node gPool1p30_pool30_part_0227
    gPool1p30_pool30_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0236 : BasePool := (.leaf ⟨((1459, 4288, 1720),
    (-4000, 2075, -1780), (-2312, -884, 4165)), 1, 4, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0237 : BasePool := (.leaf ⟨((2309, -1288, 4060),
    (-3640, -2995, 1120), (2212, -3584, -2395)), 2, 1, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0238 : BasePool := (.node gPool1p30_pool30_part_0236
    gPool1p30_pool30_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0239 : BasePool := (.leaf ⟨((1709, -4312,
    -1400), (1400, 1925, -4220), (4312, 1084, 1925)), 2, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0240 : BasePool := (.leaf ⟨((3565, -2672, 1904),
    (3280, 2971, -1972), (-80, 2740, 3995)), 2, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0241 : BasePool := (.node gPool1p30_pool30_part_0239
    gPool1p30_pool30_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0242 : BasePool := (.node gPool1p30_pool30_part_0238
    gPool1p30_pool30_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0243 : BasePool := (.leaf ⟨((-37, 1984,
    -4420), (-3584, 2963, 1360), (3260, 3280, 1445)), 3, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0244 : BasePool := (.leaf ⟨((541, -4588, -1460),
    (4060, -355, 2620), (-2588, -1516, 3805)), 3, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0245 : BasePool := (.node gPool1p30_pool30_part_0243
    gPool1p30_pool30_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0246 : BasePool := (.leaf ⟨((-355, -4580, -1540),
    (-4820, 227, 436), (-340, 1564, -4573)), 3, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0247 : BasePool := (.leaf ⟨((-4685, 1208, 256), (-520,
    -1019, -4708), (-1120, -4580, 1115)), 3, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0248 : BasePool := (.node gPool1p30_pool30_part_0246
    gPool1p30_pool30_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0249 : BasePool := (.node gPool1p30_pool30_part_0245
    gPool1p30_pool30_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0250 : BasePool := (.node gPool1p30_pool30_part_0242
    gPool1p30_pool30_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0251 : BasePool := (.node gPool1p30_pool30_part_0235
    gPool1p30_pool30_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0252 : BasePool := (.node gPool1p30_pool30_part_0220
    gPool1p30_pool30_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0253 : BasePool := (.node gPool1p30_pool30_part_0189
    gPool1p30_pool30_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0254 : BasePool := (.node gPool1p30_pool30_part_0126
    gPool1p30_pool30_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0255 : BasePool := (.leaf ⟨((-4573, -1220, 1036), (340,
    -3805, -2980), (1564, -2740, 3677)), 4, 2,
    18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0256 : BasePool := (.leaf ⟨((4645, -1264, 548), (-880,
    -4205, -2240), (1060, 2048, -4261)), 4, 5, 15,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0257 : BasePool := (.node gPool1p30_pool30_part_0255
    gPool1p30_pool30_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0258 : BasePool := (.leaf ⟨((1445, 4420, -1360), (2020,
    -1885, -3980), (-4160, 620, -2405)), 3, 0, 7,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0259 : BasePool := (.leaf ⟨((4465, 1330, 1330), (1862,
    -2641, -3610), (-266, 3838, -2945)), 1, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0260 : BasePool := (.node gPool1p30_pool30_part_0258
    gPool1p30_pool30_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0261 : BasePool := (.node gPool1p30_pool30_part_0257
    gPool1p30_pool30_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0262 : BasePool := (.leaf ⟨((-3043, -3700, -724), (3740,
    -2845, -1180), (476, -1300, 4643)), 1, 2,
    18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0263 : BasePool := (.leaf ⟨((-805, 1660, -4480), (-740,
    4445, 1780), (4720, 980, -485)), 3, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0264 : BasePool := (.node gPool1p30_pool30_part_0262
    gPool1p30_pool30_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0265 : BasePool := (.leaf ⟨((-1885, 2020, -3980), (4420,
    1445, -1360), (620, -4160, -2405)), 4, 0, 16,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0266 : BasePool := (.leaf ⟨((-1377, 2790, -3714), (4386,
    -495, -1998), (-1530, -3930, -2385)), 0, 3, 17,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0267 : BasePool := (.node gPool1p30_pool30_part_0265
    gPool1p30_pool30_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0268 : BasePool := (.node gPool1p30_pool30_part_0264
    gPool1p30_pool30_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0269 : BasePool := (.node gPool1p30_pool30_part_0261
    gPool1p30_pool30_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0270 : BasePool := (.leaf ⟨((-3035, -2980, 2320), (-2620,
    3805, 1460), (-2720, -340,
    -3995)), 3, 0, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0271 : BasePool := (.leaf ⟨((1551, -810, -4518), (4590,
    255,
    1530), (-18, -4770, 849)), 0,
    3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0272 : BasePool := (.node gPool1p30_pool30_part_0270
    gPool1p30_pool30_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0273 : BasePool := (.leaf ⟨((-3825, 1530, -2550), (1662,
    4545, 234), (2466, -690, -4113)), 0,
    3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0274 : BasePool := (.leaf ⟨((-3293, 2020, -2924), (460,
    4195, 2380), (3524, 1340, -3043)), 1, 2, 1,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0275 : BasePool := (.node gPool1p30_pool30_part_0273
    gPool1p30_pool30_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0276 : BasePool := (.node gPool1p30_pool30_part_0272
    gPool1p30_pool30_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0277 : BasePool := (.leaf ⟨((-3995, -2516, -1088), (980,
    485, -4720), (2560, -4112, 109)), 1,
    5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0278 : BasePool := (.leaf ⟨((2275, -1484, 4012), (4220,
    35,
    -2380), (700, 4612, 1309)), 1, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0279 : BasePool := (.node gPool1p30_pool30_part_0277
    gPool1p30_pool30_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0280 : BasePool := (.leaf ⟨((1285, -1180, -4520), (-3484,
    -3365, -112), (-3112, 3280, -1741)), 3, 2, 12,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0281 : BasePool := (.leaf ⟨((2125, 2720, 3400), (2944,
    -3685, 1108), (3208, 1580, -3269)), 3, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0282 : BasePool := (.node gPool1p30_pool30_part_0280
    gPool1p30_pool30_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0283 : BasePool := (.node gPool1p30_pool30_part_0279
    gPool1p30_pool30_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0284 : BasePool := (.node gPool1p30_pool30_part_0276
    gPool1p30_pool30_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0285 : BasePool := (.node gPool1p30_pool30_part_0269
    gPool1p30_pool30_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0286 : BasePool := (.leaf ⟨((-1445, -1360, 4420), (-3280,
    -2963, -1984), (3260,
    -3584, -37)), 3, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0287 : BasePool := (.leaf ⟨((-3155, 920, -3560), (-1400,
    4037, 2284), (3400, 2516,
    -2363)), 3, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0288 : BasePool := (.node gPool1p30_pool30_part_0286
    gPool1p30_pool30_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0289 : BasePool := (.leaf ⟨((3155, 3640, 520), (-1768,
    901,
    4420), (3224, -3068,
    1915)), 4, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0290 : BasePool := (.leaf ⟨((4067, -980, -2444), (-1660,
    -4445, -980), (-2044, 1660,
    -4067)), 4, 2, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0291 : BasePool := (.node gPool1p30_pool30_part_0289
    gPool1p30_pool30_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0292 : BasePool := (.node gPool1p30_pool30_part_0288
    gPool1p30_pool30_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0293 : BasePool := (.leaf ⟨((-485, 2720, 3980), (-3904,
    2125, -1928),
    (-2828, -3400, 1979)), 4, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0294 : BasePool := (.leaf ⟨((-1811, -4000, 2048), (352,
    2075, 4364), (-4480,
    1780, -485)), 4, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0295 : BasePool := (.node gPool1p30_pool30_part_0293
    gPool1p30_pool30_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0296 : BasePool := (.leaf ⟨((-3365, -112, -3484), (3280,
    -1741, -3112),
    (-1180, -4520, 1285)), 4, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0297 : BasePool := (.leaf ⟨((2527, -3610, -2014), (-1330,
    -2945, 3610),
    (-3914, -1330, -2527)), 4, 2, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0298 : BasePool := (.node gPool1p30_pool30_part_0296
    gPool1p30_pool30_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0299 : BasePool := (.node gPool1p30_pool30_part_0295
    gPool1p30_pool30_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0300 : BasePool := (.node gPool1p30_pool30_part_0292
    gPool1p30_pool30_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0301 : BasePool := (.leaf ⟨((-879, 1278, -4590),
    (3222, -3279, -1530), (-3510, -3330, -255)), 0, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0302 : BasePool := (.leaf ⟨((-1811, 4000, -2048),
    (-352, 2075, 4364), (4480, 1780, -485)), 1, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0303 : BasePool := (.node gPool1p30_pool30_part_0301
    gPool1p30_pool30_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0304 : BasePool := (.leaf ⟨((4165, 2420, 520),
    (-884, 2405, -4112), (-2312, 3440, 2509)), 3, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0305 : BasePool := (.leaf ⟨((2125, 2720, 3400), (1024,
    3365, -3332), (-4232, 2180, 901)), 3, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0306 : BasePool := (.node gPool1p30_pool30_part_0304
    gPool1p30_pool30_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0307 : BasePool := (.node gPool1p30_pool30_part_0303
    gPool1p30_pool30_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0308 : BasePool := (.leaf ⟨((955, -4280, -2060),
    (-3880, -1915, 2180), (-2740, 1220, -3805)), 1, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0309 : BasePool := (.leaf ⟨((817, -4294, 2090), (-494,
    2033, 4370), (-4750, -950, -95)), 4, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0310 : BasePool := (.node gPool1p30_pool30_part_0308
    gPool1p30_pool30_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0311 : BasePool := (.leaf ⟨((-4671, -630, -1122), (1230,
    -945, -4590), (378, -4710, 1071)), 0, 3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0312 : BasePool := (.leaf ⟨((-3451, -2620, 2168), (-68,
    -3035,
    -3776), (3400, -2720, 2125)), 1, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0313 : BasePool := (.node gPool1p30_pool30_part_0311
    gPool1p30_pool30_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0314 : BasePool := (.node gPool1p30_pool30_part_0310
    gPool1p30_pool30_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0315 : BasePool := (.node gPool1p30_pool30_part_0307
    gPool1p30_pool30_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0316 : BasePool := (.node gPool1p30_pool30_part_0300
    gPool1p30_pool30_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0317 : BasePool := (.node gPool1p30_pool30_part_0285
    gPool1p30_pool30_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0318 : BasePool := (.leaf ⟨((-3451, 2620, -2168), (68,
    -3035, -3776), (-3400, -2720, 2125)), 4, 2, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0319 : BasePool := (.leaf ⟨((2945, 266, 3838), (-1330,
    -4465, 1330), (3610, -1862, -2641)), 2, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0320 : BasePool := (.node gPool1p30_pool30_part_0318
    gPool1p30_pool30_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0321 : BasePool := (.leaf ⟨((-4195, -1060, -2180), (1340,
    -4645, -320), (-2020, -880, 4315)), 2, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0322 : BasePool := (.leaf ⟨((-2245, 3220, 2840), (-3820,
    -35, -2980), (-1960, -3620, 2555)), 3, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0323 : BasePool := (.node gPool1p30_pool30_part_0321
    gPool1p30_pool30_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0324 : BasePool := (.node gPool1p30_pool30_part_0320
    gPool1p30_pool30_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0325 : BasePool := (.leaf ⟨((-4301, 2032, 920), (-1360,
    -805, -4580), (-1768, -4324, 1285)), 2, 1, 18,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0326 : BasePool := (.leaf ⟨((-227, -4580, -1564), (4820,
    -355, 340), (-436, -1540, 4573)), 2, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0327 : BasePool := (.node gPool1p30_pool30_part_0325
    gPool1p30_pool30_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0328 : BasePool := (.leaf ⟨((-37, -1984, 4420), (3584,
    2963,
    1360), (-3260, 3280, 1445)), 2, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0329 : BasePool := (.leaf ⟨((2309, 1288, -4060), (3640,
    -2995, 1120), (-2212, -3584, -2395)), 3, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0330 : BasePool := (.node gPool1p30_pool30_part_0328
    gPool1p30_pool30_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0331 : BasePool := (.node gPool1p30_pool30_part_0327
    gPool1p30_pool30_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0332 : BasePool := (.node gPool1p30_pool30_part_0324
    gPool1p30_pool30_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0333 : BasePool := (.leaf ⟨((2245, -724, -4232), (-3220,
    2875, -2200), (2840, 3832, 851)),
    3, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0334 : BasePool := (.leaf ⟨((-2995, 3808, 56), (2240,
    1819,
    -3892), (-3080, -2380, -2885)), 3, 6,
    3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0335 : BasePool := (.node gPool1p30_pool30_part_0333
    gPool1p30_pool30_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0336 : BasePool := (.leaf ⟨((205, -4840, -80), (4760,
    187,
    884), (-880, -116, 4763)), 3, 6, 8,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0337 : BasePool := (.leaf ⟨((3859, 1088, -2720), (-1088,
    4709, 340), (2720, 340, 3995)), 3, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0338 : BasePool := (.node gPool1p30_pool30_part_0336
    gPool1p30_pool30_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0339 : BasePool := (.node gPool1p30_pool30_part_0335
    gPool1p30_pool30_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0340 : BasePool := (.leaf ⟨((3553, 646, 3230), (-3154,
    -703,
    3610), (950, -4750, -95)), 2, 4, 6,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0341 : BasePool := (.leaf ⟨((1075, 3280, -3400), (2000,
    -3475, -2720), (-4280, -800, -2125)), 2, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0342 : BasePool := (.node gPool1p30_pool30_part_0340
    gPool1p30_pool30_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0343 : BasePool := (.leaf ⟨((-955, -2188, 4216), (2740,
    3259, 2312), (-3880, 2840, 595)), 2, 5, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0344 : BasePool := (.leaf ⟨((205, -488, -4816), (4840,
    -59,
    212), (-80, -4820, 485)), 2, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0345 : BasePool := (.node gPool1p30_pool30_part_0343
    gPool1p30_pool30_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0346 : BasePool := (.node gPool1p30_pool30_part_0342
    gPool1p30_pool30_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0347 : BasePool := (.node gPool1p30_pool30_part_0339
    gPool1p30_pool30_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0348 : BasePool := (.node gPool1p30_pool30_part_0332
    gPool1p30_pool30_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0349 : BasePool := (.leaf ⟨((-1075, 2672, -3896), (-4400,
    -2021, -172), (-1720, 3500,
    2875)), 2, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0350 : BasePool := (.leaf ⟨((-4475, 1400, -1220), (-472,
    2221, 4280), (1796, 4072, -1915)),
    3, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0351 : BasePool := (.node gPool1p30_pool30_part_0349
    gPool1p30_pool30_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0352 : BasePool := (.leaf ⟨((-35, 4436, 1948), (-4580,
    605,
    -1460), (-1580, -1852, 4189)),
    3, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0353 : BasePool := (.leaf ⟨((-1615, 3230, -3230), (3686,
    2945, 1102), (2698, -2090, -3439)), 2, 3,
    9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0354 : BasePool := (.node gPool1p30_pool30_part_0352
    gPool1p30_pool30_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0355 : BasePool := (.node gPool1p30_pool30_part_0351
    gPool1p30_pool30_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0356 : BasePool := (.leaf ⟨((1309, -2788, 3740), (4012,
    -1309, -2380), (2380, 3740,
    1955)), 4, 1, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0357 : BasePool := (.leaf ⟨((-3995, 2720, -340), (-2720,
    -3859, 1088), (340, 1088, 4709)),
    4, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0358 : BasePool := (.node gPool1p30_pool30_part_0356
    gPool1p30_pool30_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0359 : BasePool := (.leaf ⟨((3035, -2620, 2720), (2980,
    3805, 340), (-2320, 1460, 3995)),
    1, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0360 : BasePool := (.leaf ⟨((1445, -4420, 1360), (-4580,
    -1565, -220), (640, -1220, -4645)), 2, 0,
    7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0361 : BasePool := (.node gPool1p30_pool30_part_0359
    gPool1p30_pool30_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0362 : BasePool := (.node gPool1p30_pool30_part_0358
    gPool1p30_pool30_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0363 : BasePool := (.node gPool1p30_pool30_part_0355
    gPool1p30_pool30_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0364 : BasePool := (.leaf ⟨((-3365, 3280, -1180), (2720,
    1445, -3740), (-2180,
    -3260, -2845)), 2, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0365 : BasePool := (.leaf ⟨((-3245, 3160, -1720), (3560,
    3155, -920), (520, -1880,
    -4435)), 2, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0366 : BasePool := (.node gPool1p30_pool30_part_0364
    gPool1p30_pool30_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0367 : BasePool := (.leaf ⟨((-3825, 1530, -2550), (2958,
    2385, -3006), (306,
    -3930, -2817)), 0, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0368 : BasePool := (.leaf ⟨((1071, 1170, -4578), (2550,
    -4095, -450), (-3978,
    -2310, -1521)), 0, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0369 : BasePool := (.node gPool1p30_pool30_part_0367
    gPool1p30_pool30_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0370 : BasePool := (.node gPool1p30_pool30_part_0366
    gPool1p30_pool30_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0371 : BasePool := (.leaf ⟨((2555, -1720, -3740), (680,
    -4165,
    2380), (-4060, -1780, -1955)), 2, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0372 : BasePool := (.leaf ⟨((-805, 4220, -2240), (4580,
    35,
    -1580),
    (-1360, -2380, -3995)), 2, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0373 : BasePool := (.node gPool1p30_pool30_part_0371
    gPool1p30_pool30_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0374 : BasePool := (.leaf ⟨((-1885, -2020, -3980),
    (-4420,
    1445,
    1360), (620, 4160, -2405)), 2, 0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0375 : BasePool := (.leaf ⟨((-605, 1180, -4660), (4580,
    -1285, -920),
    (-1460, -4520, -955)), 2, 0, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0376 : BasePool := (.node gPool1p30_pool30_part_0374
    gPool1p30_pool30_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0377 : BasePool := (.node gPool1p30_pool30_part_0373
    gPool1p30_pool30_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0378 : BasePool := (.node gPool1p30_pool30_part_0370
    gPool1p30_pool30_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0379 : BasePool := (.node gPool1p30_pool30_part_0363
    gPool1p30_pool30_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0380 : BasePool := (.node gPool1p30_pool30_part_0348
    gPool1p30_pool30_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0381 : BasePool := (.node gPool1p30_pool30_part_0317
    gPool1p30_pool30_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0382 : BasePool := (.leaf ⟨((1445, -640, -4580), (-1360,
    -4645, 220), (-4420, 1220, -1565)), 2, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0383 : BasePool := (.leaf ⟨((2075, -2900, 3280), (1780,
    3875, 2300), (-4000, 220, 2725)), 4, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0384 : BasePool := (.node gPool1p30_pool30_part_0382
    gPool1p30_pool30_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0385 : BasePool := (.leaf ⟨((609, 4662, -1170), (4338,
    -1041, -1890), (-2070, -810, -4305)), 0, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0386 : BasePool := (.leaf ⟨((-4239, -810, -2202), (1230,
    3105, -3510), (1998, -3630, -2511)), 0, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0387 : BasePool := (.node gPool1p30_pool30_part_0385
    gPool1p30_pool30_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0388 : BasePool := (.node gPool1p30_pool30_part_0384
    gPool1p30_pool30_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0389 : BasePool := (.leaf ⟨((-2847, 3510, -1746), (2754,
    255, -3978), (-2790, -3330, -2145)), 0, 2, 13,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0390 : BasePool := (.leaf ⟨((-1647, 150, 4554), (-2754,
    3825, -1122), (-3630, -2970, -1215)), 0, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0391 : BasePool := (.node gPool1p30_pool30_part_0389
    gPool1p30_pool30_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0392 : BasePool := (.leaf ⟨((-4113, 2550, 234), (2466,
    3825,
    1662), (690, 1530, -4545)), 0, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0393 : BasePool := (.leaf ⟨((-417, -450, 4806), (-1494,
    -4575, -558), (4590, -1530, 255)), 0, 3, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0394 : BasePool := (.node gPool1p30_pool30_part_0392
    gPool1p30_pool30_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0395 : BasePool := (.node gPool1p30_pool30_part_0391
    gPool1p30_pool30_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0396 : BasePool := (.node gPool1p30_pool30_part_0388
    gPool1p30_pool30_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0397 : BasePool := (.leaf ⟨((-639, -4410, 1902), (3390,
    945,
    3330), (-3402, 1770, 2961)), 0,
    3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0398 : BasePool := (.leaf ⟨((-1071, -1122, -4590),
    (-4122,
    -2079, 1470), (-2310, 4230, -495)), 0, 4,
    16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0399 : BasePool := (.node gPool1p30_pool30_part_0397
    gPool1p30_pool30_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0400 : BasePool := (.leaf ⟨((3825, -2958, 306), (-2970,
    -3825, 150), (150, -306, -4833)), 0, 5,
    2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0401 : BasePool := (.leaf ⟨((-1075, 4280, -2000), (3400,
    2125, 2720), (3280, -800, -3475)), 2, 0, 12,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0402 : BasePool := (.node gPool1p30_pool30_part_0400
    gPool1p30_pool30_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0403 : BasePool := (.node gPool1p30_pool30_part_0399
    gPool1p30_pool30_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0404 : BasePool := (.leaf ⟨((-3087, 1566, 3390), (-2310,
    2655, -3330), (-2934, -3738,
    -945)), 0, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0405 : BasePool := (.leaf ⟨((-63, -2466, -4170), (-4710,
    -945, 630), (-1134, 4062, -2385)),
    0, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0406 : BasePool := (.node gPool1p30_pool30_part_0404
    gPool1p30_pool30_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0407 : BasePool := (.leaf ⟨((-3681, -42, -3150), (2142,
    3519, -2550), (2310, -3330,
    -2655)), 0, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0408 : BasePool := (.leaf ⟨((2175, 4158, -1206), (-2970,
    2415, 2970), (3150, -594,
    3633)), 0, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0409 : BasePool := (.node gPool1p30_pool30_part_0407
    gPool1p30_pool30_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0410 : BasePool := (.node gPool1p30_pool30_part_0406
    gPool1p30_pool30_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0411 : BasePool := (.node gPool1p30_pool30_part_0403
    gPool1p30_pool30_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0412 : BasePool := (.node gPool1p30_pool30_part_0396
    gPool1p30_pool30_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0413 : BasePool := (.leaf ⟨((109, -1088, 4720), (-2560,
    3995, 980), (-4112, -2516, -485)), 1, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0414 : BasePool := (.leaf ⟨((-731, 2992, -3740), (880,
    -3635,
    -3080), (-4708, -1144, 5)), 1, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0415 : BasePool := (.node gPool1p30_pool30_part_0413
    gPool1p30_pool30_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0416 : BasePool := (.leaf ⟨((221, -2572, 4100), (-4420,
    1565,
    1220), (-1972, -3796, -2275)), 1, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0417 : BasePool := (.leaf ⟨((-1915, -3880, 2180), (3544,
    -2765,
    -1808), (2692, 880, 3931)), 1, 2, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0418 : BasePool := (.node gPool1p30_pool30_part_0416
    gPool1p30_pool30_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0419 : BasePool := (.node gPool1p30_pool30_part_0415
    gPool1p30_pool30_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0420 : BasePool := (.leaf ⟨((4403, 680, 1904), (680,
    -4795, 140), (1904, 140, -4453)), 1, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0421 : BasePool := (.leaf ⟨((2597, -4060, -496), (3620,
    2555,
    -1960), (1904, 680, 4403)), 1, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0422 : BasePool := (.node gPool1p30_pool30_part_0420
    gPool1p30_pool30_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0423 : BasePool := (.leaf ⟨((3043, 2380, -2924), (-1340,
    4195,
    2020), (3524, -460, 3293)), 1, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0424 : BasePool := (.leaf ⟨((-2629, 3020, -2728), (-1228,
    -3685,
    -2896), (-3880, -880, 2765)), 1, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0425 : BasePool := (.node gPool1p30_pool30_part_0423
    gPool1p30_pool30_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0426 : BasePool := (.node gPool1p30_pool30_part_0422
    gPool1p30_pool30_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0427 : BasePool := (.node gPool1p30_pool30_part_0419
    gPool1p30_pool30_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0428 : BasePool := (.leaf ⟨((-1715, -680,
    4480), (-2968, -3451, -1660), (3424, -3332, 805)), 1, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0429 : BasePool := (.leaf ⟨((-605, -1460,
    -4580), (1852, 4189, -1580), (4436, -1948, 35)), 1, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0430 : BasePool := (.node gPool1p30_pool30_part_0428
    gPool1p30_pool30_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0431 : BasePool := (.leaf ⟨((2893, -224,
    3880), (-3776, -1307, 2740), (920, -4660, -955)), 1, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0432 : BasePool := (.leaf ⟨((-3227, 2836,
    -2240), (3436, 1477, -3080), (-1120, -3640, -2995)), 1, 4, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0433 : BasePool := (.node gPool1p30_pool30_part_0431
    gPool1p30_pool30_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0434 : BasePool := (.node gPool1p30_pool30_part_0430
    gPool1p30_pool30_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0435 : BasePool := (.leaf ⟨((-4165, -1780, -1720),
    (-1972,
    4421, 200), (1496, 872, -4525)), 1, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0436 : BasePool := (.leaf ⟨((-275, -1568, 4576), (4000,
    -2651, -668), (2720, 3740, 1445)), 1, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0437 : BasePool := (.node gPool1p30_pool30_part_0435
    gPool1p30_pool30_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0438 : BasePool := (.leaf ⟨((595, -1400, 4600), (4760,
    827,
    -364), (-680, 4564, 1477)), 1, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0439 : BasePool := (.leaf ⟨((-605,
    172, 4804), (-4540, 1571, -628), (-1580, -4580, -35)), 1, 6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0440 : BasePool := (.node gPool1p30_pool30_part_0438
    gPool1p30_pool30_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0441 : BasePool := (.node gPool1p30_pool30_part_0437
    gPool1p30_pool30_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0442 : BasePool := (.node gPool1p30_pool30_part_0434
    gPool1p30_pool30_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0443 : BasePool := (.node gPool1p30_pool30_part_0427
    gPool1p30_pool30_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0444 : BasePool := (.node gPool1p30_pool30_part_0412
    gPool1p30_pool30_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0445 : BasePool := (.leaf ⟨((3875, -2908, 44), (2900,
    3869,
    308), (-220, -220, 4835)), 1, 6, 12,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0446 : BasePool := (.leaf ⟨((37, 4420, -1984), (-3260,
    -1445, -3280), (-3584, 1360, 2963)), 2, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0447 : BasePool := (.node gPool1p30_pool30_part_0445
    gPool1p30_pool30_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0448 : BasePool := (.leaf ⟨((-2483, 4000, -1144), (-4160,
    -2405, 620), (-56, 1300, 4667)), 2, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0449 : BasePool := (.leaf ⟨((-1915, 4280, -1220), (-584,
    1075, 4688), (4412, 2000, 91)), 2, 2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0450 : BasePool := (.node gPool1p30_pool30_part_0448
    gPool1p30_pool30_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0451 : BasePool := (.node gPool1p30_pool30_part_0447
    gPool1p30_pool30_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0452 : BasePool := (.leaf ⟨((-35, 3220, 3620), (-4676,
    925,
    -868), (-1268, -3500, 3101)), 2, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0453 : BasePool := (.leaf ⟨((1459, 1720, -4288), (-2312,
    4165, 884), (4000, 1780, 2075)), 2, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0454 : BasePool := (.node gPool1p30_pool30_part_0452
    gPool1p30_pool30_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0455 : BasePool := (.leaf ⟨((4091, 740, 2488), (-2588,
    805,
    4016), (200, -4720, 1075)), 2, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0456 : BasePool := (.leaf ⟨((773, -1564, -4520), (3364,
    -3077, 1640), (-3400, -3400, 595)), 2, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0457 : BasePool := (.node gPool1p30_pool30_part_0455
    gPool1p30_pool30_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0458 : BasePool := (.node gPool1p30_pool30_part_0454
    gPool1p30_pool30_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0459 : BasePool := (.node gPool1p30_pool30_part_0451
    gPool1p30_pool30_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0460 : BasePool := (.leaf ⟨((-4379, 1972, -640), (1460,
    3995, 2320), (1472, 1904, -4205)), 2, 4, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0461 : BasePool := (.leaf ⟨((989, 4148, -2300), (4060,
    -1955, -1780), (-2452, -1564, -3875)), 2, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0462 : BasePool := (.node gPool1p30_pool30_part_0460
    gPool1p30_pool30_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0463 : BasePool := (.leaf ⟨((-2989, -2248, -3080), (680,
    -4165, 2380), (-3752, 1036, 2885)), 2, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0464 : BasePool := (.leaf ⟨((-2011, -1852, 4000), (700,
    -4475, -1720), (4352, -136, 2125)), 2, 4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0465 : BasePool := (.node gPool1p30_pool30_part_0463
    gPool1p30_pool30_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0466 : BasePool := (.node gPool1p30_pool30_part_0462
    gPool1p30_pool30_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0467 : BasePool := (.leaf ⟨((-2275, 4100, -1220), (1972,
    -221, -4420), (-3796, -2572, -1565)), 2,
    4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0468 : BasePool := (.leaf ⟨((-4429, -872, -1760), (-1960,
    2245, 3820), (128, 4204, -2405)), 4, 1, 9,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0469 : BasePool := (.node gPool1p30_pool30_part_0467
    gPool1p30_pool30_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0470 : BasePool := (.leaf ⟨((-1565, 4580, -220), (-3628,
    -1379, -2900), (-2804, -772, 3875)), 4, 1,
    10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0471 : BasePool := (.leaf ⟨((-845, -4480, 1640), (3616,
    485,
    3188), (-3112, 1780, 3259)), 4, 2, 8,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0472 : BasePool := (.node gPool1p30_pool30_part_0470
    gPool1p30_pool30_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0473 : BasePool := (.node gPool1p30_pool30_part_0469
    gPool1p30_pool30_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0474 : BasePool := (.node gPool1p30_pool30_part_0466
    gPool1p30_pool30_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0475 : BasePool := (.node gPool1p30_pool30_part_0459
    gPool1p30_pool30_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0476 : BasePool := (.leaf ⟨((4165, -520, 2420), (1496,
    -3245, -3272), (1972,
    3560, -2629)), 4, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0477 : BasePool := (.leaf ⟨((-1915, 520, 4420), (-3224,
    3155, -1768), (-3068,
    -3640, -901)), 4, 3, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0478 : BasePool := (.node gPool1p30_pool30_part_0476
    gPool1p30_pool30_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0479 : BasePool := (.leaf ⟨((2245, -3220, 2840), (-724,
    2875, 3832), (-4232,
    -2200, 851)), 4, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0480 : BasePool := (.leaf ⟨((-163, 4660, -1316), (-4540,
    -605, -1580), (-1684, 1180,
    4387)), 4, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0481 : BasePool := (.node gPool1p30_pool30_part_0479
    gPool1p30_pool30_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0482 : BasePool := (.node gPool1p30_pool30_part_0478
    gPool1p30_pool30_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0483 : BasePool := (.leaf ⟨((-1075, -3656, 2992), (-1720,
    -2555, -3740),
    (4400, -1892, -731)), 4, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0484 : BasePool := (.leaf ⟨((635, 2116, 4312), (-4420,
    -1445, 1360), (1880,
    -4112, 1741)), 4, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0485 : BasePool := (.node gPool1p30_pool30_part_0483
    gPool1p30_pool30_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0486 : BasePool := (.leaf ⟨((-1955, 2180, 3860), (2380,
    -3043, 2924),
    (3740, 3076, 157)), 4, 6, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0487 : BasePool := (.leaf ⟨((-95, 3610, -3230), (-2090,
    -2945, -3230), (-4370,
    1330, 1615)), 1, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0488 : BasePool := (.node gPool1p30_pool30_part_0486
    gPool1p30_pool30_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0489 : BasePool := (.node gPool1p30_pool30_part_0485
    gPool1p30_pool30_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0490 : BasePool := (.node gPool1p30_pool30_part_0482
    gPool1p30_pool30_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0491 : BasePool := (.leaf ⟨((4465, 1330, -1330), (-266,
    -2945,
    -3838), (-1862, 3610, -2641)), 2, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0492 : BasePool := (.leaf ⟨((741, 4788, 0), (-4788, 741,
    0),
    (0, 0,
    4845)), 0, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0493 : BasePool := (.node gPool1p30_pool30_part_0491
    gPool1p30_pool30_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0494 : BasePool := (.leaf ⟨((3485, -2380, 2380), (476,
    -3043, -3740), (3332, 2924,
    -1955)), 2, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0495 : BasePool := (.leaf ⟨((2565, 1368, -3876), (2280,
    -4275, 0), (-3420, -1824, -2907)),
    0, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0496 : BasePool := (.node gPool1p30_pool30_part_0494
    gPool1p30_pool30_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0497 : BasePool := (.node gPool1p30_pool30_part_0493
    gPool1p30_pool30_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0498 : BasePool := (.leaf ⟨((-3355, -2380, 2560), (3220,
    -3485, 980), (1360, 2380,
    3995)), 2, 0, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0499 : BasePool := (.leaf ⟨((2275, -4220, 700), (4100,
    1925,
    -1720), (1220, 1400, 4475)),
    1, 0, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0500 : BasePool := (.node gPool1p30_pool30_part_0498
    gPool1p30_pool30_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0501 : BasePool := (.leaf ⟨((-4205, 2320, -640), (2320,
    3565, -2320), (-640, -2320,
    -4205)), 2, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0502 : BasePool := (.leaf ⟨((3355, -1760, 3020), (-3440,
    -2405, 2420), (620, -3820,
    -2915)), 2, 0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0503 : BasePool := (.node gPool1p30_pool30_part_0501
    gPool1p30_pool30_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0504 : BasePool := (.node gPool1p30_pool30_part_0500
    gPool1p30_pool30_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0505 : BasePool := (.node gPool1p30_pool30_part_0497
    gPool1p30_pool30_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0506 : BasePool := (.node gPool1p30_pool30_part_0490
    gPool1p30_pool30_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0507 : BasePool := (.node gPool1p30_pool30_part_0475
    gPool1p30_pool30_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0508 : BasePool := (.node gPool1p30_pool30_part_0444
    gPool1p30_pool30_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0509 : BasePool := (.node gPool1p30_pool30_part_0381
    gPool1p30_pool30_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p30_pool30_part_0510 : BasePool := (.node gPool1p30_pool30_part_0254
    gPool1p30_pool30_part_0509)

/-- Generated certificate root. -/
noncomputable def pool30 : BasePool := gPool1p30_pool30_part_0510

theorem pool30_ok : poolValid 17 19 dirs17 dirs19 pool30 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
