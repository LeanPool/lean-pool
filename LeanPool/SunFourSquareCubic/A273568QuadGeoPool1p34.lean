/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p34 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool34` for the quad geo pool1p34 case. -/
noncomputable abbrev gPool1p34_pool34Part0000 : BasePool := (.leaf ⟨((-4165, 680, 2380), (1496,
    4403, 1360), (-1972, 1904, -3995)), 2, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0001 : BasePool := (.leaf ⟨((1197, -2280, -4104), (4104,
    2565,
    -228), (2280, -3420, 2565)), 0, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0002 : BasePool := (.node gPool1p34_pool34Part0000
    gPool1p34_pool34Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0003 : BasePool := (.leaf ⟨((1729, -190, -4522), (1178,
    -4655,
    646), (-4370, -1330, -1615)), 4, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0004 : BasePool := (.leaf ⟨((3635, 880, -3080), (-880,
    -4205, -2240),
    (-3080, 2240, -2995)), 4, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0005 : BasePool := (.node gPool1p34_pool34Part0003
    gPool1p34_pool34Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0006 : BasePool := (.node gPool1p34_pool34Part0002
    gPool1p34_pool34Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0007 : BasePool := (.leaf ⟨((2529, 822, 4050), (1278,
    -4671,
    150), (3930, 990, -2655)), 0, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0008 : BasePool := (.leaf ⟨((-1285, -920, 4580), (-4520,
    -955, -1460),
    (1180, -4660, -605)), 3, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0009 : BasePool := (.node gPool1p34_pool34Part0007
    gPool1p34_pool34Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0010 : BasePool := (.leaf ⟨((-1551, 1782, 4230), (4482,
    1551, 990),
    (-990, 4230, -2145)), 0, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0011 : BasePool := (.leaf ⟨((2385, 630, -4170), (2226,
    -4257, 630), (-3582,
    -2226, -2385)), 0, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0012 : BasePool := (.node gPool1p34_pool34Part0010
    gPool1p34_pool34Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0013 : BasePool := (.node gPool1p34_pool34Part0009
    gPool1p34_pool34Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0014 : BasePool := (.node gPool1p34_pool34Part0006
    gPool1p34_pool34Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0015 : BasePool := (.leaf ⟨((-1551, 4230, 1782), (-990,
    -2145, 4230), (4482, 990, 1551)), 0, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0016 : BasePool := (.leaf ⟨((2385, 3714, -1998), (-1530,
    -1377,
    -4386), (-3930, 2790, 495)), 0, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0017 : BasePool := (.node gPool1p34_pool34Part0015
    gPool1p34_pool34Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0018 : BasePool := (.leaf ⟨((4335, 2142, 306), (-630,
    1905,
    -4410), (-2070, 3906, 1983)), 0, 5, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0019 : BasePool := (.leaf ⟨((-2851, -3868, -620), (3820,
    -2915,
    620), (-868, -124, 4765)), 2, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0020 : BasePool := (.node gPool1p34_pool34Part0018
    gPool1p34_pool34Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0021 : BasePool := (.node gPool1p34_pool34Part0017
    gPool1p34_pool34Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0022 : BasePool := (.leaf ⟨((-3259, -3112, 1780),
    (-1640, -845, -4480), (3188, -3616, -485)), 2, 1, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0023 : BasePool := (.leaf ⟨((-827, 4564, 1400), (364,
    1477, -4600), (-4760, -680, -595)), 2, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0024 : BasePool := (.node gPool1p34_pool34Part0022
    gPool1p34_pool34Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0025 : BasePool := (.leaf ⟨((205, -80, -4840), (4816,
    -485, 212), (-488, -4820, 59)), 2, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0026 : BasePool := (.leaf ⟨((-3973, 2600, 964), (1640,
    845,
    4480),
    (2236, 4000, -1573)), 2, 3, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0027 : BasePool := (.node gPool1p34_pool34Part0025
    gPool1p34_pool34Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0028 : BasePool := (.node gPool1p34_pool34Part0024
    gPool1p34_pool34Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0029 : BasePool := (.node gPool1p34_pool34Part0021
    gPool1p34_pool34Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0030 : BasePool := (.node gPool1p34_pool34Part0014
    gPool1p34_pool34Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0031 : BasePool := (.leaf ⟨((-2333, -140,
    4244), (2180, -4195, 1060), (3644, 2420, 2083)), 2, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0032 : BasePool := (.leaf ⟨((1229, -4072, 2320),
    (2840, 2555, 2980), (-3728, 604, 3035)), 2, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0033 : BasePool := (.node gPool1p34_pool34Part0031
    gPool1p34_pool34Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0034 : BasePool := (.leaf ⟨((-2075, -2900, -3280),
    (-4268, 2149, 800), (976, 3232, -3475)), 2, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0035 : BasePool := (.leaf ⟨((3685, 1108, -2944), (-1580,
    -3269, -3208), (-2720, 3400, -2125)), 2, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0036 : BasePool := (.node gPool1p34_pool34Part0034
    gPool1p34_pool34Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0037 : BasePool := (.node gPool1p34_pool34Part0033
    gPool1p34_pool34Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0038 : BasePool := (.leaf ⟨((-4195, 2020,
    1340), (-2156, -1885, -3908), (-1108, -3980, 2531)), 3, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0039 : BasePool := (.leaf ⟨((-2851, -620,
    -3868), (868, -4765, 124), (-3820, -620, 2915)), 3, 2, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0040 : BasePool := (.node gPool1p34_pool34Part0038
    gPool1p34_pool34Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0041 : BasePool := (.leaf ⟨((2149, 800,
    -4268), (-3232, 3475, -976), (2900, 3280, 2075)), 3, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0042 : BasePool := (.leaf ⟨((-827, 1400, 4564),
    (4760, 595, 680), (-364, 4600, -1477)), 3, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0043 : BasePool := (.node gPool1p34_pool34Part0041
    gPool1p34_pool34Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0044 : BasePool := (.node gPool1p34_pool34Part0040
    gPool1p34_pool34Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0045 : BasePool := (.node gPool1p34_pool34Part0037
    gPool1p34_pool34Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0046 : BasePool := (.leaf ⟨((-2075, -3280, -2900), (976,
    -3475, 3232), (-4268, 800, 2149)), 3, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0047 : BasePool := (.leaf ⟨((-1915, -4280, 1220), (4072,
    -2221, -1400), (1796, 472, 4475)), 3, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0048 : BasePool := (.node gPool1p34_pool34Part0046
    gPool1p34_pool34Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0049 : BasePool := (.leaf ⟨((-2333, 4244, -140), (-3644,
    -2083, -2420), (-2180, -1060, 4195)), 3, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0050 : BasePool := (.leaf ⟨((-2725, 4000, -220), (128,
    -179,
    -4840), (-4004, -2728, -5)), 3, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0051 : BasePool := (.node gPool1p34_pool34Part0049
    gPool1p34_pool34Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0052 : BasePool := (.node gPool1p34_pool34Part0048
    gPool1p34_pool34Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0053 : BasePool := (.leaf ⟨((-3973, 964, 2600), (-2236,
    1573, -4000), (-1640, -4480, -845)), 3, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0054 : BasePool := (.leaf ⟨((-4195, -1340, -2020), (2380,
    -3043, -2924), (-460, -3524, 3293)), 3, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0055 : BasePool := (.node gPool1p34_pool34Part0053
    gPool1p34_pool34Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0056 : BasePool := (.leaf ⟨((-1445, 2720, -3740), (-4160,
    947, 2296), (2020, 3896, 2053)), 3, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0057 : BasePool := (.leaf ⟨((-4387, -1316, -1580), (1684,
    -163, -4540), (1180, -4660, 605)), 4, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0058 : BasePool := (.node gPool1p34_pool34Part0056
    gPool1p34_pool34Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0059 : BasePool := (.node gPool1p34_pool34Part0055
    gPool1p34_pool34Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0060 : BasePool := (.node gPool1p34_pool34Part0052
    gPool1p34_pool34Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0061 : BasePool := (.node gPool1p34_pool34Part0045
    gPool1p34_pool34Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0062 : BasePool := (.node gPool1p34_pool34Part0030
    gPool1p34_pool34Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0063 : BasePool := (.leaf ⟨((2461, 3740, -1852), (4148,
    -1955, 1564), (460,
    -2380, -4195)), 4, 2, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0064 : BasePool := (.leaf ⟨((-4387, -1580, -1316), (1180,
    605, -4660), (1684, -4540,
    -163)), 4, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0065 : BasePool := (.node gPool1p34_pool34Part0063
    gPool1p34_pool34Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0066 : BasePool := (.leaf ⟨((3397, -2380, 2504), (-2740,
    -3995, -80), (2104,
    -1360, -4147)), 4, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0067 : BasePool := (.leaf ⟨((1115, 2620, -3920), (-3644,
    3035, 992), (2992, 2720,
    2669)), 4, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0068 : BasePool := (.node gPool1p34_pool34Part0066
    gPool1p34_pool34Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0069 : BasePool := (.node gPool1p34_pool34Part0065
    gPool1p34_pool34Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0070 : BasePool := (.leaf ⟨((-173, 4280, 2264), (-4520,
    -955, 1460), (1736,
    -2060, 4027)), 4, 3, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0071 : BasePool := (.leaf ⟨((-1115, 3920, -2620), (2992,
    2669, 2720), (3644, -992,
    -3035)), 4, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0072 : BasePool := (.node gPool1p34_pool34Part0070
    gPool1p34_pool34Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0073 : BasePool := (.leaf ⟨((-3269, -3208, 1580), (-3400,
    2125, -2720), (1108,
    -2944, -3685)), 4, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0074 : BasePool := (.leaf ⟨((-2075, -976, 4268), (-3280,
    3475, -800), (-2900,
    -3232, -2149)), 4, 6, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0075 : BasePool := (.node gPool1p34_pool34Part0073
    gPool1p34_pool34Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0076 : BasePool := (.node gPool1p34_pool34Part0072
    gPool1p34_pool34Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0077 : BasePool := (.node gPool1p34_pool34Part0069
    gPool1p34_pool34Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0078 : BasePool := (.leaf ⟨((-221, -4420, 1972), (340,
    1955, 4420), (-4828, 340, 221)), 3, 2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0079 : BasePool := (.leaf ⟨((3995, 1972, -1904), (2380,
    -4165,
    680), (-1360, -1496, -4403)), 4, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0080 : BasePool := (.node gPool1p34_pool34Part0078
    gPool1p34_pool34Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0081 : BasePool := (.leaf ⟨((-945, -3390, 3330), (4410,
    639,
    1902), (-1770, 3402, 2961)), 0, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0082 : BasePool := (.leaf ⟨((1905, -3150, 3150), (-630,
    3201, 3582),
    (-4410, -1818, 849)), 0, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0083 : BasePool := (.node gPool1p34_pool34Part0081
    gPool1p34_pool34Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0084 : BasePool := (.node gPool1p34_pool34Part0080
    gPool1p34_pool34Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0085 : BasePool := (.leaf ⟨((2415, -594, -4158), (2970,
    3633,
    1206), (2970, -3150, 2175)), 0, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0086 : BasePool := (.leaf ⟨((845, 3616, -3112), (-4480,
    -485, -1780),
    (-1640, 3188, 3259)), 3, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0087 : BasePool := (.node gPool1p34_pool34Part0085
    gPool1p34_pool34Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0088 : BasePool := (.leaf ⟨((1925, -1400, -4220), (-2248,
    3661,
    -2240), (3836, 2848, 805)), 4, 1, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0089 : BasePool := (.leaf ⟨((-3825, 1530, 2550), (-2550,
    -3825, -1530),
    (1530, -2550, 3825)), 0, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0090 : BasePool := (.node gPool1p34_pool34Part0088
    gPool1p34_pool34Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0091 : BasePool := (.node gPool1p34_pool34Part0087
    gPool1p34_pool34Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0092 : BasePool := (.node gPool1p34_pool34Part0084
    gPool1p34_pool34Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0093 : BasePool := (.node gPool1p34_pool34Part0077
    gPool1p34_pool34Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0094 : BasePool := (.leaf ⟨((3519, -2958,
    -1530), (2550, 3825, -1530), (2142, 306, 4335)), 0, 1, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0095 : BasePool := (.leaf ⟨((731, -3740, 2992),
    (3740, -1445, -2720), (2992, 2720, 2669)), 4, 3, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0096 : BasePool := (.node gPool1p34_pool34Part0094
    gPool1p34_pool34Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0097 : BasePool := (.leaf ⟨((731, 2992, -3740),
    (-2992, -2669, -2720), (-3740, 2720, 1445)), 4, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0098 : BasePool := (.leaf ⟨((-4351, -418, -2090),
    (-2090, -95, 4370), (-418, 4826, -95)), 2, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0099 : BasePool := (.node gPool1p34_pool34Part0097
    gPool1p34_pool34Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0100 : BasePool := (.node gPool1p34_pool34Part0096
    gPool1p34_pool34Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0101 : BasePool := (.leaf ⟨((-255, 1530,
    -4590), (4302, 2175, 486), (2214, -4050, -1473)), 0, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0102 : BasePool := (.leaf ⟨((-3375, -1470, 3150),
    (1638, -4545, -366), (3066, 810, 3663)), 0, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0103 : BasePool := (.node gPool1p34_pool34Part0101
    gPool1p34_pool34Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0104 : BasePool := (.leaf ⟨((-3181, 3392, 1360),
    (-2560, -3355, 2380), (2608, 844, 3995)), 2, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0105 : BasePool := (.leaf ⟨((1075, -4400, -1720), (2672,
    2021, -3500), (3896, -172, 2875)), 2, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0106 : BasePool := (.node gPool1p34_pool34Part0104
    gPool1p34_pool34Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0107 : BasePool := (.node gPool1p34_pool34Part0103
    gPool1p34_pool34Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0108 : BasePool := (.node gPool1p34_pool34Part0100
    gPool1p34_pool34Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0109 : BasePool := (.leaf ⟨((-227, 436,
    4820), (-1564, -4573, 340), (4580, -1540, 355)), 2, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0110 : BasePool := (.leaf ⟨((-3181, 1360, 3392),
    (-2608, -3995, -844), (2560, -2380, 3355)), 3, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0111 : BasePool := (.node gPool1p34_pool34Part0109
    gPool1p34_pool34Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0112 : BasePool := (.leaf ⟨((-227, 4820, 436),
    (4580, 355, -1540), (-1564, 340, -4573)), 3, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0113 : BasePool := (.leaf ⟨((-763, -2984, -3740), (-1384,
    3763, -2720), (4580, 640, -1445)), 4, 1, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0114 : BasePool := (.node gPool1p34_pool34Part0112
    gPool1p34_pool34Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0115 : BasePool := (.node gPool1p34_pool34Part0111
    gPool1p34_pool34Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0116 : BasePool := (.leaf ⟨((-3917, 2144, 1880),
    (-256, 2917, -3860), (-2840, -3220, -2245)), 4, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0117 : BasePool := (.leaf ⟨((-3917, 1880, 2144),
    (-2840, -2245, -3220), (-256, -3860, 2917)), 4, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0118 : BasePool := (.node gPool1p34_pool34Part0116
    gPool1p34_pool34Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0119 : BasePool := (.leaf ⟨((-2885, 2380,
    3080), (-2380, 1955, -3740), (-3080, -3740, 5)), 2, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0120 : BasePool := (.leaf ⟨((-255, -4590, -1530),
    (2214, -1473, 4050), (-4302, -486, 2175)), 0, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0121 : BasePool := (.node gPool1p34_pool34Part0119
    gPool1p34_pool34Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0122 : BasePool := (.node gPool1p34_pool34Part0118
    gPool1p34_pool34Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0123 : BasePool := (.node gPool1p34_pool34Part0115
    gPool1p34_pool34Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0124 : BasePool := (.node gPool1p34_pool34Part0108
    gPool1p34_pool34Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0125 : BasePool := (.node gPool1p34_pool34Part0093
    gPool1p34_pool34Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0126 : BasePool := (.node gPool1p34_pool34Part0062
    gPool1p34_pool34Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0127 : BasePool := (.leaf ⟨((-173, 3080, 3736), (-4840,
    -5,
    -220), (-136, -3740, 3077)), 3, 2, 14,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0128 : BasePool := (.leaf ⟨((205, -2968, 3824), (3560,
    -2501, -2132), (3280, 2900, 2075)), 4, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0129 : BasePool := (.node gPool1p34_pool34Part0127
    gPool1p34_pool34Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0130 : BasePool := (.leaf ⟨((187, 4216, -2380), (-4760,
    595,
    680), (884, 2312, 4165)), 2, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0131 : BasePool := (.leaf ⟨((-207, -2826, -3930), (3090,
    -3105, 2070), (-3726, -2418, 1935)), 0, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0132 : BasePool := (.node gPool1p34_pool34Part0130
    gPool1p34_pool34Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0133 : BasePool := (.node gPool1p34_pool34Part0129
    gPool1p34_pool34Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0134 : BasePool := (.leaf ⟨((849, 3150, -3582), (4410,
    -1905, -630), (-1818, -3150, -3201)), 0, 3,
    5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0135 : BasePool := (.leaf ⟨((2885, -3080, -2380), (-3080,
    5,
    -3740), (2380, 3740, -1955)), 3, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0136 : BasePool := (.node gPool1p34_pool34Part0134
    gPool1p34_pool34Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0137 : BasePool := (.leaf ⟨((3633, -1206, 2970), (3150,
    2175, -2970), (-594, 4158, 2415)), 0, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0138 : BasePool := (.leaf ⟨((1713, -4050, 2034), (4266,
    2175, 738), (-1530, 1530, 4335)), 0, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0139 : BasePool := (.node gPool1p34_pool34Part0137
    gPool1p34_pool34Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0140 : BasePool := (.node gPool1p34_pool34Part0136
    gPool1p34_pool34Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0141 : BasePool := (.node gPool1p34_pool34Part0133
    gPool1p34_pool34Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0142 : BasePool := (.leaf ⟨((-417, 4806, 450), (4590,
    255,
    1530), (1494, 558, -4575)), 0, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0143 : BasePool := (.leaf ⟨((2385, -3714, 1998), (1530,
    -1377, -4386), (3930, 2790, 495)), 0, 5, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0144 : BasePool := (.node gPool1p34_pool34Part0142
    gPool1p34_pool34Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0145 : BasePool := (.leaf ⟨((-1741, 4112, -1880), (1360,
    -1445, -4420), (-4312, -2116, -635)), 2, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0146 : BasePool := (.leaf ⟨((4475, 472, 1796), (1400,
    2221,
    -4072), (-1220, 4280, 1915)), 3, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0147 : BasePool := (.node gPool1p34_pool34Part0145
    gPool1p34_pool34Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0148 : BasePool := (.node gPool1p34_pool34Part0144
    gPool1p34_pool34Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0149 : BasePool := (.leaf ⟨((205, 3824, -2968), (3280,
    2075,
    2900), (3560, -2132, -2501)), 4, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0150 : BasePool := (.leaf ⟨((-1285, -4580, -920), (-1180,
    -605, 4660), (-4520, 1460, -955)), 4, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0151 : BasePool := (.node gPool1p34_pool34Part0149
    gPool1p34_pool34Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0152 : BasePool := (.leaf ⟨((-179, -128, -4840), (-4000,
    -2725, 220), (-2728, 4004, -5)), 2, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0153 : BasePool := (.leaf ⟨((731, -3740, -2992), (1892,
    -2555, 3656), (-4400, -1720, 1075)), 3, 2, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0154 : BasePool := (.node gPool1p34_pool34Part0152
    gPool1p34_pool34Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0155 : BasePool := (.node gPool1p34_pool34Part0151
    gPool1p34_pool34Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0156 : BasePool := (.node gPool1p34_pool34Part0148
    gPool1p34_pool34Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0157 : BasePool := (.node gPool1p34_pool34Part0141
    gPool1p34_pool34Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0158 : BasePool := (.leaf ⟨((-179, -4840, -128), (-2728,
    -5,
    4004), (-4000, 220,
    -2725)), 3, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0159 : BasePool := (.leaf ⟨((-3077, -136, 3740), (3736,
    173,
    3080), (-220, 4840, -5)), 4,
    1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0160 : BasePool := (.node gPool1p34_pool34Part0158
    gPool1p34_pool34Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0161 : BasePool := (.leaf ⟨((-1115, -1120, 4580), (4448,
    -1811, 640), (1564, 4352, 1445)), 4,
    1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0162 : BasePool := (.leaf ⟨((973, 4664, -880), (4664,
    -773,
    1060), (880, -1060, -4645)), 4, 1, 9,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0163 : BasePool := (.node gPool1p34_pool34Part0161
    gPool1p34_pool34Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0164 : BasePool := (.node gPool1p34_pool34Part0160
    gPool1p34_pool34Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0165 : BasePool := (.leaf ⟨((1229, -3728, -2840), (2320,
    3035, -2980), (4072, -604, 2555)),
    4, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0166 : BasePool := (.leaf ⟨((1229, -2840, -3728), (4072,
    2555, -604), (2320, -2980, 3035)), 4, 2,
    10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0167 : BasePool := (.node gPool1p34_pool34Part0165
    gPool1p34_pool34Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0168 : BasePool := (.leaf ⟨((-1115, 4580, -1120), (1564,
    1445, 4352), (4448, 640, -1811)), 4, 2,
    11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0169 : BasePool := (.leaf ⟨((493, -1360, -4624), (3440,
    3355, -620), (3376, -3220, 1307)), 4, 3, 11,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0170 : BasePool := (.node gPool1p34_pool34Part0168
    gPool1p34_pool34Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0171 : BasePool := (.node gPool1p34_pool34Part0167
    gPool1p34_pool34Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0172 : BasePool := (.node gPool1p34_pool34Part0164
    gPool1p34_pool34Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0173 : BasePool := (.leaf ⟨((581, 692, -4760), (140,
    -4795,
    -680), (-4808, -56,
    -595)), 2, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0174 : BasePool := (.leaf ⟨((-4351, -2090, 418), (418,
    95,
    4826), (-2090, 4370, 95)), 4, 3,
    11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0175 : BasePool := (.node gPool1p34_pool34Part0173
    gPool1p34_pool34Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0176 : BasePool := (.leaf ⟨((595, -4760, 680), (-3400,
    -901,
    -3332), (3400, -68, -3451)), 2, 6,
    0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0177 : BasePool := (.leaf ⟨((-2875, -3500, -1720), (3220,
    -925, -3500), (2200, -3220, 2875)), 3, 0, 13,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0178 : BasePool := (.node gPool1p34_pool34Part0176
    gPool1p34_pool34Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0179 : BasePool := (.node gPool1p34_pool34Part0175
    gPool1p34_pool34Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0180 : BasePool := (.leaf ⟨((-3475, 800, 3280), (-2720,
    2125, -3400), (-2000, -4280,
    -1075)), 2, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0181 : BasePool := (.leaf ⟨((3393, 2574, 2310), (2310,
    -4095, 1170), (2574, 282, -4095)),
    0, 1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0182 : BasePool := (.node gPool1p34_pool34Part0180
    gPool1p34_pool34Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0183 : BasePool := (.leaf ⟨((-927, -2286, 4170), (-2550,
    3825, 1530), (-4014, -1902,
    -1935)), 0, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0184 : BasePool := (.leaf ⟨((-207, -3090, -3726), (2826,
    -3105, 2418), (-3930, -2070,
    1935)), 0, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0185 : BasePool := (.node gPool1p34_pool34Part0183
    gPool1p34_pool34Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0186 : BasePool := (.node gPool1p34_pool34Part0182
    gPool1p34_pool34Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0187 : BasePool := (.node gPool1p34_pool34Part0179
    gPool1p34_pool34Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0188 : BasePool := (.node gPool1p34_pool34Part0172
    gPool1p34_pool34Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0189 : BasePool := (.node gPool1p34_pool34Part0157
    gPool1p34_pool34Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0190 : BasePool := (.leaf ⟨((3441, -3330, -738),
    (2790, 2145, 3330), (-1962, -2790, 3441)), 0, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0191 : BasePool := (.leaf ⟨((-207, 3090, 3726), (-2826,
    -3105, 2418), (3930, -2070, 1935)), 0, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0192 : BasePool := (.node gPool1p34_pool34Part0190
    gPool1p34_pool34Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0193 : BasePool := (.leaf ⟨((-1905, -2142, 3906), (630,
    -4335, -2070), (4410, -306, 1983)), 0, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0194 : BasePool := (.leaf ⟨((-635, -2180, 4280), (4156,
    1915,
    1592), (-2408, 3880, 1619)), 2, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0195 : BasePool := (.node gPool1p34_pool34Part0193
    gPool1p34_pool34Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0196 : BasePool := (.node gPool1p34_pool34Part0192
    gPool1p34_pool34Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0197 : BasePool := (.leaf ⟨((-2851, 3820, -868),
    (-3868, -2915, -124), (-620, 620, 4765)), 3, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0198 : BasePool := (.leaf ⟨((4613, -1400, -484), (-680,
    -595, -4760), (1316, 4600, -763)), 3, 3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0199 : BasePool := (.node gPool1p34_pool34Part0197
    gPool1p34_pool34Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0200 : BasePool := (.leaf ⟨((4645, 1340, -320), (-1340,
    4133, -2144), (-320, 2144, 4333)), 3, 6, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0201 : BasePool := (.leaf ⟨((805, 2240, -4220), (4480,
    1133,
    1456), (1660, -4144, -1883)), 3, 6, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0202 : BasePool := (.node gPool1p34_pool34Part0200
    gPool1p34_pool34Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0203 : BasePool := (.node gPool1p34_pool34Part0199
    gPool1p34_pool34Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0204 : BasePool := (.node gPool1p34_pool34Part0196
    gPool1p34_pool34Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0205 : BasePool := (.leaf ⟨((-2995, -3080,
    2240), (3640, -1477, 2836), (-1120, 3436, 3227)), 3, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0206 : BasePool := (.leaf ⟨((-805, 4720, 740),
    (1360, -493, 4624), (4580, 976, -1243)), 3, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0207 : BasePool := (.node gPool1p34_pool34Part0205
    gPool1p34_pool34Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0208 : BasePool := (.leaf ⟨((1925, 1084, -4312),
    (4220, -1925, 1400), (-1400, -4312, -1709)), 3, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0209 : BasePool := (.leaf ⟨((-3155, 1880, 3160),
    (-3400, -3077, -1564), (1400, -3236, 3323)), 3, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0210 : BasePool := (.node gPool1p34_pool34Part0208
    gPool1p34_pool34Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0211 : BasePool := (.node gPool1p34_pool34Part0207
    gPool1p34_pool34Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0212 : BasePool := (.leaf ⟨((-2765,
    -2896, 2728), (-880, 3685, 3020), (-3880, 1228, -2629)), 3, 6, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0213 : BasePool := (.leaf ⟨((3355, 3440,
    620), (3472, -3379, -40), (404, 472, -4805)), 4, 1, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0214 : BasePool := (.node gPool1p34_pool34Part0212
    gPool1p34_pool34Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0215 : BasePool := (.leaf ⟨((-2693, -3640,
    1724), (-2600, 3155, 2600), (-3076, 520, -3707)), 4, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0216 : BasePool := (.leaf ⟨((3995, -2720, 340),
    (224, -275, -4832), (2732, 4000, -101)), 4, 3, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0217 : BasePool := (.node gPool1p34_pool34Part0215
    gPool1p34_pool34Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0218 : BasePool := (.node gPool1p34_pool34Part0214
    gPool1p34_pool34Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0219 : BasePool := (.node gPool1p34_pool34Part0211
    gPool1p34_pool34Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0220 : BasePool := (.node gPool1p34_pool34Part0204
    gPool1p34_pool34Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0221 : BasePool := (.leaf ⟨((-255, -4590, 1530), (3978,
    -1071, -2550), (2754, 1122, 3825)), 0, 1, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0222 : BasePool := (.leaf ⟨((-4315, -880, 2020), (1936,
    -3635, 2552), (1052, 3080, 3589)), 2, 3, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0223 : BasePool := (.node gPool1p34_pool34Part0221
    gPool1p34_pool34Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0224 : BasePool := (.leaf ⟨((-2875, 3220, 2200), (3476,
    3355, -368), (-1768, 1360, -4301)), 4, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0225 : BasePool := (.leaf ⟨((-1619, 4280, -1592), (-2408,
    635, 4156), (3880, 2180, 1915)), 3, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0226 : BasePool := (.node gPool1p34_pool34Part0224
    gPool1p34_pool34Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0227 : BasePool := (.node gPool1p34_pool34Part0223
    gPool1p34_pool34Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0228 : BasePool := (.leaf ⟨((91, 2000, -4412), (-4688,
    -1075, -584), (-1220, 4280, 1915)), 3, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0229 : BasePool := (.leaf ⟨((255, -4590, -1530), (1530,
    -1377, 4386), (-4590, -714, 1377)), 0, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0230 : BasePool := (.node gPool1p34_pool34Part0228
    gPool1p34_pool34Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0231 : BasePool := (.leaf ⟨((4497, 450, -1746), (954,
    -4575,
    1278), (-1530, -1530, -4335)), 0, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0232 : BasePool := (.leaf ⟨((849,
    4770, 18), (1530, -255, -4590), (-4518, 810, -1551)), 0, 3, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0233 : BasePool := (.node gPool1p34_pool34Part0231
    gPool1p34_pool34Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0234 : BasePool := (.node gPool1p34_pool34Part0230
    gPool1p34_pool34Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0235 : BasePool := (.node gPool1p34_pool34Part0227
    gPool1p34_pool34Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0236 : BasePool := (.leaf ⟨((95, -4826, -418), (-4370,
    95,
    -2090), (2090, 418, -4351)), 3, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0237 : BasePool := (.leaf ⟨((1647, -4146, 1890), (-4410,
    -945, 1770), (-1146, -2322, -4095)), 0, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0238 : BasePool := (.node gPool1p34_pool34Part0236
    gPool1p34_pool34Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0239 : BasePool := (.leaf ⟨((3475, -3280, -800), (-2000,
    -1075, -4280), (2720, 3400, -2125)), 3, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0240 : BasePool := (.leaf ⟨((207, 3726, 3090), (3930,
    -1935,
    2070), (2826, 2418, -3105)), 0, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0241 : BasePool := (.node gPool1p34_pool34Part0239
    gPool1p34_pool34Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0242 : BasePool := (.node gPool1p34_pool34Part0238
    gPool1p34_pool34Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0243 : BasePool := (.leaf ⟨((495, 4230, 2310), (4818,
    -495,
    -126), (126, 2310, -4257)), 0, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0244 : BasePool := (.leaf ⟨((3393, -2574, -2310), (-2310,
    -4095, 1170), (-2574, 282, -4095)), 0, 4, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0245 : BasePool := (.node gPool1p34_pool34Part0243
    gPool1p34_pool34Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0246 : BasePool := (.leaf ⟨((207, -3726, -3090), (-3930,
    -1935, 2070), (-2826, 2418, -3105)), 0, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0247 : BasePool := (.leaf ⟨((4613, -484, -1400), (1316,
    -763, 4600), (-680, -4760, -595)), 2, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0248 : BasePool := (.node gPool1p34_pool34Part0246
    gPool1p34_pool34Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0249 : BasePool := (.node gPool1p34_pool34Part0245
    gPool1p34_pool34Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0250 : BasePool := (.node gPool1p34_pool34Part0242
    gPool1p34_pool34Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0251 : BasePool := (.node gPool1p34_pool34Part0235
    gPool1p34_pool34Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0252 : BasePool := (.node gPool1p34_pool34Part0220
    gPool1p34_pool34Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0253 : BasePool := (.node gPool1p34_pool34Part0189
    gPool1p34_pool34Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0254 : BasePool := (.node gPool1p34_pool34Part0126
    gPool1p34_pool34Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0255 : BasePool := (.leaf ⟨((4645, -320, 1340), (320,
    -4333,
    -2144), (1340, 2144, -4133)), 2, 5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0256 : BasePool := (.leaf ⟨((4685, -256, -1208), (-1120,
    1115, -4580),
    (520, 4708, 1019)), 2, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0257 : BasePool := (.node gPool1p34_pool34Part0255
    gPool1p34_pool34Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0258 : BasePool := (.leaf ⟨((1925, -4312, 1084), (-1400,
    -1709, -4312),
    (4220, 1400, -1925)), 2, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0259 : BasePool := (.leaf ⟨((4445, -1780, -740), (740,
    3293,
    -3476), (1780,
    3076, 3293)), 2, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0260 : BasePool := (.node gPool1p34_pool34Part0258
    gPool1p34_pool34Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0261 : BasePool := (.node gPool1p34_pool34Part0257
    gPool1p34_pool34Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0262 : BasePool := (.leaf ⟨((2765, -2728, 2896), (3880,
    2629, -1228),
    (-880, 3020, 3685)), 2, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0263 : BasePool := (.leaf ⟨((-635, 4280, -2180), (2408,
    -1619, -3880),
    (-4156, -1592, -1915)), 3, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0264 : BasePool := (.node gPool1p34_pool34Part0262
    gPool1p34_pool34Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0265 : BasePool := (.leaf ⟨((2845, 212, 3916), (3740,
    1309,
    -2788),
    (-1180, 4660, 605)), 3, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0266 : BasePool := (.leaf ⟨((-1699, -4532, 220), (-1540,
    355, -4580), (4268,
    -1676, -1565)), 4, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0267 : BasePool := (.node gPool1p34_pool34Part0265
    gPool1p34_pool34Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0268 : BasePool := (.node gPool1p34_pool34Part0264
    gPool1p34_pool34Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0269 : BasePool := (.node gPool1p34_pool34Part0261
    gPool1p34_pool34Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0270 : BasePool := (.leaf ⟨((-539, 2060, 4352), (-4748,
    -955, -136), (800, -4280, 2125)), 4, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0271 : BasePool := (.leaf ⟨((3995, 340, -2720), (-2732,
    101,
    -4000), (-224, 4832, 275)), 4, 4, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0272 : BasePool := (.node gPool1p34_pool34Part0270
    gPool1p34_pool34Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0273 : BasePool := (.leaf ⟨((2693, -1724, 3640), (-3076,
    -3707, 520), (2600, -2600, -3155)), 4, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0274 : BasePool := (.leaf ⟨((-605, -4804, -172), (1580,
    -35,
    -4580), (4540, -628, 1571)), 4, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0275 : BasePool := (.node gPool1p34_pool34Part0273
    gPool1p34_pool34Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0276 : BasePool := (.node gPool1p34_pool34Part0272
    gPool1p34_pool34Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0277 : BasePool := (.leaf ⟨((3451, -68, -3400), (3332,
    -901, 3400), (-680, -4760, -595)), 2, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0278 : BasePool := (.leaf ⟨((-2565, 2280, -3420), (-4104,
    -1197,
    2280), (228, 4104, 2565)), 0, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0279 : BasePool := (.node gPool1p34_pool34Part0277
    gPool1p34_pool34Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0280 : BasePool := (.leaf ⟨((2555, -3620, 1960), (2980,
    35,
    -3820), (2840, 3220, 2245)), 4, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0281 : BasePool := (.leaf ⟨((-4315, 2020, -880), (-1052,
    -3589,
    -3080), (-1936, -2552, 3635)), 3, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0282 : BasePool := (.node gPool1p34_pool34Part0280
    gPool1p34_pool34Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0283 : BasePool := (.node gPool1p34_pool34Part0279
    gPool1p34_pool34Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0284 : BasePool := (.node gPool1p34_pool34Part0276
    gPool1p34_pool34Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0285 : BasePool := (.node gPool1p34_pool34Part0269
    gPool1p34_pool34Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0286 : BasePool := (.leaf ⟨((-2875,
    2200, 3220), (1768, 4301, -1360), (-3476, 368, -3355)), 4, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0287 : BasePool := (.leaf ⟨((-1619, -1592,
    4280), (-3880, -1915, -2180), (2408, -4156, -635)), 2, 1, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0288 : BasePool := (.node gPool1p34_pool34Part0286
    gPool1p34_pool34Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0289 : BasePool := (.leaf ⟨((1647,
    4146, -1890), (4410, -945, 1770), (1146, -2322, -4095)), 0, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0290 : BasePool := (.leaf ⟨((-485, -3980,
    2720), (-2828, -1979, -3400), (3904, -1928, -2125)), 2, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0291 : BasePool := (.node gPool1p34_pool34Part0289
    gPool1p34_pool34Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0292 : BasePool := (.node gPool1p34_pool34Part0288
    gPool1p34_pool34Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0293 : BasePool := (.leaf ⟨((1285, 4324, -1768), (-4580,
    805, -1360), (-920, 2032, 4301)), 2, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0294 : BasePool := (.leaf ⟨((4335,
    -306, -2142), (-1530, -3825, -2550), (-1530, 2958, -3519)), 0, 6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0295 : BasePool := (.node gPool1p34_pool34Part0293
    gPool1p34_pool34Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0296 : BasePool := (.leaf ⟨((3519, 2958, 1530), (-2550,
    3825, -1530), (-2142, 306, 4335)), 0, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0297 : BasePool := (.leaf ⟨((-3439, 2698, -2090), (-3230,
    -1615, 3230), (1102, 3686, 2945)), 4, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0298 : BasePool := (.node gPool1p34_pool34Part0296
    gPool1p34_pool34Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0299 : BasePool := (.node gPool1p34_pool34Part0295
    gPool1p34_pool34Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0300 : BasePool := (.node gPool1p34_pool34Part0292
    gPool1p34_pool34Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0301 : BasePool := (.leaf ⟨((1955, 4420, 340), (340, 221,
    -4828), (-4420, 1972, -221)), 4, 6, 0,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0302 : BasePool := (.leaf ⟨((605, 1580, -4540), (3020,
    -3685, -880), (-3740, -2720, -1445)), 1, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0303 : BasePool := (.node gPool1p34_pool34Part0301
    gPool1p34_pool34Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0304 : BasePool := (.leaf ⟨((1925, 1400, -4220), (1720,
    -4475, -700), (-4100, -1220, -2275)), 2, 0, 10,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0305 : BasePool := (.leaf ⟨((-1445, -2720, 3740), (-880,
    -3685, -3020), (4540, -1580, 605)), 2, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0306 : BasePool := (.node gPool1p34_pool34Part0304
    gPool1p34_pool34Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0307 : BasePool := (.node gPool1p34_pool34Part0303
    gPool1p34_pool34Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0308 : BasePool := (.leaf ⟨((-4095, 1146, 2322), (-1890,
    1647, -4146), (-1770, -4410, -945)), 0, 6,
    6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0309 : BasePool := (.leaf ⟨((3995, -2380, -1360), (-980,
    -3485, 3220), (-2560, -2380, -3355)), 1, 0, 3,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0310 : BasePool := (.node gPool1p34_pool34Part0308
    gPool1p34_pool34Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0311 : BasePool := (.leaf ⟨((-3995, -2720, 340), (-80,
    -485,
    -4820), (2740, -3980, 355)), 1, 0, 8,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0312 : BasePool := (.leaf ⟨((-485, -80, 4820), (-2720,
    -3995, -340), (3980, -2740, 355)), 2, 0, 16,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0313 : BasePool := (.node gPool1p34_pool34Part0311
    gPool1p34_pool34Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0314 : BasePool := (.node gPool1p34_pool34Part0310
    gPool1p34_pool34Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0315 : BasePool := (.node gPool1p34_pool34Part0307
    gPool1p34_pool34Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0316 : BasePool := (.node gPool1p34_pool34Part0300
    gPool1p34_pool34Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0317 : BasePool := (.node gPool1p34_pool34Part0285
    gPool1p34_pool34Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0318 : BasePool := (.leaf ⟨((4805, 340, -520), (340,
    1955,
    4420),
    (520, -4420, 1915)), 3, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0319 : BasePool := (.leaf ⟨((4113, 234, 2550), (-690,
    -4545,
    1530), (2466,
    -1662, -3825)), 0, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0320 : BasePool := (.node gPool1p34_pool34Part0318
    gPool1p34_pool34Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0321 : BasePool := (.leaf ⟨((-4335, -1530, -1530),
    (-1278,
    4575, -954),
    (1746, -450, -4497)), 0, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0322 : BasePool := (.leaf ⟨((1905, 630, -4410), (-2142,
    4335, -306), (3906,
    2070, 1983)), 0, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0323 : BasePool := (.node gPool1p34_pool34Part0321
    gPool1p34_pool34Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0324 : BasePool := (.node gPool1p34_pool34Part0320
    gPool1p34_pool34Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0325 : BasePool := (.leaf ⟨((2079, 1470, -4122), (4230,
    495,
    2310),
    (1122, -4590, -1071)), 0, 3, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0326 : BasePool := (.leaf ⟨((-1551, -4482, -990), (-1782,
    1551, -4230),
    (4230, -990, -2145)), 0, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0327 : BasePool := (.node gPool1p34_pool34Part0325
    gPool1p34_pool34Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0328 : BasePool := (.leaf ⟨((-4095, -1890, -1770),
    (-1146,
    -1647,
    4410), (-2322, 4146, 945)), 0, 4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0329 : BasePool := (.leaf ⟨((-2847, 1746, 3510), (2790,
    -2145, 3330),
    (2754, 3978, 255)), 0, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0330 : BasePool := (.node gPool1p34_pool34Part0328
    gPool1p34_pool34Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0331 : BasePool := (.node gPool1p34_pool34Part0327
    gPool1p34_pool34Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0332 : BasePool := (.node gPool1p34_pool34Part0324
    gPool1p34_pool34Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0333 : BasePool := (.leaf ⟨((-4095, 2574, -282),
    (2310, 3393, -2574), (-1170, -2310, -4095)), 0, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0334 : BasePool := (.leaf ⟨((-4545, 690, -1530), (-234,
    4113, 2550), (1662, 2466, -3825)), 0, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0335 : BasePool := (.node gPool1p34_pool34Part0333
    gPool1p34_pool34Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0336 : BasePool := (.leaf ⟨((1071, -1122, -4590), (-378,
    4671, -1230), (4710, 630, 945)), 0, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0337 : BasePool := (.leaf ⟨((2847, 2790, 2754), (-1746,
    -2145,
    3978), (3510, -3330, -255)), 0, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0338 : BasePool := (.node gPool1p34_pool34Part0336
    gPool1p34_pool34Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0339 : BasePool := (.node gPool1p34_pool34Part0335
    gPool1p34_pool34Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0340 : BasePool := (.leaf ⟨((2961, 1902, -3330), (3402,
    639, 3390), (1770, -4410, -945)), 0, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0341 : BasePool := (.leaf ⟨((945, 4698, -714), (-1230,
    945,
    4590), (4590, -714, 1377)), 0, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0342 : BasePool := (.node gPool1p34_pool34Part0340
    gPool1p34_pool34Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0343 : BasePool := (.leaf ⟨((1955, 3740, -2380), (-1012,
    2909,
    3740), (4316, -1012, 1955)), 1, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0344 : BasePool := (.leaf ⟨((-2963, -3584, 1360), (1984,
    37,
    4420),
    (-3280, 3260, 1445)), 1, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0345 : BasePool := (.node gPool1p34_pool34Part0343
    gPool1p34_pool34Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0346 : BasePool := (.node gPool1p34_pool34Part0342
    gPool1p34_pool34Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0347 : BasePool := (.node gPool1p34_pool34Part0339
    gPool1p34_pool34Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0348 : BasePool := (.node gPool1p34_pool34Part0332
    gPool1p34_pool34Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0349 : BasePool := (.leaf ⟨((-3685, 2720,
    1580), (-1888, -3859, 2240), (2516, 1088, 3995)), 1, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0350 : BasePool := (.leaf ⟨((-3491, -3188, 1060),
    (-3260, 2845, -2180), (812, -2284, -4195)), 1, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0351 : BasePool := (.node gPool1p34_pool34Part0349
    gPool1p34_pool34Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0352 : BasePool := (.leaf ⟨((163, -1316,
    4660), (1684, 4387, 1180), (-4540, 1580, 605)), 1, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0353 : BasePool := (.leaf ⟨((827, 4760, -364),
    (-1400, 595, 4600), (4564, -680, 1477)), 1, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0354 : BasePool := (.node gPool1p34_pool34Part0352
    gPool1p34_pool34Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0355 : BasePool := (.node gPool1p34_pool34Part0351
    gPool1p34_pool34Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0356 : BasePool := (.leaf ⟨((485, 980,
    -4720), (-2516, -3995, -1088), (-4112, 2560, 109)), 1, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0357 : BasePool := (.leaf ⟨((3997, 2620, 796),
    (2060, -3805, 2180), (1804, -1460, -4253)), 1, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0358 : BasePool := (.node gPool1p34_pool34Part0356
    gPool1p34_pool34Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0359 : BasePool := (.leaf ⟨((-1883, -4220,
    1456), (-1660, -805, -4480), (4144, -2240, -1133)), 1, 2, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0360 : BasePool := (.leaf ⟨((-1699, -1540,
    4268), (4532, -355, 1676), (-220, 4580, 1565)), 1, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0361 : BasePool := (.node gPool1p34_pool34Part0359
    gPool1p34_pool34Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0362 : BasePool := (.node gPool1p34_pool34Part0358
    gPool1p34_pool34Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0363 : BasePool := (.node gPool1p34_pool34Part0355
    gPool1p34_pool34Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0364 : BasePool := (.leaf ⟨((-1627, -4420, 1136), (-4540,
    1445, -880), (464, -1360, -4627)), 1, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0365 : BasePool := (.leaf ⟨((3043, 2380, -2924), (2180,
    1955, 3860), (3076, -3740, 157)), 1, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0366 : BasePool := (.node gPool1p34_pool34Part0364
    gPool1p34_pool34Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0367 : BasePool := (.leaf ⟨((4741, 700, 712), (-388,
    4475,
    -1816), (-920, 1720, 4435)), 1, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0368 : BasePool := (.leaf ⟨((4499,
    1760, 368), (1568, -3355, -3124), (-880, 3020, -3685)), 1, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0369 : BasePool := (.node gPool1p34_pool34Part0367
    gPool1p34_pool34Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0370 : BasePool := (.node gPool1p34_pool34Part0366
    gPool1p34_pool34Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0371 : BasePool := (.leaf ⟨((4709, 1088, -340), (-1120,
    4685, -520), (212, 584, 4805)), 1, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0372 : BasePool := (.leaf ⟨((-1363,
    -1816, 4280), (-4216, 2363, -340), (-1960, -3820, -2245)), 1, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0373 : BasePool := (.node gPool1p34_pool34Part0371
    gPool1p34_pool34Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0374 : BasePool := (.leaf ⟨((4763, 116, -880), (884,
    -187,
    4760), (80, -4840, -205)), 1, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0375 : BasePool := (.leaf ⟨((1309,
    2788, -3740), (-2420, -2915, -3020), (-3988, 2684, 605)), 1, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0376 : BasePool := (.node gPool1p34_pool34Part0374
    gPool1p34_pool34Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0377 : BasePool := (.node gPool1p34_pool34Part0373
    gPool1p34_pool34Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0378 : BasePool := (.node gPool1p34_pool34Part0370
    gPool1p34_pool34Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0379 : BasePool := (.node gPool1p34_pool34Part0363
    gPool1p34_pool34Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0380 : BasePool := (.node gPool1p34_pool34Part0348
    gPool1p34_pool34Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0381 : BasePool := (.node gPool1p34_pool34Part0317
    gPool1p34_pool34Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0382 : BasePool := (.leaf ⟨((-493, -3376, 3440), (-4624,
    1307, 620), (-1360, -3220,
    -3355)), 1, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0383 : BasePool := (.leaf ⟨((-4195, 2420, 140), (1060,
    2083,
    -4244), (-2180, -3644,
    -2333)), 1, 6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0384 : BasePool := (.node gPool1p34_pool34Part0382
    gPool1p34_pool34Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0385 : BasePool := (.leaf ⟨((-2405, -3476, 2368), (620,
    2405, 4160), (-4160, 2368,
    -749)), 1, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0386 : BasePool := (.leaf ⟨((3245, 3560, 520), (-3272,
    2629,
    2420), (1496, -1972, 4165)),
    2, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0387 : BasePool := (.node gPool1p34_pool34Part0385
    gPool1p34_pool34Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0388 : BasePool := (.node gPool1p34_pool34Part0384
    gPool1p34_pool34Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0389 : BasePool := (.leaf ⟨((4835, -220, 220), (308,
    3869,
    -2900), (-44, 2908,
    3875)), 2, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0390 : BasePool := (.leaf ⟨((-2245, -1960, 3820), (872,
    -4429, -1760), (4204, -128, 2405)),
    2, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0391 : BasePool := (.node gPool1p34_pool34Part0389
    gPool1p34_pool34Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0392 : BasePool := (.leaf ⟨((1309, 4012, -2380), (700,
    2275,
    4220), (4612, -1484, 35)), 2,
    1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0393 : BasePool := (.leaf ⟨((-3859, 1088, -2720), (-320,
    4315, 2180), (2912, 1916, -3365)), 2, 1, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0394 : BasePool := (.node gPool1p34_pool34Part0392
    gPool1p34_pool34Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0395 : BasePool := (.node gPool1p34_pool34Part0391
    gPool1p34_pool34Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0396 : BasePool := (.node gPool1p34_pool34Part0388
    gPool1p34_pool34Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0397 : BasePool := (.leaf ⟨((-1573, -964, 4480), (-2236,
    -3973, -1640), (4000,
    -2600, 845)), 2, 1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0398 : BasePool := (.leaf ⟨((187, 4216, -2380), (-3784,
    1613, 2560), (3020, 1760,
    3355)), 2, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0399 : BasePool := (.node gPool1p34_pool34Part0397
    gPool1p34_pool34Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0400 : BasePool := (.leaf ⟨((-4603, -220, -1496), (220,
    4645, -1360), (1496,
    -1360, -4403)), 2, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0401 : BasePool := (.leaf ⟨((-4195, -2380, 460), (1564,
    -1955, 4148), (-1852, 3740,
    2461)), 2, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0402 : BasePool := (.node gPool1p34_pool34Part0400
    gPool1p34_pool34Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0403 : BasePool := (.node gPool1p34_pool34Part0399
    gPool1p34_pool34Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0404 : BasePool := (.leaf ⟨((-3181, -1360, -3392), (2608,
    -3995, -844),
    (-2560, -2380, 3355)), 2, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0405 : BasePool := (.leaf ⟨((-4165, -2380, -680), (-1036,
    2885, -3752),
    (2248, -3080, -2989)), 2, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0406 : BasePool := (.node gPool1p34_pool34Part0404
    gPool1p34_pool34Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0407 : BasePool := (.leaf ⟨((-251, 4060, -2632), (868,
    -2555, -4024),
    (-4760, -680, -595)), 2, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0408 : BasePool := (.leaf ⟨((-3269, -1580, -3208), (1108,
    3685, -2944),
    (3400, -2720, -2125)), 2, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0409 : BasePool := (.node gPool1p34_pool34Part0407
    gPool1p34_pool34Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0410 : BasePool := (.node gPool1p34_pool34Part0406
    gPool1p34_pool34Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0411 : BasePool := (.node gPool1p34_pool34Part0403
    gPool1p34_pool34Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0412 : BasePool := (.node gPool1p34_pool34Part0396
    gPool1p34_pool34Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0413 : BasePool := (.leaf ⟨((2333, 2180,
    -3644), (-140, 4195, 2420), (4244, -1060, 2083)), 2, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0414 : BasePool := (.leaf ⟨((-179, 4000, -2728),
    (-128, 2725, 4004), (4840, 220, 5)), 2, 3, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0415 : BasePool := (.node gPool1p34_pool34Part0413
    gPool1p34_pool34Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0416 : BasePool := (.leaf ⟨((1819, 4480, 308), (3808,
    -1715, 2456), (2380, -680, -4165)), 2, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0417 : BasePool := (.leaf ⟨((1819, 3808, -2380), (4480,
    -1715,
    680), (-308, -2456, -4165)), 2, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0418 : BasePool := (.node gPool1p34_pool34Part0416
    gPool1p34_pool34Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0419 : BasePool := (.node gPool1p34_pool34Part0415
    gPool1p34_pool34Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0420 : BasePool := (.leaf ⟨((-3685, 1580, -2720),
    (-1108, 3269, 3400), (2944, 3208, -2125)), 2, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0421 : BasePool := (.leaf ⟨((-2797, -3904, 640), (-3904,
    2597, -1220), (640, -1220, -4645)), 2, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0422 : BasePool := (.node gPool1p34_pool34Part0420
    gPool1p34_pool34Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0423 : BasePool := (.leaf ⟨((4301, -1768, 1360),
    (-2200, -2875, 3220), (-368, -3476, -3355)), 2, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0424 : BasePool := (.leaf ⟨((-805, -1660, 4480),
    (3332, -3451, -680), (3424, 2968, 1715)), 2, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0425 : BasePool := (.node gPool1p34_pool34Part0423
    gPool1p34_pool34Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0426 : BasePool := (.node gPool1p34_pool34Part0422
    gPool1p34_pool34Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0427 : BasePool := (.node gPool1p34_pool34Part0419
    gPool1p34_pool34Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0428 : BasePool := (.leaf ⟨((-4445, -476, 1868), (-980,
    -3485, -3220), (1660, -3332, 3101)), 2, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0429 : BasePool := (.leaf ⟨((-3485, -3332, 476), (-980,
    349,
    -4732), (3220, -3500, -925)), 2, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0430 : BasePool := (.node gPool1p34_pool34Part0428
    gPool1p34_pool34Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0431 : BasePool := (.leaf ⟨((-4645, 1220, 640), (-1220,
    -2597, -3904), (-640, -3904, 2797)), 2, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0432 : BasePool := (.leaf ⟨((805, -1360, -4580), (-2032,
    -4301, 920), (-4324, 1768, -1285)), 3, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0433 : BasePool := (.node gPool1p34_pool34Part0431
    gPool1p34_pool34Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0434 : BasePool := (.node gPool1p34_pool34Part0430
    gPool1p34_pool34Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0435 : BasePool := (.leaf ⟨((-1307, -3376, 3220), (-4624,
    493, -1360), (620, -3440, -3355)), 3, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0436 : BasePool := (.leaf ⟨((-4421, 872, 1780), (-200,
    -4525, 1720), (1972, 1496, 4165)), 3, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0437 : BasePool := (.node gPool1p34_pool34Part0435
    gPool1p34_pool34Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0438 : BasePool := (.leaf ⟨((-4499, 1568, 880), (1760,
    3355,
    3020), (368, 3124, -3685)), 3, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0439 : BasePool := (.leaf ⟨((3101, 868, 3620), (3500,
    925,
    -3220), (-1268, 4676, -35)), 3, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0440 : BasePool := (.node gPool1p34_pool34Part0438
    gPool1p34_pool34Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0441 : BasePool := (.node gPool1p34_pool34Part0437
    gPool1p34_pool34Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0442 : BasePool := (.node gPool1p34_pool34Part0434
    gPool1p34_pool34Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0443 : BasePool := (.node gPool1p34_pool34Part0427
    gPool1p34_pool34Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0444 : BasePool := (.node gPool1p34_pool34Part0412
    gPool1p34_pool34Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0445 : BasePool := (.leaf ⟨((2221, -472, -4280), (1400,
    -4475, 1220), (-4072, -1796,
    -1915)), 3, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0446 : BasePool := (.leaf ⟨((2075, 4000, -1780), (352,
    1811,
    4480), (4364, -2048, 485)),
    3, 1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0447 : BasePool := (.node gPool1p34_pool34Part0445
    gPool1p34_pool34Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0448 : BasePool := (.leaf ⟨((-4435, 520, 1880), (1768,
    -901,
    4420), (824, 4732, 635)), 3,
    1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0449 : BasePool := (.leaf ⟨((221, 4828, -340), (3820, 35,
    2980), (2972, -404, -3805)), 3, 1, 10,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0450 : BasePool := (.node gPool1p34_pool34Part0448
    gPool1p34_pool34Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0451 : BasePool := (.node gPool1p34_pool34Part0447
    gPool1p34_pool34Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0452 : BasePool := (.leaf ⟨((4667, 340, 1256), (-980,
    3995,
    2560), (-856, -2720, 3917)), 3,
    2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0453 : BasePool := (.leaf ⟨((3475, 2720, -2000), (2144,
    -3995, -1708), (-2608, 340, -4069)), 3, 2, 2,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0454 : BasePool := (.node gPool1p34_pool34Part0452
    gPool1p34_pool34Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0455 : BasePool := (.leaf ⟨((2075, 1780, -4000), (-884,
    -4165, -2312), (-4288, 1720, -1459)), 3, 2,
    5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0456 : BasePool := (.leaf ⟨((493, -1360, 4624), (4720,
    -805,
    -740), (976, 4580, 1243)), 3, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0457 : BasePool := (.node gPool1p34_pool34Part0455
    gPool1p34_pool34Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0458 : BasePool := (.node gPool1p34_pool34Part0454
    gPool1p34_pool34Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0459 : BasePool := (.node gPool1p34_pool34Part0451
    gPool1p34_pool34Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0460 : BasePool := (.leaf ⟨((4195, 2420, -140), (-1796,
    2915, -3428), (-1628, 3020, 3421)),
    3, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0461 : BasePool := (.leaf ⟨((-1955, -1780, 4060), (1564,
    3875, 2452), (-4148, 2300, -989)), 3, 2,
    17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0462 : BasePool := (.node gPool1p34_pool34Part0460
    gPool1p34_pool34Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0463 : BasePool := (.leaf ⟨((-4091, -1180, -2312),
    (-2012,
    -1285, 4216), (-1640, 4520, 595)), 3,
    3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0464 : BasePool := (.leaf ⟨((2149, -2380, -3632), (-1868,
    -4165, 1624), (-3920, 680, -2765)), 3, 3, 2,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0465 : BasePool := (.node gPool1p34_pool34Part0463
    gPool1p34_pool34Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0466 : BasePool := (.node gPool1p34_pool34Part0462
    gPool1p34_pool34Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0467 : BasePool := (.leaf ⟨((173, -4520, 1736), (4280,
    955,
    2060), (-2264, 1460, 4027)), 3,
    3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0468 : BasePool := (.leaf ⟨((3749, -80, 3068), (-2032,
    3565,
    2576), (-2300, -3280, 2725)), 3, 3, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0469 : BasePool := (.node gPool1p34_pool34Part0467
    gPool1p34_pool34Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0470 : BasePool := (.leaf ⟨((-3917, 1880, -2144), (-2840,
    -2245, 3220), (256, 3860, 2917)), 3, 3,
    11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0471 : BasePool := (.leaf ⟨((-4525, 1720, 200), (1256,
    2875,
    3692), (1192, 3500, -3131)), 3, 3, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0472 : BasePool := (.node gPool1p34_pool34Part0470
    gPool1p34_pool34Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0473 : BasePool := (.node gPool1p34_pool34Part0469
    gPool1p34_pool34Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0474 : BasePool := (.node gPool1p34_pool34Part0466
    gPool1p34_pool34Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0475 : BasePool := (.node gPool1p34_pool34Part0459
    gPool1p34_pool34Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0476 : BasePool := (.leaf ⟨((-4069, -2000, -1708), (2608,
    -3475, -2144),
    (-340, -2720, 3995)), 3, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0477 : BasePool := (.leaf ⟨((485, 2956, -3808), (-3980,
    2405, 1360), (2720,
    2992, 2669)), 3, 6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0478 : BasePool := (.node gPool1p34_pool34Part0476
    gPool1p34_pool34Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0479 : BasePool := (.leaf ⟨((4645, -220, 1360), (220,
    -4603,
    -1496), (1360,
    1496, -4403)), 3, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0480 : BasePool := (.leaf ⟨((-2875, 1768, 3476), (2200,
    4301, -368), (-3220, 1360,
    -3355)), 3, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0481 : BasePool := (.node gPool1p34_pool34Part0479
    gPool1p34_pool34Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0482 : BasePool := (.node gPool1p34_pool34Part0478
    gPool1p34_pool34Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0483 : BasePool := (.leaf ⟨((-3155, 3224, 1768), (-520,
    1915, -4420),
    (-3640, -3068, -901)), 3, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0484 : BasePool := (.leaf ⟨((-3875, -2188, -1916), (2300,
    -4259, 212),
    (-1780, -740, 4445)), 3, 6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0485 : BasePool := (.node gPool1p34_pool34Part0483
    gPool1p34_pool34Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0486 : BasePool := (.leaf ⟨((-605, -4804, 172), (1580,
    -35,
    4580),
    (-4540, 628, 1571)), 3, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0487 : BasePool := (.leaf ⟨((2405, -1760, -3820), (4000,
    -403, 2704), (-1300,
    -4496, 1253)), 3, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0488 : BasePool := (.node gPool1p34_pool34Part0486
    gPool1p34_pool34Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0489 : BasePool := (.node gPool1p34_pool34Part0485
    gPool1p34_pool34Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0490 : BasePool := (.node gPool1p34_pool34Part0482
    gPool1p34_pool34Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0491 : BasePool := (.leaf ⟨((595, -4024, 2632), (680,
    -2555, -4060), (4760, 868, 251)), 3, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0492 : BasePool := (.leaf ⟨((-2363, -2284, 3560), (2516,
    -4037,
    -920), (3400, 1400, 3155)), 4, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0493 : BasePool := (.node gPool1p34_pool34Part0491
    gPool1p34_pool34Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0494 : BasePool := (.leaf ⟨((-4573, 1036, -1220), (1564,
    3677,
    -2740), (340, -2980, -3805)), 4, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0495 : BasePool := (.leaf ⟨((1925, 1720, -4100), (-4216,
    2125,
    -1088), (1412, 4000, 2341)), 4, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0496 : BasePool := (.node gPool1p34_pool34Part0494
    gPool1p34_pool34Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0497 : BasePool := (.node gPool1p34_pool34Part0493
    gPool1p34_pool34Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0498 : BasePool := (.leaf ⟨((4741, -700, -712), (388,
    4475, -1816), (920, 1720, 4435)), 4, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0499 : BasePool := (.leaf ⟨((3589, 3080, 1052), (-2552,
    3635,
    -1936), (-2020, 880, 4315)), 4, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0500 : BasePool := (.node gPool1p34_pool34Part0498
    gPool1p34_pool34Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0501 : BasePool := (.leaf ⟨((-157, -2180, 4324), (3700,
    -2845,
    -1300), (3124, 3260, 1757)), 4, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0502 : BasePool := (.leaf ⟨((-1445, 2720, 3740), (3104,
    3475, -1328),
    (-3428, 2000, -2779)), 4, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0503 : BasePool := (.node gPool1p34_pool34Part0501
    gPool1p34_pool34Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0504 : BasePool := (.node gPool1p34_pool34Part0500
    gPool1p34_pool34Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0505 : BasePool := (.node gPool1p34_pool34Part0497
    gPool1p34_pool34Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0506 : BasePool := (.node gPool1p34_pool34Part0490
    gPool1p34_pool34Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0507 : BasePool := (.node gPool1p34_pool34Part0475
    gPool1p34_pool34Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0508 : BasePool := (.node gPool1p34_pool34Part0444
    gPool1p34_pool34Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0509 : BasePool := (.node gPool1p34_pool34Part0381
    gPool1p34_pool34Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p34_pool34Part0510 : BasePool := (.node gPool1p34_pool34Part0254
    gPool1p34_pool34Part0509)

/-- Generated certificate root. -/
noncomputable def pool34 : BasePool := gPool1p34_pool34Part0510

theorem pool34_ok : poolValid 17 19 dirs17 dirs19 pool34 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
