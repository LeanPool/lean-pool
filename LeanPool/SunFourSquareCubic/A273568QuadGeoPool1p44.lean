/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p44 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool44` for the quad geo pool1p44 case. -/
noncomputable abbrev gPool1p44_pool44_part_0000 : BasePool := (.leaf ⟨((2245, -1880, -3860), (-4280,
    -635, -2180), (340, 4420, -1955)), 1, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0001 : BasePool := (.leaf ⟨((-3805, -2180, -2060),
    (-1220,
    -1915, 4280), (-2740, 3880, 955)), 4, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0002 : BasePool := (.node gPool1p44_pool44_part_0000
    gPool1p44_pool44_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0003 : BasePool := (.leaf ⟨((2385, 3714, 1998), (-1530,
    -1377, 4386), (3930, -2790, 495)), 0, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0004 : BasePool := (.leaf ⟨((3519, 2958, 1530), (-3258,
    3519,
    690), (-690, -1530, 4545)), 0, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0005 : BasePool := (.node gPool1p44_pool44_part_0003
    gPool1p44_pool44_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0006 : BasePool := (.node gPool1p44_pool44_part_0002
    gPool1p44_pool44_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0007 : BasePool := (.leaf ⟨((945, -714, -4698), (-4590,
    -1377, -714), (-1230, 4590, -945)), 0, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0008 : BasePool := (.leaf ⟨((1071, -4590, -1122), (2310,
    -495,
    4230), (-4122, -1470, 2079)), 0, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0009 : BasePool := (.node gPool1p44_pool44_part_0007
    gPool1p44_pool44_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0010 : BasePool := (.leaf ⟨((-3035, 2320, 2980), (-3728,
    -1229, -2840), (-604, -4072, 2555)), 1, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0011 : BasePool := (.leaf ⟨((-3077, 1564, 3400), (-3236,
    -3323, -1400), (1880, -3160, 3155)), 1, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0012 : BasePool := (.node gPool1p44_pool44_part_0010
    gPool1p44_pool44_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0013 : BasePool := (.node gPool1p44_pool44_part_0009
    gPool1p44_pool44_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0014 : BasePool := (.node gPool1p44_pool44_part_0006
    gPool1p44_pool44_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0015 : BasePool := (.leaf ⟨((4165,
    1720, 1780), (2312, -1459, -4000), (-884, 4288, -2075)), 1, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0016 : BasePool := (.leaf ⟨((1741, 3112,
    3280), (-4520, 1285, 1180), (-112, -3484, 3365)), 1, 4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0017 : BasePool := (.node gPool1p44_pool44_part_0015
    gPool1p44_pool44_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0018 : BasePool := (.leaf ⟨((1669, 508,
    -4520), (-2180, 4315, -320), (3992, 2144, 1715)), 1, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0019 : BasePool := (.leaf ⟨((3749, -2032, 2300),
    (80, -3565, -3280), (3068, 2576, -2725)), 1, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0020 : BasePool := (.node gPool1p44_pool44_part_0018
    gPool1p44_pool44_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0021 : BasePool := (.node gPool1p44_pool44_part_0017
    gPool1p44_pool44_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0022 : BasePool := (.leaf ⟨((-4645,
    -1060, -880), (1060, -773, -4664), (880, -4664, 973)), 1, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0023 : BasePool := (.leaf ⟨((-1445, -68,
    4624), (-3260, 3451, -968), (-3280, -3400, -1075)), 1, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0024 : BasePool := (.node gPool1p44_pool44_part_0022
    gPool1p44_pool44_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0025 : BasePool := (.leaf ⟨((-955, 920,
    -4660), (3880, 2893, -224), (2740, -3776, -1307)), 1, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0026 : BasePool := (.leaf ⟨((-4765, -124, -868),
    (620, 2915, -3820), (620, -3868, -2851)), 1, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0027 : BasePool := (.node gPool1p44_pool44_part_0025
    gPool1p44_pool44_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0028 : BasePool := (.node gPool1p44_pool44_part_0024
    gPool1p44_pool44_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0029 : BasePool := (.node gPool1p44_pool44_part_0021
    gPool1p44_pool44_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0030 : BasePool := (.node gPool1p44_pool44_part_0014
    gPool1p44_pool44_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0031 : BasePool := (.leaf ⟨((205, -4760, -880), (-1432,
    -901, 4540), (-4624, 68, -1445)), 2, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0032 : BasePool := (.leaf ⟨((1517, -4144, -2000), (-3056,
    667, -3700), (3440, 2420, -2405)), 2, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0033 : BasePool := (.node gPool1p44_pool44_part_0031
    gPool1p44_pool44_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0034 : BasePool := (.leaf ⟨((1115, 3920, 2620), (2992,
    -2669, 2720), (3644, 992, -3035)), 2, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0035 : BasePool := (.leaf ⟨((-947, -4160, -2296), (2720,
    1445, -3740), (3896, -2020, 2053)), 2, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0036 : BasePool := (.node gPool1p44_pool44_part_0034
    gPool1p44_pool44_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0037 : BasePool := (.node gPool1p44_pool44_part_0033
    gPool1p44_pool44_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0038 : BasePool := (.leaf ⟨((-2363, -3560, -2284),
    (-3400,
    3155, -1400), (2516, 920, -4037)), 2, 2, 17,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0039 : BasePool := (.leaf ⟨((-3077, 220, -3736), (-3740,
    -5,
    3080), (136, 4840, 173)), 2, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0040 : BasePool := (.node gPool1p44_pool44_part_0038
    gPool1p44_pool44_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0041 : BasePool := (.leaf ⟨((3805, -2060, 2180), (2620,
    3997, -796), (-1460, 1804, 4253)), 2, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0042 : BasePool := (.leaf ⟨((2845, 2284, 3188), (-2180,
    4195, -1060), (-3260, -812, 3491)), 2, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0043 : BasePool := (.node gPool1p44_pool44_part_0041
    gPool1p44_pool44_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0044 : BasePool := (.node gPool1p44_pool44_part_0040
    gPool1p44_pool44_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0045 : BasePool := (.node gPool1p44_pool44_part_0037
    gPool1p44_pool44_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0046 : BasePool := (.leaf ⟨((2405, -1760, -3820), (128,
    4429, -1960), (4204, 872, 2245)), 3, 1, 12,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0047 : BasePool := (.leaf ⟨((1565, 4420, 1220), (2924,
    -1955, 3332), (3532, -340, -3299)), 3, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0048 : BasePool := (.node gPool1p44_pool44_part_0046
    gPool1p44_pool44_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0049 : BasePool := (.leaf ⟨((-4165, -680, -2380), (-392,
    4781, -680), (2444, -392, -4165)), 3, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0050 : BasePool := (.leaf ⟨((-2747, 1496, 3700), (-296,
    4403, -2000), (-3980, -1360, -2405)), 3, 4, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0051 : BasePool := (.node gPool1p44_pool44_part_0049
    gPool1p44_pool44_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0052 : BasePool := (.node gPool1p44_pool44_part_0048
    gPool1p44_pool44_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0053 : BasePool := (.leaf ⟨((-1939, 1552, 4160), (880,
    -4315, 2020), (4352, 1564, 1445)), 3, 4, 6,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0054 : BasePool := (.leaf ⟨((4253, 796, 2180), (1804,
    -3997,
    -2060), (1460, 2620, -3805)), 3, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0055 : BasePool := (.node gPool1p44_pool44_part_0053
    gPool1p44_pool44_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0056 : BasePool := (.leaf ⟨((1517, 4144, 2000), (3056,
    667,
    -3700), (-3440, 2420, -2405)), 3, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0057 : BasePool := (.leaf ⟨((-901, 1768, -4420), (520,
    -4435, -1880), (-4732, -824, 635)), 3, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0058 : BasePool := (.node gPool1p44_pool44_part_0056
    gPool1p44_pool44_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0059 : BasePool := (.node gPool1p44_pool44_part_0055
    gPool1p44_pool44_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0060 : BasePool := (.node gPool1p44_pool44_part_0052
    gPool1p44_pool44_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0061 : BasePool := (.node gPool1p44_pool44_part_0045
    gPool1p44_pool44_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0062 : BasePool := (.node gPool1p44_pool44_part_0030
    gPool1p44_pool44_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0063 : BasePool := (.leaf ⟨((635, -824, -4732), (1880,
    4435,
    -520), (4420,
    -1768, 901)), 3, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0064 : BasePool := (.leaf ⟨((-4195, -2180, -1060), (140,
    -2333, 4244), (-2420, 3644,
    2083)), 3, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0065 : BasePool := (.node gPool1p44_pool44_part_0063
    gPool1p44_pool44_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0066 : BasePool := (.leaf ⟨((-35, -628, 4804), (-4580,
    1571,
    172), (-1580, -4540,
    -605)), 3, 6, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0067 : BasePool := (.leaf ⟨((3355, 3476, -368), (3220,
    -2875, 2200), (1360, -1768, -4301)),
    3, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0068 : BasePool := (.node gPool1p44_pool44_part_0066
    gPool1p44_pool44_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0069 : BasePool := (.node gPool1p44_pool44_part_0065
    gPool1p44_pool44_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0070 : BasePool := (.leaf ⟨((773, 1564, -4520), (-3364,
    -3077, -1640), (-3400,
    3400, 595)), 4, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0071 : BasePool := (.leaf ⟨((4435, -520, 1880), (1768,
    -901,
    -4420), (824, 4732,
    -635)), 4, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0072 : BasePool := (.node gPool1p44_pool44_part_0070
    gPool1p44_pool44_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0073 : BasePool := (.leaf ⟨((-2275, -4100, -1220),
    (-1972,
    -221, 4420), (-3796,
    2572, -1565)), 4, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0074 : BasePool := (.leaf ⟨((-3077, -136, 3740), (2264,
    -3923, 1720), (2980, 2840,
    2555)), 4, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0075 : BasePool := (.node gPool1p44_pool44_part_0073
    gPool1p44_pool44_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0076 : BasePool := (.node gPool1p44_pool44_part_0072
    gPool1p44_pool44_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0077 : BasePool := (.node gPool1p44_pool44_part_0069
    gPool1p44_pool44_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0078 : BasePool := (.leaf ⟨((35, 2380, -4220), (-2716,
    -3485,
    -1988), (-4012, 2380, 1309)), 4, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0079 : BasePool := (.leaf ⟨((4429, 1760, 872), (128,
    -2405,
    4204),
    (1960, -3820, -2245)), 4, 2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0080 : BasePool := (.node gPool1p44_pool44_part_0078
    gPool1p44_pool44_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0081 : BasePool := (.leaf ⟨((-3995, -1360, -2380), (2320,
    563,
    -4216), (1460, -4616, 187)), 4, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0082 : BasePool := (.leaf ⟨((-1715, -2968, -3424), (-680,
    -3451, 3332),
    (-4480, 1660, 805)), 4, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0083 : BasePool := (.node gPool1p44_pool44_part_0081
    gPool1p44_pool44_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0084 : BasePool := (.node gPool1p44_pool44_part_0080
    gPool1p44_pool44_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0085 : BasePool := (.leaf ⟨((595, 4760, 680), (1400,
    -827,
    4564), (4600, -364, -1477)), 4, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0086 : BasePool := (.leaf ⟨((4205, 640, 2320), (2240,
    667,
    -4244),
    (-880, 4756, 283)), 4, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0087 : BasePool := (.node gPool1p44_pool44_part_0085
    gPool1p44_pool44_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0088 : BasePool := (.leaf ⟨((-2245, 1960, 3820), (-4280,
    -1363, -1816),
    (340, -4216, 2363)), 4, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0089 : BasePool := (.leaf ⟨((1915, 1592, -4156), (3880,
    1619, 2408), (2180,
    -4280, -635)), 4, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0090 : BasePool := (.node gPool1p44_pool44_part_0088
    gPool1p44_pool44_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0091 : BasePool := (.node gPool1p44_pool44_part_0087
    gPool1p44_pool44_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0092 : BasePool := (.node gPool1p44_pool44_part_0084
    gPool1p44_pool44_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0093 : BasePool := (.node gPool1p44_pool44_part_0077
    gPool1p44_pool44_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0094 : BasePool := (.leaf ⟨((1445, -3104, -3428),
    (2720, 3475, -2000), (3740, -1328, 2779)), 4, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0095 : BasePool := (.leaf ⟨((-3375, 3066, -1638),
    (3150, 3663, 366), (1470, -810, -4545)), 0, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0096 : BasePool := (.node gPool1p44_pool44_part_0094
    gPool1p44_pool44_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0097 : BasePool := (.leaf ⟨((-4685, 256, -1208),
    (-1120, 1115, 4580), (520, 4708, -1019)), 1, 6, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0098 : BasePool := (.leaf ⟨((-2651, 668, -4000), (3740,
    -1445, -2720), (-1568, -4576, 275)), 4, 4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0099 : BasePool := (.node gPool1p44_pool44_part_0097
    gPool1p44_pool44_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0100 : BasePool := (.node gPool1p44_pool44_part_0096
    gPool1p44_pool44_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0101 : BasePool := (.leaf ⟨((1075, 3400,
    -3280), (968, -3451, -3260), (-4624, 68, -1445)), 2, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0102 : BasePool := (.leaf ⟨((-3379, -3472, 40),
    (-3440, 3355, 620), (-472, 404, -4805)), 2, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0103 : BasePool := (.node gPool1p44_pool44_part_0101
    gPool1p44_pool44_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0104 : BasePool := (.leaf ⟨((-739, 3748, -2980),
    (-620, 2915, 3820), (4748, 964, 35)), 3, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0105 : BasePool := (.leaf ⟨((4435, 824, 1768), (-1880,
    635,
    4420), (520, -4732, 901)), 3, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0106 : BasePool := (.node gPool1p44_pool44_part_0104
    gPool1p44_pool44_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0107 : BasePool := (.node gPool1p44_pool44_part_0103
    gPool1p44_pool44_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0108 : BasePool := (.node gPool1p44_pool44_part_0100
    gPool1p44_pool44_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0109 : BasePool := (.leaf ⟨((1565, 2572, -3796),
    (-4420, -221, -1972), (-1220, 4100, 2275)), 3, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0110 : BasePool := (.leaf ⟨((1123, -1636, -4420), (4364,
    2077, 340), (1780, -4060, 1955)), 4, 1, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0111 : BasePool := (.node gPool1p44_pool44_part_0109
    gPool1p44_pool44_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0112 : BasePool := (.leaf ⟨((3227, 3436, 1120), (-2836,
    1477, 3640), (2240, -3080, 2995)), 4, 1, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0113 : BasePool := (.leaf ⟨((1309, -3988, 2420), (-3740,
    605,
    3020), (-2788, -2684, -2915)), 4, 1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0114 : BasePool := (.node gPool1p44_pool44_part_0112
    gPool1p44_pool44_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0115 : BasePool := (.node gPool1p44_pool44_part_0111
    gPool1p44_pool44_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0116 : BasePool := (.leaf ⟨((4037, 2284, -1400),
    (-2516, 2363, -3400), (-920, 3560, 3155)), 4, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0117 : BasePool := (.leaf ⟨((3293, -3524, 460), (2924,
    3043, 2380), (-2020, -1340, 4195)), 4, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0118 : BasePool := (.node gPool1p44_pool44_part_0116
    gPool1p44_pool44_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0119 : BasePool := (.leaf ⟨((3355, 1568, -3124),
    (-1760, 4499, 368), (3020, 880, 3685)), 4, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0120 : BasePool := (.leaf ⟨((-35, -404, 4828), (2980,
    3805,
    340), (-3820, 2972, 221)), 1, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0121 : BasePool := (.node gPool1p44_pool44_part_0119
    gPool1p44_pool44_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0122 : BasePool := (.node gPool1p44_pool44_part_0118
    gPool1p44_pool44_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0123 : BasePool := (.node gPool1p44_pool44_part_0115
    gPool1p44_pool44_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0124 : BasePool := (.node gPool1p44_pool44_part_0108
    gPool1p44_pool44_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0125 : BasePool := (.node gPool1p44_pool44_part_0093
    gPool1p44_pool44_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0126 : BasePool := (.node gPool1p44_pool44_part_0062
    gPool1p44_pool44_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0127 : BasePool := (.leaf ⟨((-4315, 1552, -1564), (-880,
    1939, 4352), (2020, 4160, -1445)), 3, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0128 : BasePool := (.leaf ⟨((2125, 3208, 2944), (-3400,
    3269, -1108), (-2720, -1580, 3685)), 1, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0129 : BasePool := (.node gPool1p44_pool44_part_0127
    gPool1p44_pool44_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0130 : BasePool := (.leaf ⟨((2125, -3208, -2944), (3400,
    3269, -1108), (2720, -1580, 3685)), 4, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0131 : BasePool := (.leaf ⟨((-3155, 3560, 920), (-3400,
    -2363, -2516), (-1400, -2284, 4037)), 4, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0132 : BasePool := (.node gPool1p44_pool44_part_0130
    gPool1p44_pool44_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0133 : BasePool := (.node gPool1p44_pool44_part_0129
    gPool1p44_pool44_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0134 : BasePool := (.leaf ⟨((3805, 2060, -2180), (-2620,
    3997, -796), (1460, 1804, 4253)), 3, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0135 : BasePool := (.leaf ⟨((-2395, -3920, 1540), (3920,
    -1427, 2464), (-1540, 2464, 3877)), 4, 5, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0136 : BasePool := (.node gPool1p44_pool44_part_0134
    gPool1p44_pool44_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0137 : BasePool := (.leaf ⟨((-3805, 2180, 2060), (1220,
    -1915, 4280), (2740, 3880, 955)), 1, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0138 : BasePool := (.leaf ⟨((-3231, 2070, -2958), (-3390,
    -3105, 1530), (-1242, 3090, 3519)), 0, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0139 : BasePool := (.node gPool1p44_pool44_part_0137
    gPool1p44_pool44_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0140 : BasePool := (.node gPool1p44_pool44_part_0136
    gPool1p44_pool44_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0141 : BasePool := (.node gPool1p44_pool44_part_0133
    gPool1p44_pool44_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0142 : BasePool := (.leaf ⟨((-1427, 2464, -3920), (-2464,
    -3877, -1540), (-3920, 1540, 2395)), 1,
    1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0143 : BasePool := (.leaf ⟨((1123, 1636, 4420), (-4364,
    2077, 340), (-1780, -4060, 1955)), 1, 4, 4,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0144 : BasePool := (.node gPool1p44_pool44_part_0142
    gPool1p44_pool44_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0145 : BasePool := (.leaf ⟨((-2203, 2804, -3280), (1804,
    -2747, -3560), (-3920, -2840, 205)), 1, 4,
    6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0146 : BasePool := (.leaf ⟨((-3293, -2924, -2020),
    (-3524,
    3043, 1340), (460, 2380, -4195)), 2, 1, 3,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0147 : BasePool := (.node gPool1p44_pool44_part_0145
    gPool1p44_pool44_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0148 : BasePool := (.node gPool1p44_pool44_part_0144
    gPool1p44_pool44_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0149 : BasePool := (.leaf ⟨((4253, -796, -2180), (-1804,
    -3997, -2060), (-1460, 2620,
    -3805)), 2, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0150 : BasePool := (.leaf ⟨((-763, 3740, -2984), (-4580,
    -1445, -640), (-1384, 2720,
    3763)), 2, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0151 : BasePool := (.node gPool1p44_pool44_part_0149
    gPool1p44_pool44_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0152 : BasePool := (.leaf ⟨((-2467, -2620, 3244), (3980,
    -355, 2740), (-1244, 4060,
    2333)), 2, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0153 : BasePool := (.leaf ⟨((-2387, 520, 4184), (-40,
    4805,
    -620), (-4216, -340, -2363)),
    2, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0154 : BasePool := (.node gPool1p44_pool44_part_0152
    gPool1p44_pool44_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0155 : BasePool := (.node gPool1p44_pool44_part_0151
    gPool1p44_pool44_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0156 : BasePool := (.node gPool1p44_pool44_part_0148
    gPool1p44_pool44_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0157 : BasePool := (.node gPool1p44_pool44_part_0141
    gPool1p44_pool44_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0158 : BasePool := (.leaf ⟨((3917, 856, 2720), (-1256,
    4667,
    340),
    (-2560, -980, 3995)), 3, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0159 : BasePool := (.leaf ⟨((-2909, -1012, -3740),
    (-3740,
    1955, 2380), (1012,
    4316, -1955)), 3, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0160 : BasePool := (.node gPool1p44_pool44_part_0158
    gPool1p44_pool44_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0161 : BasePool := (.leaf ⟨((827, 364, 4760), (4564,
    -1477,
    -680), (1400,
    4600, -595)), 3, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0162 : BasePool := (.leaf ⟨((-563, -4216, -2320), (-4616,
    -187, 1460), (-1360, 2380,
    -3995)), 4, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0163 : BasePool := (.node gPool1p44_pool44_part_0161
    gPool1p44_pool44_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0164 : BasePool := (.node gPool1p44_pool44_part_0160
    gPool1p44_pool44_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0165 : BasePool := (.leaf ⟨((-805, 1660, 4480), (4220,
    -1883, 1456),
    (2240, 4144, -1133)), 4, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0166 : BasePool := (.leaf ⟨((-595, 3880, -2840), (-3400,
    -2363, -2516),
    (-3400, 1684, 3013)), 4, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0167 : BasePool := (.node gPool1p44_pool44_part_0165
    gPool1p44_pool44_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0168 : BasePool := (.leaf ⟨((2945, 1330, 3610), (3610,
    -2527,
    -2014), (1330, 3914, -2527)), 4, 6, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0169 : BasePool := (.leaf ⟨((4165, -1720, -1780), (-2312,
    -1459,
    -4000), (884, 4288, -2075)), 4, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0170 : BasePool := (.node gPool1p44_pool44_part_0168
    gPool1p44_pool44_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0171 : BasePool := (.node gPool1p44_pool44_part_0167
    gPool1p44_pool44_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0172 : BasePool := (.node gPool1p44_pool44_part_0164
    gPool1p44_pool44_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0173 : BasePool := (.leaf ⟨((2175, -4302,
    486), (-1530, -255, 4590), (-4050, -2214, -1473)), 0, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0174 : BasePool := (.leaf ⟨((-3825, 1662,
    -2466), (1530, 4545, 690), (2550, -234, -4113)), 0, 6, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0175 : BasePool := (.node gPool1p44_pool44_part_0173
    gPool1p44_pool44_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0176 : BasePool := (.leaf ⟨((-2651,
    -1568, -3740), (-4000, 275, 2720), (-668, 4576, -1445)), 1, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0177 : BasePool := (.leaf ⟨((1309, 3988,
    -2420), (3740, 605, 3020), (2788, -2684, -2915)), 1, 4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0178 : BasePool := (.node gPool1p44_pool44_part_0176
    gPool1p44_pool44_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0179 : BasePool := (.node gPool1p44_pool44_part_0175
    gPool1p44_pool44_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0180 : BasePool := (.leaf ⟨((2245, 1880, 3860), (4280,
    -635,
    -2180), (-340, 4420, -1955)), 4, 0, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0181 : BasePool := (.leaf ⟨((-1215,
    1122, 4554), (-2970, -3825, 150), (3630, -2754, 1647)), 0, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0182 : BasePool := (.node gPool1p44_pool44_part_0180
    gPool1p44_pool44_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0183 : BasePool := (.leaf ⟨((-4671,
    150, -1278), (-990, 2655, 3930), (822, 4050, -2529)), 0, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0184 : BasePool := (.leaf ⟨((-2651, -668,
    4000), (-3740, -1445, -2720), (1568, -4576, 275)), 1, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0185 : BasePool := (.node gPool1p44_pool44_part_0183
    gPool1p44_pool44_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0186 : BasePool := (.node gPool1p44_pool44_part_0182
    gPool1p44_pool44_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0187 : BasePool := (.node gPool1p44_pool44_part_0179
    gPool1p44_pool44_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0188 : BasePool := (.node gPool1p44_pool44_part_0172
    gPool1p44_pool44_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0189 : BasePool := (.node gPool1p44_pool44_part_0157
    gPool1p44_pool44_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0190 : BasePool := (.leaf ⟨((2077, 1636, 4060), (4364,
    -1123, -1780), (340, 4420, -1955)), 1, 1,
    16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0191 : BasePool := (.leaf ⟨((-1445, 640, -4580), (-4352,
    -1811, 1120), (-1564, 4448, 1115)), 1, 1, 18,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0192 : BasePool := (.node gPool1p44_pool44_part_0190
    gPool1p44_pool44_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0193 : BasePool := (.leaf ⟨((-3299, -1220, -3332),
    (-3532,
    1565, 2924), (340, 4420, -1955)), 1, 2, 1,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0194 : BasePool := (.leaf ⟨((4037, 920, 2516), (1400,
    3155,
    -3400), (-2284, 3560, 2363)), 1, 2, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0195 : BasePool := (.node gPool1p44_pool44_part_0193
    gPool1p44_pool44_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0196 : BasePool := (.node gPool1p44_pool44_part_0192
    gPool1p44_pool44_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0197 : BasePool := (.leaf ⟨((-1307, -620, 4624), (3220,
    3355, 1360), (-3376, 3440, -493)), 1, 2, 1,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0198 : BasePool := (.leaf ⟨((1019, -520, -4708), (-1208,
    -4685, 256), (-4580, 1120, -1115)), 1, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0199 : BasePool := (.node gPool1p44_pool44_part_0197
    gPool1p44_pool44_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0200 : BasePool := (.leaf ⟨((-1517, -3440, -3056), (2000,
    2405, -3700), (4144, -2420, 667)), 1, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0201 : BasePool := (.leaf ⟨((173, 3080, -3736), (4840,
    -5,
    220), (136, -3740, -3077)), 1, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0202 : BasePool := (.node gPool1p44_pool44_part_0200
    gPool1p44_pool44_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0203 : BasePool := (.node gPool1p44_pool44_part_0199
    gPool1p44_pool44_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0204 : BasePool := (.node gPool1p44_pool44_part_0196
    gPool1p44_pool44_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0205 : BasePool := (.leaf ⟨((1819, 2380, 3808), (308,
    -4165,
    2456), (4480, -680, -1715)), 1, 3, 3,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0206 : BasePool := (.leaf ⟨((35, -2380, 4220), (2716,
    -3485,
    -1988), (4012, 2380, 1309)), 1, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0207 : BasePool := (.node gPool1p44_pool44_part_0205
    gPool1p44_pool44_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0208 : BasePool := (.leaf ⟨((-4189, 1460, -1948), (1852,
    -605, -4436), (-1580, -4580, -35)), 1, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0209 : BasePool := (.leaf ⟨((3931, 880, 2692), (1808,
    2765,
    -3544), (-2180, 3880, 1915)), 1, 3, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0210 : BasePool := (.node gPool1p44_pool44_part_0208
    gPool1p44_pool44_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0211 : BasePool := (.node gPool1p44_pool44_part_0207
    gPool1p44_pool44_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0212 : BasePool := (.leaf ⟨((2405, -3820, 1760), (4204,
    2245, -872), (-128, 1960, 4429)), 1, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0213 : BasePool := (.leaf ⟨((1565, -3532, 2924), (-1220,
    -3299, -3332), (4420, 340, -1955)), 1, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0214 : BasePool := (.node gPool1p44_pool44_part_0212
    gPool1p44_pool44_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0215 : BasePool := (.leaf ⟨((485, -2956, -3808), (3980,
    2405, -1360), (2720, -2992, 2669)), 1, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0216 : BasePool := (.leaf ⟨((-3365, 3484, 112), (1180,
    1285,
    -4520), (-3280, -3112, -1741)), 1, 5, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0217 : BasePool := (.node gPool1p44_pool44_part_0215
    gPool1p44_pool44_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0218 : BasePool := (.node gPool1p44_pool44_part_0214
    gPool1p44_pool44_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0219 : BasePool := (.node gPool1p44_pool44_part_0211
    gPool1p44_pool44_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0220 : BasePool := (.node gPool1p44_pool44_part_0204
    gPool1p44_pool44_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0221 : BasePool := (.leaf ⟨((4685, 584, 1088), (-520,
    4805,
    -340), (-1120, 212,
    4709)), 1, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0222 : BasePool := (.leaf ⟨((-1915, 4412, 584), (-1220,
    91,
    -4688), (-4280, -2000, 1075)),
    1, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0223 : BasePool := (.node gPool1p44_pool44_part_0221
    gPool1p44_pool44_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0224 : BasePool := (.leaf ⟨((2405, -1300, -4000), (-3820,
    1253, -2704), (1760, 4496, -403)),
    1, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0225 : BasePool := (.leaf ⟨((1445, 4580, -640), (-3740,
    763,
    -2984), (-2720, 1384, 3763)), 1, 6,
    17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0226 : BasePool := (.node gPool1p44_pool44_part_0224
    gPool1p44_pool44_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0227 : BasePool := (.node gPool1p44_pool44_part_0223
    gPool1p44_pool44_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0228 : BasePool := (.leaf ⟨((3685, -2720, 1580), (-1888,
    -3859, -2240), (2516, 1088,
    -3995)), 2, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0229 : BasePool := (.leaf ⟨((901, 1768, -4420), (-3640,
    3155, 520), (3068, 3224, 1915)),
    2, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0230 : BasePool := (.node gPool1p44_pool44_part_0228
    gPool1p44_pool44_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0231 : BasePool := (.leaf ⟨((-2341, 4100, -1088), (-1412,
    -1925, -4216), (-4000, -1720,
    2125)), 2, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0232 : BasePool := (.leaf ⟨((1955, -4420, 340), (-4396,
    -1885, 772), (-572, -620, -4771)),
    2, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0233 : BasePool := (.node gPool1p44_pool44_part_0231
    gPool1p44_pool44_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0234 : BasePool := (.node gPool1p44_pool44_part_0230
    gPool1p44_pool44_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0235 : BasePool := (.node gPool1p44_pool44_part_0227
    gPool1p44_pool44_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0236 : BasePool := (.leaf ⟨((3245, -1720, 3160), (-2536,
    1925, 3652),
    (-2552, -4100, 389)), 2, 2, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0237 : BasePool := (.leaf ⟨((-4261, 2000, -1148), (-752,
    1075, 4664), (2180,
    4280, -635)), 2, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0238 : BasePool := (.node gPool1p44_pool44_part_0236
    gPool1p44_pool44_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0239 : BasePool := (.leaf ⟨((-2963, 1360, 3584), (3280,
    -1445, 3260), (1984,
    4420, -37)), 2, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0240 : BasePool := (.leaf ⟨((-1613, -1760, -4216), (2560,
    3355, -2380), (3784, -3020,
    -187)), 2, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0241 : BasePool := (.node gPool1p44_pool44_part_0239
    gPool1p44_pool44_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0242 : BasePool := (.node gPool1p44_pool44_part_0238
    gPool1p44_pool44_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0243 : BasePool := (.leaf ⟨((-1019, 520, -4708), (-1208,
    -4685, -256),
    (-4580, 1120, 1115)), 2, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0244 : BasePool := (.leaf ⟨((-1339, 980, 4552), (4652,
    485,
    1264), (-200,
    4720, -1075)), 2, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0245 : BasePool := (.node gPool1p44_pool44_part_0243
    gPool1p44_pool44_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0246 : BasePool := (.leaf ⟨((-2555, 4072, -604), (-2840,
    -1229, 3728),
    (2980, 2320, 3035)), 2, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0247 : BasePool := (.leaf ⟨((2405, -2992, 2956), (1360,
    -2669, -3808), (3980,
    2720, -485)), 2, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0248 : BasePool := (.node gPool1p44_pool44_part_0246
    gPool1p44_pool44_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0249 : BasePool := (.node gPool1p44_pool44_part_0245
    gPool1p44_pool44_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0250 : BasePool := (.node gPool1p44_pool44_part_0242
    gPool1p44_pool44_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0251 : BasePool := (.node gPool1p44_pool44_part_0235
    gPool1p44_pool44_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0252 : BasePool := (.node gPool1p44_pool44_part_0220
    gPool1p44_pool44_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0253 : BasePool := (.node gPool1p44_pool44_part_0189
    gPool1p44_pool44_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0254 : BasePool := (.node gPool1p44_pool44_part_0126
    gPool1p44_pool44_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0255 : BasePool := (.leaf ⟨((1445, -4420, 1360), (4540,
    1627, 464), (-880, 1136, 4627)), 2, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0256 : BasePool := (.leaf ⟨((-1307,
    224, 4660), (3776, 2893, 920), (-2740, 3880, -955)), 3, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0257 : BasePool := (.node gPool1p44_pool44_part_0255
    gPool1p44_pool44_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0258 : BasePool := (.leaf ⟨((4421, 628,
    1880), (460, -4795, 520), (1928, -296, -4435)), 3, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0259 : BasePool := (.leaf ⟨((-1075, -2000, 4280),
    (752, 4261, 2180), (-4664, 1148, -635)), 3, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0260 : BasePool := (.node gPool1p44_pool44_part_0258
    gPool1p44_pool44_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0261 : BasePool := (.node gPool1p44_pool44_part_0257
    gPool1p44_pool44_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0262 : BasePool := (.leaf ⟨((355, -4060,
    2620), (4588, -541, -1460), (1516, 2588, 3805)), 3, 1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0263 : BasePool := (.leaf ⟨((221, -2972, -3820),
    (340, -3805, 2980), (-4828, -404, 35)), 3, 1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0264 : BasePool := (.node gPool1p44_pool44_part_0262
    gPool1p44_pool44_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0265 : BasePool := (.leaf ⟨((2053, -2020, -3896),
    (3740, -1445, 2720), (-2296, -4160, 947)), 3, 2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0266 : BasePool := (.leaf ⟨((3077, -1880, 3236), (3400,
    3155, -1400), (-1564, 3160, 3323)), 3, 2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0267 : BasePool := (.node gPool1p44_pool44_part_0265
    gPool1p44_pool44_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0268 : BasePool := (.node gPool1p44_pool44_part_0264
    gPool1p44_pool44_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0269 : BasePool := (.node gPool1p44_pool44_part_0261
    gPool1p44_pool44_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0270 : BasePool := (.leaf ⟨((35, 3820,
    -2980), (-964, -2915, -3748), (-4748, 620, 739)), 3, 3, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0271 : BasePool := (.leaf ⟨((-2083, -2420, 3644),
    (-1060, 4195, 2180), (-4244, 140, -2333)), 3, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0272 : BasePool := (.node gPool1p44_pool44_part_0270
    gPool1p44_pool44_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0273 : BasePool := (.leaf ⟨((3397, -2740, 2104),
    (-2380, -3995, -1360), (2504, -80, -4147)), 3, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0274 : BasePool := (.leaf ⟨((1285, 920, -4580), (3656,
    -3155, 392), (-2908, -3560, -1531)), 3, 3, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0275 : BasePool := (.node gPool1p44_pool44_part_0273
    gPool1p44_pool44_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0276 : BasePool := (.node gPool1p44_pool44_part_0272
    gPool1p44_pool44_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0277 : BasePool := (.leaf ⟨((-187, -3020,
    -3784), (2380, -3355, 2560), (-4216, -1760, 1613)), 3, 3, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0278 : BasePool := (.leaf ⟨((-355, -1676,
    4532), (4580, -1565, -220), (1540, 4268, 1699)), 3, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0279 : BasePool := (.node gPool1p44_pool44_part_0277
    gPool1p44_pool44_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0280 : BasePool := (.leaf ⟨((485, -2828,
    -3904), (-3980, 1979, -1928), (2720, 3400, -2125)), 3, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0281 : BasePool := (.leaf ⟨((-275, 4832, -224),
    (-4000, -101, 2732), (2720, 340, 3995)), 3, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0282 : BasePool := (.node gPool1p44_pool44_part_0280
    gPool1p44_pool44_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0283 : BasePool := (.node gPool1p44_pool44_part_0279
    gPool1p44_pool44_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0284 : BasePool := (.node gPool1p44_pool44_part_0276
    gPool1p44_pool44_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0285 : BasePool := (.node gPool1p44_pool44_part_0269
    gPool1p44_pool44_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0286 : BasePool := (.leaf ⟨((-4645, 880, -1060), (-880,
    973,
    4664), (1060, 4664, -773)), 3, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0287 : BasePool := (.leaf ⟨((1565,
    -4268, 1676), (220, -1699, -4532), (4580, 1540, -355)), 3, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0288 : BasePool := (.node gPool1p44_pool44_part_0286
    gPool1p44_pool44_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0289 : BasePool := (.leaf ⟨((-925,
    868, 4676), (3500, -3101, 1268), (3220, 3620, -35)), 3, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0290 : BasePool := (.leaf ⟨((-1115, -256,
    4708), (1120, 4685, 520), (-4580, 1208, -1019)), 3, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0291 : BasePool := (.node gPool1p44_pool44_part_0289
    gPool1p44_pool44_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0292 : BasePool := (.node gPool1p44_pool44_part_0288
    gPool1p44_pool44_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0293 : BasePool := (.leaf ⟨((3805,
    -2956, 508), (1220, 2275, 4100), (-2740, -3092, 2531)), 3, 6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0294 : BasePool := (.leaf ⟨((1445, 4420,
    -1360), (-4540, 1627, 464), (880, 1136, 4627)), 3, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0295 : BasePool := (.node gPool1p44_pool44_part_0293
    gPool1p44_pool44_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0296 : BasePool := (.leaf ⟨((3035, 604,
    3728), (2980, 2555, -2840), (-2320, 4072, 1229)), 3, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0297 : BasePool := (.leaf ⟨((2245, 3860, -1880),
    (-3220, 2917, 2144), (2840, 256, 3917)), 3, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0298 : BasePool := (.node gPool1p44_pool44_part_0296
    gPool1p44_pool44_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0299 : BasePool := (.node gPool1p44_pool44_part_0295
    gPool1p44_pool44_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0300 : BasePool := (.node gPool1p44_pool44_part_0292
    gPool1p44_pool44_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0301 : BasePool := (.leaf ⟨((4205,
    1264, 2048), (-880, 4645, -1060), (-2240, 548, 4261)), 3, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0302 : BasePool := (.leaf ⟨((-35, 4676,
    -1268), (3220, -925, -3500), (-3620, -868, -3101)), 3, 6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0303 : BasePool := (.node gPool1p44_pool44_part_0301
    gPool1p44_pool44_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0304 : BasePool := (.leaf ⟨((-1445,
    3740, -2720), (-4580, -763, 1384), (640, 2984, 3763)), 3, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0305 : BasePool := (.leaf ⟨((4421, -872,
    1780), (200, 4525, 1720), (-1972, -1496, 4165)), 4, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0306 : BasePool := (.node gPool1p44_pool44_part_0304
    gPool1p44_pool44_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0307 : BasePool := (.node gPool1p44_pool44_part_0303
    gPool1p44_pool44_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0308 : BasePool := (.leaf ⟨((-4499,
    1568, -880), (1760, 3355, -3020), (-368, -3124, -3685)), 4, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0309 : BasePool := (.leaf ⟨((541, 2588,
    -4060), (1460, 3805, 2620), (4588, -1516, -355)), 4, 1, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0310 : BasePool := (.node gPool1p44_pool44_part_0308
    gPool1p44_pool44_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0311 : BasePool := (.leaf ⟨((3451,
    -3400, 68), (-2168, -2125, 3776), (-2620, -2720, -3035)), 4, 2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0312 : BasePool := (.leaf ⟨((1477, 680,
    -4564), (4600, -595, 1400), (-364, -4760, -827)), 4, 2, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0313 : BasePool := (.node gPool1p44_pool44_part_0311
    gPool1p44_pool44_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0314 : BasePool := (.node gPool1p44_pool44_part_0310
    gPool1p44_pool44_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0315 : BasePool := (.node gPool1p44_pool44_part_0307
    gPool1p44_pool44_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0316 : BasePool := (.node gPool1p44_pool44_part_0300
    gPool1p44_pool44_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0317 : BasePool := (.node gPool1p44_pool44_part_0285
    gPool1p44_pool44_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0318 : BasePool := (.leaf ⟨((-2893, -2720, 2776), (-2240,
    3995, 1580), (-3176, -340, -3643)), 4, 2,
    3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0319 : BasePool := (.leaf ⟨((-2531, 4100, -508), (-3092,
    -2275, -2956), (-2740, -1220, 3805)), 4, 2, 9,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0320 : BasePool := (.node gPool1p44_pool44_part_0318
    gPool1p44_pool44_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0321 : BasePool := (.leaf ⟨((-2531, 3980, -1108), (-3908,
    -1885, 2156), (1340, 2020, 4195)), 4, 2,
    12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0322 : BasePool := (.leaf ⟨((-2075, -1780, -4000), (-884,
    -4165, 2312), (-4288, 1720, 1459)), 4, 3, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0323 : BasePool := (.node gPool1p44_pool44_part_0321
    gPool1p44_pool44_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0324 : BasePool := (.node gPool1p44_pool44_part_0320
    gPool1p44_pool44_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0325 : BasePool := (.leaf ⟨((-2275, 4012, -1484), (-700,
    1309, 4612), (4220, 2380, -35)), 4,
    5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0326 : BasePool := (.leaf ⟨((-35, 404, -4828), (-2980,
    3805,
    340), (3820, 2972, 221)), 4, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0327 : BasePool := (.node gPool1p44_pool44_part_0325
    gPool1p44_pool44_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0328 : BasePool := (.leaf ⟨((485, 3904, -2828), (-2720,
    -2125, -3400), (-3980, 1928, 1979)), 4, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0329 : BasePool := (.leaf ⟨((-805, -2588, -4016), (-740,
    4091, -2488), (4720, 200, -1075)), 4, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0330 : BasePool := (.node gPool1p44_pool44_part_0328
    gPool1p44_pool44_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0331 : BasePool := (.node gPool1p44_pool44_part_0327
    gPool1p44_pool44_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0332 : BasePool := (.node gPool1p44_pool44_part_0324
    gPool1p44_pool44_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0333 : BasePool := (.leaf ⟨((4315, -508, 2144), (2180,
    1669,
    -3992), (-320, 4520, 1715)), 4,
    6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0334 : BasePool := (.leaf ⟨((2405, 1300, 4000), (3820,
    1253,
    -2704), (-1760, 4496, -403)), 4, 6, 12,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0335 : BasePool := (.node gPool1p44_pool44_part_0333
    gPool1p44_pool44_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0336 : BasePool := (.leaf ⟨((1075, 4016, -2488), (4720,
    -805, 740), (200, -2588, -4091)), 4, 6, 12,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0337 : BasePool := (.leaf ⟨((1445, -4580, 640), (3740,
    763,
    -2984), (2720, 1384, 3763)), 4, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0338 : BasePool := (.node gPool1p44_pool44_part_0336
    gPool1p44_pool44_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0339 : BasePool := (.node gPool1p44_pool44_part_0335
    gPool1p44_pool44_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0340 : BasePool := (.leaf ⟨((-3201, 3582, 630), (1818,
    849,
    4410), (3150, 3150, -1905)), 0, 1, 11,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0341 : BasePool := (.leaf ⟨((91, -2000, -4412), (4688,
    -1075, 584), (-1220, -4280, 1915)), 1, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0342 : BasePool := (.node gPool1p44_pool44_part_0340
    gPool1p44_pool44_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0343 : BasePool := (.leaf ⟨((3101, -3332, -1660), (-3220,
    -3485, 980), (-1868, 476, -4445)), 3, 1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0344 : BasePool := (.leaf ⟨((-541, -1460, -4588), (2588,
    3805, -1516), (4060, -2620, 355)), 3, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0345 : BasePool := (.node gPool1p44_pool44_part_0343
    gPool1p44_pool44_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0346 : BasePool := (.node gPool1p44_pool44_part_0342
    gPool1p44_pool44_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0347 : BasePool := (.node gPool1p44_pool44_part_0339
    gPool1p44_pool44_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0348 : BasePool := (.node gPool1p44_pool44_part_0332
    gPool1p44_pool44_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0349 : BasePool := (.leaf ⟨((4805, 40, -620), (472,
    -3379,
    3440), (-404, -3472,
    -3355)), 4, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0350 : BasePool := (.leaf ⟨((3043, -476, -3740), (-2380,
    3485, -2380), (2924, 3332,
    1955)), 1, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0351 : BasePool := (.node gPool1p44_pool44_part_0349
    gPool1p44_pool44_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0352 : BasePool := (.leaf ⟨((-3259, -2312, -2740),
    (-2840,
    -595, 3880), (-2188,
    4216, -955)), 3, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0353 : BasePool := (.leaf ⟨((-2531, 3092, -2740), (4100,
    2275, -1220), (508, -2956,
    -3805)), 4, 1, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0354 : BasePool := (.node gPool1p44_pool44_part_0352
    gPool1p44_pool44_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0355 : BasePool := (.node gPool1p44_pool44_part_0351
    gPool1p44_pool44_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0356 : BasePool := (.leaf ⟨((221, -2972, 3820), (340,
    -3805,
    -2980),
    (4828, 404, 35)), 4, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0357 : BasePool := (.leaf ⟨((2817, 306, 3930), (-2550,
    3825,
    1530), (-3006,
    -2958, 2385)), 0, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0358 : BasePool := (.node gPool1p44_pool44_part_0356
    gPool1p44_pool44_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0359 : BasePool := (.leaf ⟨((-3259, 3188, 1640), (-1780,
    485, -4480),
    (-3112, -3616, 845)), 1, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0360 : BasePool := (.leaf ⟨((3355, 3020, -1760), (-3124,
    3685, 368), (1568,
    880, 4499)), 3, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0361 : BasePool := (.node gPool1p44_pool44_part_0359
    gPool1p44_pool44_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0362 : BasePool := (.node gPool1p44_pool44_part_0358
    gPool1p44_pool44_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0363 : BasePool := (.node gPool1p44_pool44_part_0355
    gPool1p44_pool44_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0364 : BasePool := (.leaf ⟨((-2387, -520, -4184), (40,
    4805,
    -620), (4216, -340, -2363)), 3, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0365 : BasePool := (.leaf ⟨((-4475, -1720, -700), (-1816,
    4435, 712),
    (388, 920, -4741)), 4, 2, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0366 : BasePool := (.node gPool1p44_pool44_part_0364
    gPool1p44_pool44_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0367 : BasePool := (.leaf ⟨((1571, -4580, 172), (-628,
    -35,
    4804),
    (-4540, -1580, -605)), 4, 3, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0368 : BasePool := (.leaf ⟨((-1531, -3560, 2908), (392,
    -3155, -3656),
    (4580, -920, 1285)), 4, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0369 : BasePool := (.node gPool1p44_pool44_part_0367
    gPool1p44_pool44_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0370 : BasePool := (.node gPool1p44_pool44_part_0366
    gPool1p44_pool44_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0371 : BasePool := (.leaf ⟨((4165, -1624, 1868), (680,
    -2765,
    -3920), (2380, 3632, -2149)), 4, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0372 : BasePool := (.leaf ⟨((-4795, -692, -56), (-140,
    581,
    4808),
    (-680, 4760, -595)), 4, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0373 : BasePool := (.node gPool1p44_pool44_part_0371
    gPool1p44_pool44_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0374 : BasePool := (.leaf ⟨((-2915, -3820, 620), (3868,
    -2851, 620),
    (-124, 868, 4765)), 4, 1, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0375 : BasePool := (.leaf ⟨((2845, 3740, -1180), (-3700,
    3043, 724), (1300,
    476, 4643)), 4, 5, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0376 : BasePool := (.node gPool1p44_pool44_part_0374
    gPool1p44_pool44_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0377 : BasePool := (.node gPool1p44_pool44_part_0373
    gPool1p44_pool44_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0378 : BasePool := (.node gPool1p44_pool44_part_0370
    gPool1p44_pool44_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0379 : BasePool := (.node gPool1p44_pool44_part_0363
    gPool1p44_pool44_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0380 : BasePool := (.node gPool1p44_pool44_part_0348
    gPool1p44_pool44_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0381 : BasePool := (.node gPool1p44_pool44_part_0317
    gPool1p44_pool44_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0382 : BasePool := (.leaf ⟨((-1445,
    3740, 2720), (-2020, 2053, -3896), (-4160, -2296, 947)), 4, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0383 : BasePool := (.leaf ⟨((4655, 190,
    1330), (950, -3857, -2774), (950, 2926, -3743)), 4, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0384 : BasePool := (.node gPool1p44_pool44_part_0382
    gPool1p44_pool44_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0385 : BasePool := (.leaf ⟨((-1445, -3740,
    -2720), (2020, 2053, -3896), (4160, -2296, 947)), 1, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0386 : BasePool := (.leaf ⟨((4165, 1036, 2248),
    (-2380, 2885, 3080), (-680, -3752, 2989)), 1, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0387 : BasePool := (.node gPool1p44_pool44_part_0385
    gPool1p44_pool44_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0388 : BasePool := (.node gPool1p44_pool44_part_0384
    gPool1p44_pool44_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0389 : BasePool := (.leaf ⟨((-187,
    3020, 3784), (-2380, -3355, 2560), (4216, -1760, 1613)), 2, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0390 : BasePool := (.leaf ⟨((101, -2732,
    -4000), (340, 3995, -2720), (4832, -224, 275)), 3, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0391 : BasePool := (.node gPool1p44_pool44_part_0389
    gPool1p44_pool44_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0392 : BasePool := (.leaf ⟨((205, 3920,
    2840), (3280, -2203, 2804), (3560, 1804, -2747)), 4, 6, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0393 : BasePool := (.leaf ⟨((-3485, -476, -3332),
    (-2380, -3043, 2924), (-2380, 3740, 1955)), 1, 6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0394 : BasePool := (.node gPool1p44_pool44_part_0392
    gPool1p44_pool44_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0395 : BasePool := (.node gPool1p44_pool44_part_0391
    gPool1p44_pool44_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0396 : BasePool := (.node gPool1p44_pool44_part_0388
    gPool1p44_pool44_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0397 : BasePool := (.leaf ⟨((2405, -4112, -884), (3440,
    2509, -2312), (2420, 520, 4165)), 4, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0398 : BasePool := (.leaf ⟨((2363,
    -620, 4184), (340, 4805, 520), (-4216, 40, 2387)), 3, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0399 : BasePool := (.node gPool1p44_pool44_part_0397
    gPool1p44_pool44_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0400 : BasePool := (.leaf ⟨((1955,
    -4148, 1564), (-4420, -1955, 340), (340, -1564, -4573)), 4, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0401 : BasePool := (.leaf ⟨((-3231, -2070,
    2958), (3390, -3105, 1530), (1242, 3090, 3519)), 0, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0402 : BasePool := (.node gPool1p44_pool44_part_0400
    gPool1p44_pool44_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0403 : BasePool := (.node gPool1p44_pool44_part_0399
    gPool1p44_pool44_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0404 : BasePool := (.leaf ⟨((-3375,
    -3066, 1638), (-3150, 3663, 366), (-1470, -810, -4545)), 0, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0405 : BasePool := (.leaf ⟨((4575, -1494,
    -558), (450, -417, 4806), (-1530, -4590, -255)), 0, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0406 : BasePool := (.node gPool1p44_pool44_part_0404
    gPool1p44_pool44_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0407 : BasePool := (.leaf ⟨((2175, 4302,
    -486), (1530, -255, 4590), (4050, -2214, -1473)), 0, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0408 : BasePool := (.leaf ⟨((3685, 880, -3020),
    (-2896, 2765, -2728), (1228, 3880, 2629)), 1, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0409 : BasePool := (.node gPool1p44_pool44_part_0407
    gPool1p44_pool44_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0410 : BasePool := (.node gPool1p44_pool44_part_0406
    gPool1p44_pool44_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0411 : BasePool := (.node gPool1p44_pool44_part_0403
    gPool1p44_pool44_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0412 : BasePool := (.node gPool1p44_pool44_part_0396
    gPool1p44_pool44_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0413 : BasePool := (.leaf ⟨((-3995, 340, -2720), (1580,
    -3643, -2776), (-2240, -3176, 2893)), 1, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0414 : BasePool := (.leaf ⟨((-2125, -4216, 1088), (1720,
    -1925, -4100), (4000, -1412, 2341)), 1, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0415 : BasePool := (.node gPool1p44_pool44_part_0413
    gPool1p44_pool44_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0416 : BasePool := (.leaf ⟨((-2779, 2000, -3428), (1328,
    -3475, -3104), (-3740, -2720, 1445)), 2, 3, 7,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0417 : BasePool := (.leaf ⟨((-2555, -3656, 1892), (1720,
    1075, 4400), (-3740, 2992, 731)), 2, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0418 : BasePool := (.node gPool1p44_pool44_part_0416
    gPool1p44_pool44_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0419 : BasePool := (.node gPool1p44_pool44_part_0415
    gPool1p44_pool44_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0420 : BasePool := (.leaf ⟨((3685, -368, -3124), (-880,
    4499, -1568), (3020, 1760, 3355)), 2, 5,
    16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0421 : BasePool := (.leaf ⟨((739, 620, -4748), (3748,
    2915,
    964), (2980, -3820, -35)), 3, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0422 : BasePool := (.node gPool1p44_pool44_part_0420
    gPool1p44_pool44_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0423 : BasePool := (.leaf ⟨((-1885, 4420, -620), (-4396,
    -1955, -572), (-772, 340, 4771)), 4, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0424 : BasePool := (.leaf ⟨((3685, 3020, -880), (-3124,
    3355, -1568), (-368, 1760, 4499)), 4, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0425 : BasePool := (.node gPool1p44_pool44_part_0423
    gPool1p44_pool44_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0426 : BasePool := (.node gPool1p44_pool44_part_0422
    gPool1p44_pool44_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0427 : BasePool := (.node gPool1p44_pool44_part_0419
    gPool1p44_pool44_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0428 : BasePool := (.leaf ⟨((-827, 1400, -4564), (4760,
    595,
    -680), (364, -4600, -1477)), 4,
    3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0429 : BasePool := (.leaf ⟨((-1573, 4480, 964), (-4000,
    -845, -2600), (-2236, -1640, 3973)), 4, 3,
    13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0430 : BasePool := (.node gPool1p44_pool44_part_0428
    gPool1p44_pool44_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0431 : BasePool := (.leaf ⟨((-805, -4580, 1360), (-740,
    -1243, -4624), (4720, -976, -493)), 4, 5,
    4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0432 : BasePool := (.leaf ⟨((2245, -812, 4216), (-340,
    4709,
    1088), (-4280, -800, 2125)), 1, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0433 : BasePool := (.node gPool1p44_pool44_part_0431
    gPool1p44_pool44_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0434 : BasePool := (.node gPool1p44_pool44_part_0430
    gPool1p44_pool44_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0435 : BasePool := (.leaf ⟨((595, 4760, -680), (-1640,
    845,
    4480), (4520, -320, 1715)), 3, 0, 15,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0436 : BasePool := (.leaf ⟨((2565, -2280, -3420), (1368,
    4275, -1824), (3876, 0, 2907)), 0, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0437 : BasePool := (.node gPool1p44_pool44_part_0435
    gPool1p44_pool44_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0438 : BasePool := (.leaf ⟨((2385, -3714, -1998), (1530,
    -1377, 4386), (-3930, -2790, 495)), 0, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0439 : BasePool := (.leaf ⟨((3519, -2958, -1530), (3258,
    3519, 690), (690, -1530, 4545)), 0, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0440 : BasePool := (.node gPool1p44_pool44_part_0438
    gPool1p44_pool44_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0441 : BasePool := (.node gPool1p44_pool44_part_0437
    gPool1p44_pool44_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0442 : BasePool := (.node gPool1p44_pool44_part_0434
    gPool1p44_pool44_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0443 : BasePool := (.node gPool1p44_pool44_part_0427
    gPool1p44_pool44_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0444 : BasePool := (.node gPool1p44_pool44_part_0412
    gPool1p44_pool44_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0445 : BasePool := (.leaf ⟨((945, 714, 4698), (4590,
    -1377,
    -714), (1230,
    4590, -945)), 0, 6, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0446 : BasePool := (.leaf ⟨((1071, 4590, 1122), (-2310,
    -495, 4230), (4122, -1470,
    2079)), 0, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0447 : BasePool := (.node gPool1p44_pool44_part_0445
    gPool1p44_pool44_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0448 : BasePool := (.leaf ⟨((4429, -1760, -872), (-128,
    -2405, 4204), (-1960,
    -3820, -2245)), 1, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0449 : BasePool := (.leaf ⟨((773, -1564, 4520), (3364,
    -3077, -1640), (3400, 3400,
    595)), 1, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0450 : BasePool := (.node gPool1p44_pool44_part_0448
    gPool1p44_pool44_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0451 : BasePool := (.node gPool1p44_pool44_part_0447
    gPool1p44_pool44_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0452 : BasePool := (.leaf ⟨((4435, 520, -1880), (-1768,
    -901, -4420), (-824,
    4732, -635)), 1, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0453 : BasePool := (.leaf ⟨((-3077, 136, -3740), (-2264,
    -3923, 1720), (-2980, 2840,
    2555)), 1, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0454 : BasePool := (.node gPool1p44_pool44_part_0452
    gPool1p44_pool44_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0455 : BasePool := (.leaf ⟨((-2275, 4100, 1220), (1972,
    -221, 4420), (3796, 2572,
    -1565)), 1, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0456 : BasePool := (.leaf ⟨((-3995, 1360, 2380), (-2320,
    563, -4216), (-1460, -4616,
    187)), 1, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0457 : BasePool := (.node gPool1p44_pool44_part_0455
    gPool1p44_pool44_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0458 : BasePool := (.node gPool1p44_pool44_part_0454
    gPool1p44_pool44_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0459 : BasePool := (.node gPool1p44_pool44_part_0451
    gPool1p44_pool44_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0460 : BasePool := (.leaf ⟨((-1715, 2968, 3424), (680,
    -3451, 3332),
    (4480, 1660, 805)), 1, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0461 : BasePool := (.leaf ⟨((4205, -640, -2320), (-2240,
    667, -4244), (880,
    4756, 283)), 1, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0462 : BasePool := (.node gPool1p44_pool44_part_0460
    gPool1p44_pool44_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0463 : BasePool := (.leaf ⟨((595, -4760, -680), (-1400,
    -827, 4564), (-4600,
    -364, -1477)), 1, 5, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0464 : BasePool := (.leaf ⟨((-2245, -1960, -3820), (4280,
    -1363, -1816), (-340,
    -4216, 2363)), 1, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0465 : BasePool := (.node gPool1p44_pool44_part_0463
    gPool1p44_pool44_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0466 : BasePool := (.node gPool1p44_pool44_part_0462
    gPool1p44_pool44_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0467 : BasePool := (.leaf ⟨((1915, -1592, 4156), (-3880,
    1619, 2408),
    (-2180, -4280, -635)), 1, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0468 : BasePool := (.leaf ⟨((1445, 3104, 3428), (-2720,
    3475, -2000),
    (-3740, -1328, 2779)), 1, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0469 : BasePool := (.node gPool1p44_pool44_part_0467
    gPool1p44_pool44_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0470 : BasePool := (.leaf ⟨((-2747, -1496, -3700), (296,
    4403,
    -2000), (3980, -1360, -2405)), 2, 1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0471 : BasePool := (.leaf ⟨((-4165, 680, 2380), (392,
    4781,
    -680),
    (-2444, -392, -4165)), 2, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0472 : BasePool := (.node gPool1p44_pool44_part_0470
    gPool1p44_pool44_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0473 : BasePool := (.node gPool1p44_pool44_part_0469
    gPool1p44_pool44_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0474 : BasePool := (.node gPool1p44_pool44_part_0466
    gPool1p44_pool44_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0475 : BasePool := (.node gPool1p44_pool44_part_0459
    gPool1p44_pool44_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0476 : BasePool := (.leaf ⟨((-1939, -1552,
    -4160), (-880, -4315, 2020), (-4352, 1564, 1445)), 2, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0477 : BasePool := (.leaf ⟨((-901, -1768, 4420),
    (-520, -4435, -1880), (4732, -824, 635)), 2, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0478 : BasePool := (.node gPool1p44_pool44_part_0476
    gPool1p44_pool44_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0479 : BasePool := (.leaf ⟨((1565, -4420, -1220),
    (-2924, -1955, 3332), (-3532, -340, -3299)), 2, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0480 : BasePool := (.leaf ⟨((2405, 1760, 3820), (-128,
    4429, -1960), (-4204, 872, 2245)), 2, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0481 : BasePool := (.node gPool1p44_pool44_part_0479
    gPool1p44_pool44_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0482 : BasePool := (.node gPool1p44_pool44_part_0478
    gPool1p44_pool44_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0483 : BasePool := (.leaf ⟨((635, 824, 4732),
    (-1880, 4435, -520), (-4420, -1768, 901)), 2, 5, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0484 : BasePool := (.leaf ⟨((3355, -3476, 368), (-3220,
    -2875, 2200), (-1360, -1768, -4301)), 2, 6, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0485 : BasePool := (.node gPool1p44_pool44_part_0483
    gPool1p44_pool44_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0486 : BasePool := (.leaf ⟨((-35, 628, -4804),
    (4580, 1571, 172), (1580, -4540, -605)), 2, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0487 : BasePool := (.leaf ⟨((-4195, 2180, 1060), (-140,
    -2333, 4244), (2420, 3644, 2083)), 2, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0488 : BasePool := (.node gPool1p44_pool44_part_0486
    gPool1p44_pool44_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0489 : BasePool := (.node gPool1p44_pool44_part_0485
    gPool1p44_pool44_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0490 : BasePool := (.node gPool1p44_pool44_part_0482
    gPool1p44_pool44_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0491 : BasePool := (.leaf ⟨((-947, 4160,
    2296), (-2720, 1445, -3740), (-3896, -2020, 2053)), 3, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0492 : BasePool := (.leaf ⟨((-2363, 3560,
    2284), (3400, 3155, -1400), (-2516, 920, -4037)), 3, 3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0493 : BasePool := (.node gPool1p44_pool44_part_0491
    gPool1p44_pool44_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0494 : BasePool := (.leaf ⟨((-3077, -220,
    3736), (3740, -5, 3080), (-136, 4840, 173)), 3, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0495 : BasePool := (.leaf ⟨((205, 4760, 880), (1432,
    -901, 4540), (4624, 68, -1445)), 3, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0496 : BasePool := (.node gPool1p44_pool44_part_0494
    gPool1p44_pool44_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0497 : BasePool := (.node gPool1p44_pool44_part_0493
    gPool1p44_pool44_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0498 : BasePool := (.leaf ⟨((1115, -3920, -2620),
    (-2992, -2669, 2720), (-3644, 992, -3035)), 3, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0499 : BasePool := (.leaf ⟨((2845, -2284, -3188),
    (2180, 4195, -1060), (3260, -812, 3491)), 3, 6, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0500 : BasePool := (.node gPool1p44_pool44_part_0498
    gPool1p44_pool44_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0501 : BasePool := (.leaf ⟨((1741, -3112,
    -3280), (4520, 1285, 1180), (112, -3484, 3365)), 4, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0502 : BasePool := (.leaf ⟨((1669, -508, 4520),
    (2180, 4315, -320), (-3992, 2144, 1715)), 4, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0503 : BasePool := (.node gPool1p44_pool44_part_0501
    gPool1p44_pool44_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0504 : BasePool := (.node gPool1p44_pool44_part_0500
    gPool1p44_pool44_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0505 : BasePool := (.node gPool1p44_pool44_part_0497
    gPool1p44_pool44_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0506 : BasePool := (.node gPool1p44_pool44_part_0490
    gPool1p44_pool44_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0507 : BasePool := (.node gPool1p44_pool44_part_0475
    gPool1p44_pool44_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0508 : BasePool := (.node gPool1p44_pool44_part_0444
    gPool1p44_pool44_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0509 : BasePool := (.node gPool1p44_pool44_part_0381
    gPool1p44_pool44_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p44_pool44_part_0510 : BasePool := (.node gPool1p44_pool44_part_0254
    gPool1p44_pool44_part_0509)

/-- Generated certificate root. -/
noncomputable def pool44 : BasePool := gPool1p44_pool44_part_0510

theorem pool44_ok : poolValid 17 19 dirs17 dirs19 pool44 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
