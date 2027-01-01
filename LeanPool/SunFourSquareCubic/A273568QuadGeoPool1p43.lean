/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p43 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool43` for the quad geo pool1p43 case. -/
noncomputable abbrev gPool1p43_pool43_part_0000 : BasePool := (.leaf ⟨((-3279, 3222, 1530), (1278,
    -879, 4590), (3330, 3510, -255)), 0, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0001 : BasePool := (.leaf ⟨((4421, -1972, -200), (-1780,
    -4165,
    1720), (-872, -1496, -4525)), 2, 1, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0002 : BasePool := (.node gPool1p43_pool43_part_0000
    gPool1p43_pool43_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0003 : BasePool := (.leaf ⟨((-1699, 4268, 1540), (220,
    -1565,
    4580), (4532, 1676, 355)), 2, 1, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0004 : BasePool := (.leaf ⟨((-1309, -4612, 700), (-2380,
    35,
    -4220),
    (4012, -1484, -2275)), 2, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0005 : BasePool := (.node gPool1p43_pool43_part_0003
    gPool1p43_pool43_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0006 : BasePool := (.node gPool1p43_pool43_part_0002
    gPool1p43_pool43_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0007 : BasePool := (.leaf ⟨((-251, -4760, -868), (-2632,
    -595, 4024), (-4060, 680, -2555)), 2, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0008 : BasePool := (.leaf ⟨((-3043, 3740, -476), (-1460,
    -605,
    4580), (3476, 3020, 1507)), 2, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0009 : BasePool := (.node gPool1p43_pool43_part_0007
    gPool1p43_pool43_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0010 : BasePool := (.leaf ⟨((-403, 1760, -4496), (-4000,
    2405,
    1300), (2704, 3820, 1253)), 2, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0011 : BasePool := (.leaf ⟨((-2915, -3020, 2420), (-2684,
    -605, -3988),
    (2788, -3740, -1309)), 2, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0012 : BasePool := (.node gPool1p43_pool43_part_0010
    gPool1p43_pool43_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0013 : BasePool := (.node gPool1p43_pool43_part_0009
    gPool1p43_pool43_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0014 : BasePool := (.node gPool1p43_pool43_part_0006
    gPool1p43_pool43_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0015 : BasePool := (.leaf ⟨((-2669, 1360, -3808),
    (592, 4645, 1244), (4000, 220, -2725)), 2, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0016 : BasePool := (.leaf ⟨((1885, -3980, -2020), (-3908,
    -2531, 1340), (-2156, 1108, -4195)), 2, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0017 : BasePool := (.node gPool1p43_pool43_part_0015
    gPool1p43_pool43_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0018 : BasePool := (.leaf ⟨((1955, -4420, 340),
    (-2380, -733, 4156), (-3740, -1844, -2467)), 2, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0019 : BasePool := (.leaf ⟨((4165, -2380, -680), (308,
    1819, -4480), (2456, 3808, 1715)), 3, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0020 : BasePool := (.node gPool1p43_pool43_part_0018
    gPool1p43_pool43_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0021 : BasePool := (.node gPool1p43_pool43_part_0017
    gPool1p43_pool43_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0022 : BasePool := (.leaf ⟨((1885, -4420, -620),
    (-1972, -221, -4420), (4004, 1972, -1885)), 3, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0023 : BasePool := (.leaf ⟨((539, -4748, 800), (2060,
    955, 4280), (-4352, -136, 2125)), 3, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0024 : BasePool := (.node gPool1p43_pool43_part_0022
    gPool1p43_pool43_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0025 : BasePool := (.leaf ⟨((1885, 3980, 2020), (3908,
    -2531, 1340), (2156, 1108, -4195)), 3, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0026 : BasePool := (.leaf ⟨((-355, -4580, -1540), (-1676,
    1565, -4268), (4532, 220, -1699)), 3, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0027 : BasePool := (.node gPool1p43_pool43_part_0025
    gPool1p43_pool43_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0028 : BasePool := (.node gPool1p43_pool43_part_0024
    gPool1p43_pool43_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0029 : BasePool := (.node gPool1p43_pool43_part_0021
    gPool1p43_pool43_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0030 : BasePool := (.node gPool1p43_pool43_part_0014
    gPool1p43_pool43_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0031 : BasePool := (.leaf ⟨((-3043, -3740, 476), (3700,
    -2845, 1300), (-724, 1180, 4643)), 3, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0032 : BasePool := (.leaf ⟨((-1883, 4220, 1456), (1660,
    -805, 4480), (4144, 2240, -1133)), 3, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0033 : BasePool := (.node gPool1p43_pool43_part_0031
    gPool1p43_pool43_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0034 : BasePool := (.leaf ⟨((-1075, -4280, 2000), (584,
    1915, 4412), (-4688, 1220, 91)), 3, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0035 : BasePool := (.leaf ⟨((773,
    -4520, -1564), (-3400, 595, -3400), (3364, 1640, -3077)), 3, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0036 : BasePool := (.node gPool1p43_pool43_part_0034
    gPool1p43_pool43_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0037 : BasePool := (.node gPool1p43_pool43_part_0033
    gPool1p43_pool43_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0038 : BasePool := (.leaf ⟨((-4667, 980, 856), (340,
    3995,
    -2720), (-1256, -2560, -3917)), 3, 3, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0039 : BasePool := (.leaf ⟨((-901,
    -3332, -3400), (-2180, 3365, -2720), (4232, 1024, -2125)), 3, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0040 : BasePool := (.node gPool1p43_pool43_part_0038
    gPool1p43_pool43_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0041 : BasePool := (.leaf ⟨((-4763, 884, -80), (116, 187,
    -4840), (-880, -4760, -205)), 3, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0042 : BasePool := (.leaf ⟨((-1517,
    3056, -3440), (-4144, 667, 2420), (2000, 3700, 2405)), 3, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0043 : BasePool := (.node gPool1p43_pool43_part_0041
    gPool1p43_pool43_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0044 : BasePool := (.node gPool1p43_pool43_part_0040
    gPool1p43_pool43_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0045 : BasePool := (.node gPool1p43_pool43_part_0037
    gPool1p43_pool43_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0046 : BasePool := (.leaf ⟨((-1309, 4612, -700), (2380,
    35,
    -4220), (-4012, -1484, -2275)), 3, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0047 : BasePool := (.leaf ⟨((-3155, -3400, -1400), (1880,
    -3077, 3236), (-3160, 1564, 3323)), 3, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0048 : BasePool := (.node gPool1p43_pool43_part_0046
    gPool1p43_pool43_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0049 : BasePool := (.leaf ⟨((-205, 4624, -1432), (-880,
    -1445, -4540), (-4760, 68, 901)), 3, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0050 : BasePool := (.leaf ⟨((3355, -3124, -1568), (-3020,
    -3685, 880), (-1760, 368, -4499)), 3, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0051 : BasePool := (.node gPool1p43_pool43_part_0049
    gPool1p43_pool43_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0052 : BasePool := (.node gPool1p43_pool43_part_0048
    gPool1p43_pool43_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0053 : BasePool := (.leaf ⟨((4645, -592, -1244), (-1360,
    -2669, -3808), (-220, 4000, -2725)), 3, 6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0054 : BasePool := (.leaf ⟨((3035, -3644, 992), (2620,
    1115,
    -3920), (2720, 2992, 2669)), 3, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0055 : BasePool := (.node gPool1p43_pool43_part_0053
    gPool1p43_pool43_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0056 : BasePool := (.leaf ⟨((3677, -1564, 2740), (-1036,
    -4573, -1220), (2980, 340, -3805)), 2, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0057 : BasePool := (.leaf ⟨((2501, 2968, 2900), (3560,
    205,
    -3280), (-2132, 3824, -2075)), 3, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0058 : BasePool := (.node gPool1p43_pool43_part_0056
    gPool1p43_pool43_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0059 : BasePool := (.node gPool1p43_pool43_part_0055
    gPool1p43_pool43_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0060 : BasePool := (.node gPool1p43_pool43_part_0052
    gPool1p43_pool43_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0061 : BasePool := (.node gPool1p43_pool43_part_0045
    gPool1p43_pool43_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0062 : BasePool := (.node gPool1p43_pool43_part_0030
    gPool1p43_pool43_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0063 : BasePool := (.leaf ⟨((2501, -3560, 2132), (2968,
    -205, -3824), (2900, 3280,
    2075)), 3, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0064 : BasePool := (.leaf ⟨((-3485, 3220, 980), (-2380,
    -3355, 2560), (2380, 1360, 3995)),
    2, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0065 : BasePool := (.node gPool1p43_pool43_part_0063
    gPool1p43_pool43_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0066 : BasePool := (.leaf ⟨((-3355, 1568, 3124), (-1760,
    -4499, 368), (3020, -880, 3685)),
    2, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0067 : BasePool := (.leaf ⟨((355, 2740, 3980), (340,
    -3995,
    2720), (4820, 80, -485)), 2, 0, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0068 : BasePool := (.node gPool1p43_pool43_part_0066
    gPool1p43_pool43_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0069 : BasePool := (.node gPool1p43_pool43_part_0065
    gPool1p43_pool43_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0070 : BasePool := (.leaf ⟨((-3035, 2320, -2980), (-464,
    3565, 3248), (3748, 2320, -2011)),
    2, 2, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0071 : BasePool := (.leaf ⟨((1445, -1360, 4420), (-640,
    -4645, -1220), (4580, -220, -1565)), 2, 0,
    7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0072 : BasePool := (.node gPool1p43_pool43_part_0070
    gPool1p43_pool43_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0073 : BasePool := (.leaf ⟨((3589, -3080, 1052), (2552,
    3635, 1936), (-2020, -880, 4315)), 2, 2,
    16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0074 : BasePool := (.leaf ⟨((-283, -4756, 880), (4244,
    -667,
    -2240), (2320, 640, 4205)), 2, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0075 : BasePool := (.node gPool1p43_pool43_part_0073
    gPool1p43_pool43_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0076 : BasePool := (.node gPool1p43_pool43_part_0072
    gPool1p43_pool43_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0077 : BasePool := (.node gPool1p43_pool43_part_0069
    gPool1p43_pool43_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0078 : BasePool := (.leaf ⟨((-1075, 1720, 4400), (-3656,
    2555, -1892), (-2992, -3740, 731)),
    3, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0079 : BasePool := (.leaf ⟨((4545, 366, 1638), (-810,
    -3663,
    3066), (1470, -3150, -3375)), 0, 5, 9,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0080 : BasePool := (.node gPool1p43_pool43_part_0078
    gPool1p43_pool43_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0081 : BasePool := (.leaf ⟨((1071, 3150, 3522), (-2550,
    -2655, 3150), (3978, -2550, 1071)), 0, 3, 18,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0082 : BasePool := (.leaf ⟨((-1445, 2020, 4160), (4420,
    1885, 620), (-1360, 3980, -2405)), 2, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0083 : BasePool := (.node gPool1p43_pool43_part_0081
    gPool1p43_pool43_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0084 : BasePool := (.node gPool1p43_pool43_part_0080
    gPool1p43_pool43_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0085 : BasePool := (.leaf ⟨((2529, -4050, 822), (-3930,
    -2655, -990), (1278, -150, -4671)), 0, 2,
    12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0086 : BasePool := (.leaf ⟨((3825, -1530, -2550), (-1662,
    -4545, 234), (-2466, 690, -4113)), 0, 2, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0087 : BasePool := (.node gPool1p43_pool43_part_0085
    gPool1p43_pool43_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0088 : BasePool := (.leaf ⟨((-945, 2322, -4146), (1770,
    4095, 1890), (4410, -1146, -1647)), 0, 6,
    13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0089 : BasePool := (.leaf ⟨((2405, 620, -4160), (-3476,
    -2405, -2368), (-2368, 4160, -749)), 2, 2, 12,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0090 : BasePool := (.node gPool1p43_pool43_part_0088
    gPool1p43_pool43_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0091 : BasePool := (.node gPool1p43_pool43_part_0087
    gPool1p43_pool43_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0092 : BasePool := (.node gPool1p43_pool43_part_0084
    gPool1p43_pool43_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0093 : BasePool := (.node gPool1p43_pool43_part_0077
    gPool1p43_pool43_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0094 : BasePool := (.leaf ⟨((-3995, 1972, 1904), (-1460,
    -4379, 1472),
    (2320, 640, 4205)), 2, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0095 : BasePool := (.leaf ⟨((-667, -2240, 4244), (-640,
    -4205, -2320), (4756,
    -880, 283)), 3, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0096 : BasePool := (.node gPool1p43_pool43_part_0094
    gPool1p43_pool43_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0097 : BasePool := (.leaf ⟨((4205, 2320, -640), (-880,
    283,
    -4756), (-2240,
    4244, 667)), 3, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0098 : BasePool := (.leaf ⟨((1445, -3260, -3280), (4420,
    -37, 1984), (-1360, -3584,
    2963)), 3, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0099 : BasePool := (.node gPool1p43_pool43_part_0097
    gPool1p43_pool43_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0100 : BasePool := (.node gPool1p43_pool43_part_0096
    gPool1p43_pool43_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0101 : BasePool := (.leaf ⟨((-1075, -3656, -2992),
    (-1720,
    -2555, 3740),
    (-4400, 1892, -731)), 3, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0102 : BasePool := (.leaf ⟨((955, -3880, 2740), (920,
    2893,
    3776), (-4660,
    -224, 1307)), 3, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0103 : BasePool := (.node gPool1p43_pool43_part_0101
    gPool1p43_pool43_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0104 : BasePool := (.leaf ⟨((2597, 1220, 3904), (1220,
    -4645, 640), (3904,
    640, -2797)), 2, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0105 : BasePool := (.leaf ⟨((5, 3080, -3740), (-4840,
    173,
    136), (220, 3736, 3077)),
    2, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0106 : BasePool := (.node gPool1p43_pool43_part_0104
    gPool1p43_pool43_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0107 : BasePool := (.node gPool1p43_pool43_part_0103
    gPool1p43_pool43_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0108 : BasePool := (.node gPool1p43_pool43_part_0100
    gPool1p43_pool43_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0109 : BasePool := (.leaf ⟨((5, -3080, 3740), (4840, 173,
    136), (-220,
    3736, 3077)), 3, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0110 : BasePool := (.leaf ⟨((-355, 1540, 4580), (340,
    -4573,
    1564), (4820, 436,
    227)), 3, 6, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0111 : BasePool := (.node gPool1p43_pool43_part_0109
    gPool1p43_pool43_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0112 : BasePool := (.leaf ⟨((989, -4060, 2452), (-4148,
    -1955, -1564), (2300, -1780,
    -3875)), 2, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0113 : BasePool := (.leaf ⟨((4195, 2180, 1060), (-2284,
    2845, 3188), (812, -3260, 3491)),
    3, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0114 : BasePool := (.node gPool1p43_pool43_part_0112
    gPool1p43_pool43_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0115 : BasePool := (.node gPool1p43_pool43_part_0111
    gPool1p43_pool43_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0116 : BasePool := (.leaf ⟨((-2669, -1360, 3808), (-592,
    4645, 1244), (-4000, 220,
    -2725)), 3, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0117 : BasePool := (.leaf ⟨((-2075, 3824, -2132), (-3280,
    205, 3560), (2900, 2968,
    2501)), 3, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0118 : BasePool := (.node gPool1p43_pool43_part_0116
    gPool1p43_pool43_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0119 : BasePool := (.leaf ⟨((-355, -1540, -4580), (-340,
    -4573, 1564), (-4820, 436,
    227)), 2, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0120 : BasePool := (.leaf ⟨((2725, 1244, 3808), (-220,
    4645,
    -1360), (-4000, 592, 2669)), 3,
    6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0121 : BasePool := (.node gPool1p43_pool43_part_0119
    gPool1p43_pool43_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0122 : BasePool := (.node gPool1p43_pool43_part_0118
    gPool1p43_pool43_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0123 : BasePool := (.node gPool1p43_pool43_part_0115
    gPool1p43_pool43_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0124 : BasePool := (.node gPool1p43_pool43_part_0108
    gPool1p43_pool43_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0125 : BasePool := (.node gPool1p43_pool43_part_0093
    gPool1p43_pool43_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0126 : BasePool := (.node gPool1p43_pool43_part_0062
    gPool1p43_pool43_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0127 : BasePool := (.leaf ⟨((-1885, -3980, -2020),
    (3164, 355, -3652), (3148, -2740, 2461)), 3, 3, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0128 : BasePool := (.leaf ⟨((4205, -2320, 640), (880,
    283, -4756), (2240, 4244, 667)), 2, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0129 : BasePool := (.node gPool1p43_pool43_part_0127
    gPool1p43_pool43_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0130 : BasePool := (.leaf ⟨((3553, -2546, -2090), (646,
    3553, -3230), (3230, 2090, 2945)), 1, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0131 : BasePool := (.leaf ⟨((3995, -2380, 1360), (1972,
    4165,
    1496), (-1904, -680, 4403)), 2, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0132 : BasePool := (.node gPool1p43_pool43_part_0130
    gPool1p43_pool43_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0133 : BasePool := (.node gPool1p43_pool43_part_0129
    gPool1p43_pool43_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0134 : BasePool := (.leaf ⟨((-1445, 4160, -2020),
    (-1360, -2405, -3980), (-4420, -620, 1885)), 4, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0135 : BasePool := (.leaf ⟨((3365, -3280, -1180),
    (-2720, -1445, -3740), (2180, 3260, -2845)), 1, 0, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0136 : BasePool := (.node gPool1p43_pool43_part_0134
    gPool1p43_pool43_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0137 : BasePool := (.leaf ⟨((-4445, 1780,
    -740), (-980, -485, 4720), (1660, 4480, 805)), 1, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0138 : BasePool := (.leaf ⟨((1445, 4160, 2020),
    (-1360, 2405, -3980), (-4420, 620, 1885)), 2, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0139 : BasePool := (.node gPool1p43_pool43_part_0137
    gPool1p43_pool43_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0140 : BasePool := (.node gPool1p43_pool43_part_0136
    gPool1p43_pool43_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0141 : BasePool := (.node gPool1p43_pool43_part_0133
    gPool1p43_pool43_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0142 : BasePool := (.leaf ⟨((-205, -4760, -880), (-2840,
    -595, 3880), (-3920, 680, -2765)), 3, 0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0143 : BasePool := (.leaf ⟨((-2765, -3920, -680), (-880,
    -205, 4760), (-3880, 2840, -595)), 1, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0144 : BasePool := (.node gPool1p43_pool43_part_0142
    gPool1p43_pool43_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0145 : BasePool := (.leaf ⟨((205, -4760, 880), (-1432,
    -901,
    -4540), (4624, -68, -1445)), 1, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0146 : BasePool := (.leaf ⟨((-3379,
    -472, 3440), (40, -4805, -620), (3472, -404, 3355)), 1, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0147 : BasePool := (.node gPool1p43_pool43_part_0145
    gPool1p43_pool43_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0148 : BasePool := (.node gPool1p43_pool43_part_0144
    gPool1p43_pool43_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0149 : BasePool := (.leaf ⟨((4195, -140, -2420), (1628,
    -3421, 3020), (-1796, -3428, -2915)), 1, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0150 : BasePool := (.leaf ⟨((389, 2552, 4100), (-3160,
    3245,
    -1720), (-3652, -2536, 1925)), 1, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0151 : BasePool := (.node gPool1p43_pool43_part_0149
    gPool1p43_pool43_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0152 : BasePool := (.leaf ⟨((251, -4060, -2632), (-868,
    2555, -4024), (4760, 680, -595)), 1, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0153 : BasePool := (.leaf ⟨((-4403, 1960, 496), (680,
    2555,
    -4060), (-1904, -3620, -2597)), 1, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0154 : BasePool := (.node gPool1p43_pool43_part_0152
    gPool1p43_pool43_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0155 : BasePool := (.node gPool1p43_pool43_part_0151
    gPool1p43_pool43_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0156 : BasePool := (.node gPool1p43_pool43_part_0148
    gPool1p43_pool43_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0157 : BasePool := (.node gPool1p43_pool43_part_0141
    gPool1p43_pool43_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0158 : BasePool := (.leaf ⟨((805, -4580, 1360), (4324,
    1285,
    1768), (-2032, 920, 4301)), 1,
    3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0159 : BasePool := (.leaf ⟨((-1075, -3280, -3400), (2224,
    2725, -3332), (4168, -2300, 901)), 1, 3, 4,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0160 : BasePool := (.node gPool1p43_pool43_part_0158
    gPool1p43_pool43_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0161 : BasePool := (.leaf ⟨((-91, 1220, 4688), (-4412,
    1915,
    -584), (-2000, -4280, 1075)), 1, 3, 5,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0162 : BasePool := (.leaf ⟨((539, 800, 4748), (-4352,
    2125,
    136), (-2060, -4280, 955)), 1, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0163 : BasePool := (.node gPool1p43_pool43_part_0161
    gPool1p43_pool43_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0164 : BasePool := (.node gPool1p43_pool43_part_0160
    gPool1p43_pool43_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0165 : BasePool := (.leaf ⟨((485, -1780, -4480), (-4364,
    -2075, 352), (-2048, 4000, -1811)), 1, 3,
    10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0166 : BasePool := (.leaf ⟨((3995, -2380, -1360), (844,
    3355, -3392), (2608, 2560, 3181)), 1, 3, 13,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0167 : BasePool := (.node gPool1p43_pool43_part_0165
    gPool1p43_pool43_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0168 : BasePool := (.leaf ⟨((221, -340, -4828), (2972,
    -3805, 404), (-3820, -2980, 35)), 1, 3, 14,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0169 : BasePool := (.leaf ⟨((2851, -3860, -668), (-3332,
    -1955, -2924), (2060, 2180, -3805)), 1, 3, 15,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0170 : BasePool := (.node gPool1p43_pool43_part_0168
    gPool1p43_pool43_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0171 : BasePool := (.node gPool1p43_pool43_part_0167
    gPool1p43_pool43_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0172 : BasePool := (.node gPool1p43_pool43_part_0164
    gPool1p43_pool43_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0173 : BasePool := (.leaf ⟨((2885, 3080, 2380), (3752,
    -2989, -680), (1036, 2248,
    -4165)), 2, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0174 : BasePool := (.leaf ⟨((2405, -1360, -3980), (2992,
    -2669, 2720), (-2956, -3808,
    -485)), 2, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0175 : BasePool := (.node gPool1p43_pool43_part_0173
    gPool1p43_pool43_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0176 : BasePool := (.leaf ⟨((1157, 4676, 520), (3076,
    -1157,
    3560), (3560, -520,
    -3245)), 2, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0177 : BasePool := (.leaf ⟨((355, 2740, 3980), (-3652,
    -2461, 2020), (3164, -3148, 1885)),
    2, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0178 : BasePool := (.node gPool1p43_pool43_part_0176
    gPool1p43_pool43_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0179 : BasePool := (.node gPool1p43_pool43_part_0175
    gPool1p43_pool43_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0180 : BasePool := (.leaf ⟨((-4189, 1460, 1948), (1852,
    -605, 4436), (1580, 4580,
    -35)), 2, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0181 : BasePool := (.leaf ⟨((925, 3220, 3500), (476,
    3485,
    -3332), (-4732, 980, 349)), 2, 2,
    12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0182 : BasePool := (.node gPool1p43_pool43_part_0180
    gPool1p43_pool43_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0183 : BasePool := (.leaf ⟨((2405, -1360, -3980), (2000,
    4403, -296), (3700, -1496, 2747)), 2,
    5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0184 : BasePool := (.leaf ⟨((-2405, -4112, 884), (-3440,
    2509, 2312), (-2420, 520, -4165)), 2, 5, 4,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0185 : BasePool := (.node gPool1p43_pool43_part_0183
    gPool1p43_pool43_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0186 : BasePool := (.node gPool1p43_pool43_part_0182
    gPool1p43_pool43_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0187 : BasePool := (.node gPool1p43_pool43_part_0179
    gPool1p43_pool43_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0188 : BasePool := (.node gPool1p43_pool43_part_0172
    gPool1p43_pool43_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0189 : BasePool := (.node gPool1p43_pool43_part_0157
    gPool1p43_pool43_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0190 : BasePool := (.leaf ⟨((1955, -4420, 340), (1780,
    1123,
    4364),
    (-4060, -1636, 2077)), 2, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0191 : BasePool := (.leaf ⟨((-2075, 976, 4268), (3280,
    3475,
    800), (-2900,
    3232, -2149)), 2, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0192 : BasePool := (.node gPool1p43_pool43_part_0190
    gPool1p43_pool43_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0193 : BasePool := (.leaf ⟨((-845, -4568, 1376), (4760,
    -901, -68), (320,
    1340, 4645)), 2, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0194 : BasePool := (.leaf ⟨((-1445, 1564, 4352), (4580,
    1115, 1120), (-640, 4448,
    -1811)), 2, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0195 : BasePool := (.node gPool1p43_pool43_part_0193
    gPool1p43_pool43_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0196 : BasePool := (.node gPool1p43_pool43_part_0192
    gPool1p43_pool43_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0197 : BasePool := (.leaf ⟨((1565, 4420, 1220), (2572,
    221,
    -4100),
    (-3796, 1972, -2275)), 3, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0198 : BasePool := (.leaf ⟨((-667, -3056, -3700), (-4144,
    -1517, 2000),
    (-2420, 3440, -2405)), 3, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0199 : BasePool := (.node gPool1p43_pool43_part_0197
    gPool1p43_pool43_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0200 : BasePool := (.leaf ⟨((-2875, 3220, -2200), (3476,
    3355,
    368), (1768, -1360, -4301)), 3, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0201 : BasePool := (.leaf ⟨((-35, 3620, 3220), (4844,
    -35,
    92), (92,
    3220, -3619)), 3, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0202 : BasePool := (.node gPool1p43_pool43_part_0200
    gPool1p43_pool43_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0203 : BasePool := (.node gPool1p43_pool43_part_0199
    gPool1p43_pool43_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0204 : BasePool := (.node gPool1p43_pool43_part_0196
    gPool1p43_pool43_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0205 : BasePool := (.leaf ⟨((1285, 4580, -920), (-4324,
    805, -2032), (-1768, 1360, 4301)), 3, 2, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0206 : BasePool := (.leaf ⟨((595, 4520, -1640), (-4216,
    1285,
    2012), (2312, 1180, 4091)), 3, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0207 : BasePool := (.node gPool1p43_pool43_part_0205
    gPool1p43_pool43_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0208 : BasePool := (.leaf ⟨((2363, 3400, 2516), (-3560,
    3155,
    -920), (-2284, -1400, 4037)), 3, 3, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0209 : BasePool := (.leaf ⟨((-1979, 3980, -1928), (2828,
    -485,
    -3904), (-3400, -2720, -2125)), 3, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0210 : BasePool := (.node gPool1p43_pool43_part_0208
    gPool1p43_pool43_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0211 : BasePool := (.node gPool1p43_pool43_part_0207
    gPool1p43_pool43_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0212 : BasePool := (.leaf ⟨((2845, -1180, -3740),
    (1300, 4643, -476), (3700, -724, 3043)), 3, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0213 : BasePool := (.leaf ⟨((-2725, 2224, 3332), (-3280,
    1075, -3400), (-2300, -4168, 901)), 3, 5, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0214 : BasePool := (.node gPool1p43_pool43_part_0212
    gPool1p43_pool43_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0215 : BasePool := (.leaf ⟨((-1445, -1564, -4352),
    (-4580, 1115, 1120), (640, 4448, -1811)), 3, 5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0216 : BasePool := (.leaf ⟨((-1885, -3908, 2156), (-3980,
    2531, 1108), (-2020, -1340, -4195)), 3, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0217 : BasePool := (.node gPool1p43_pool43_part_0215
    gPool1p43_pool43_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0218 : BasePool := (.node gPool1p43_pool43_part_0214
    gPool1p43_pool43_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0219 : BasePool := (.node gPool1p43_pool43_part_0211
    gPool1p43_pool43_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0220 : BasePool := (.node gPool1p43_pool43_part_0204
    gPool1p43_pool43_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0221 : BasePool := (.leaf ⟨((1955, 4420, -340), (2380,
    -733,
    4156), (3740, -1844, -2467)), 3, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0222 : BasePool := (.leaf ⟨((4613,
    -1316, -680), (-484, 763, -4760), (1400, 4600, 595)), 4, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0223 : BasePool := (.node gPool1p43_pool43_part_0221
    gPool1p43_pool43_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0224 : BasePool := (.leaf ⟨((-485,
    -4480, -1780), (-2048, 1811, -4000), (4364, 352, -2075)), 4, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0225 : BasePool := (.leaf ⟨((1573,
    -2236, -4000), (964, -3973, 2600), (-4480, -1640, -845)), 4, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0226 : BasePool := (.node gPool1p43_pool43_part_0224
    gPool1p43_pool43_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0227 : BasePool := (.node gPool1p43_pool43_part_0223
    gPool1p43_pool43_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0228 : BasePool := (.leaf ⟨((-2629, 2728, -3020), (3880,
    2765, -880), (1228, -2896, -3685)), 4, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0229 : BasePool := (.leaf ⟨((-2363, -1684, -3880), (2516,
    3013, -2840), (3400, -3400, -595)), 4, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0230 : BasePool := (.node gPool1p43_pool43_part_0228
    gPool1p43_pool43_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0231 : BasePool := (.leaf ⟨((-91, -1220, -4688), (4412,
    1915, -584), (2000, -4280, 1075)), 4, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0232 : BasePool := (.leaf ⟨((-3227, 2240, -2836), (1120,
    -2995, -3640), (-3436, -3080, 1477)), 4, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0233 : BasePool := (.node gPool1p43_pool43_part_0231
    gPool1p43_pool43_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0234 : BasePool := (.node gPool1p43_pool43_part_0230
    gPool1p43_pool43_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0235 : BasePool := (.node gPool1p43_pool43_part_0227
    gPool1p43_pool43_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0236 : BasePool := (.leaf ⟨((-2467, 2620, 3244), (-3980,
    -355, -2740), (-1244, -4060,
    2333)), 4, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0237 : BasePool := (.leaf ⟨((1669, 2180, 3992), (508,
    -4315,
    2144), (4520, -320, -1715)),
    4, 2, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0238 : BasePool := (.node gPool1p43_pool43_part_0236
    gPool1p43_pool43_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0239 : BasePool := (.leaf ⟨((1445, 4624, -68), (-880,
    205,
    -4760), (-4540, 1432, 901)), 4,
    5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0240 : BasePool := (.leaf ⟨((-3485, 3332, 476), (980,
    349,
    4732), (3220, 3500, -925)), 4, 5, 16,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0241 : BasePool := (.node gPool1p43_pool43_part_0239
    gPool1p43_pool43_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0242 : BasePool := (.node gPool1p43_pool43_part_0238
    gPool1p43_pool43_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0243 : BasePool := (.leaf ⟨((3995, -224, -2732), (2720,
    -275, 4000), (-340, -4832, -101)),
    4, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0244 : BasePool := (.leaf ⟨((-3825, 2550, 1530), (-2754,
    -2097, -3390), (-1122, -3546, 3105)), 0,
    1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0245 : BasePool := (.node gPool1p43_pool43_part_0243
    gPool1p43_pool43_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0246 : BasePool := (.leaf ⟨((-2529, -822, 4050), (1278,
    -4671, -150), (3930, 990, 2655)), 0,
    1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0247 : BasePool := (.leaf ⟨((1445, -4160, -2020), (1360,
    2405, -3980), (4420, 620, 1885)), 3, 0, 18,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0248 : BasePool := (.node gPool1p43_pool43_part_0246
    gPool1p43_pool43_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0249 : BasePool := (.node gPool1p43_pool43_part_0245
    gPool1p43_pool43_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0250 : BasePool := (.node gPool1p43_pool43_part_0242
    gPool1p43_pool43_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0251 : BasePool := (.node gPool1p43_pool43_part_0235
    gPool1p43_pool43_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0252 : BasePool := (.node gPool1p43_pool43_part_0220
    gPool1p43_pool43_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0253 : BasePool := (.node gPool1p43_pool43_part_0189
    gPool1p43_pool43_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0254 : BasePool := (.node gPool1p43_pool43_part_0126
    gPool1p43_pool43_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0255 : BasePool := (.leaf ⟨((4445, 740, -1780),
    (1660, 805, 4480), (980, -4720, 485)), 1, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0256 : BasePool := (.leaf ⟨((3365, 3280, 1180), (2720,
    -1445, -3740), (-2180, 3260, -2845)), 4, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0257 : BasePool := (.node gPool1p43_pool43_part_0255
    gPool1p43_pool43_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0258 : BasePool := (.leaf ⟨((605, 3020, 3740), (2684,
    2915, -2788), (-3988, 2420, -1309)), 1, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0259 : BasePool := (.leaf ⟨((1445, -4576, -668), (-2720,
    -275,
    -4000), (3740, 1568, -2651)), 2, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0260 : BasePool := (.node gPool1p43_pool43_part_0258
    gPool1p43_pool43_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0261 : BasePool := (.node gPool1p43_pool43_part_0257
    gPool1p43_pool43_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0262 : BasePool := (.leaf ⟨((-2405, 4112, -884),
    (3440, 2509, 2312), (2420, 520, -4165)), 3, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0263 : BasePool := (.leaf ⟨((-3155, 1400, 3400), (3160,
    3323, 1564), (-1880, 3236, -3077)), 3, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0264 : BasePool := (.node gPool1p43_pool43_part_0262
    gPool1p43_pool43_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0265 : BasePool := (.leaf ⟨((-947, 2720, 3896), (-4160,
    1445, -2020), (-2296, -3740, 2053)), 4, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0266 : BasePool := (.leaf ⟨((1309, -700, 4612), (4012,
    -2275,
    -1484), (2380, 4220, -35)), 3, 2, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0267 : BasePool := (.node gPool1p43_pool43_part_0265
    gPool1p43_pool43_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0268 : BasePool := (.node gPool1p43_pool43_part_0264
    gPool1p43_pool43_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0269 : BasePool := (.node gPool1p43_pool43_part_0261
    gPool1p43_pool43_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0270 : BasePool := (.leaf ⟨((1445, 2020,
    -4160), (-4420, 1885, -620), (1360, 3980, 2405)), 4, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0271 : BasePool := (.leaf ⟨((355, -2740, -3980),
    (-340, -3995, 2720), (-4820, 80, -485)), 3, 0, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0272 : BasePool := (.node gPool1p43_pool43_part_0270
    gPool1p43_pool43_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0273 : BasePool := (.leaf ⟨((2875, -1720, -3500),
    (1256, 4525, -1192), (3692, -200, 3131)), 3, 2, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0274 : BasePool := (.leaf ⟨((-2531, 4100, 508), (-3092,
    -2275, 2956), (2740, 1220, 3805)), 3, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0275 : BasePool := (.node gPool1p43_pool43_part_0273
    gPool1p43_pool43_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0276 : BasePool := (.node gPool1p43_pool43_part_0272
    gPool1p43_pool43_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0277 : BasePool := (.leaf ⟨((2989, -3080,
    -2248), (-3752, -2885, -1036), (-680, 2380, -4165)), 2, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0278 : BasePool := (.leaf ⟨((2363, -3400,
    -2516), (3560, 3155, -920), (2284, -1400, 4037)), 2, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0279 : BasePool := (.node gPool1p43_pool43_part_0277
    gPool1p43_pool43_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0280 : BasePool := (.leaf ⟨((3553, 2546,
    2090), (-646, 3553, -3230), (-3230, 2090, 2945)), 4, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0281 : BasePool := (.leaf ⟨((3995, 2380, -1360),
    (-1972, 4165, 1496), (1904, -680, 4403)), 3, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0282 : BasePool := (.node gPool1p43_pool43_part_0280
    gPool1p43_pool43_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0283 : BasePool := (.node gPool1p43_pool43_part_0279
    gPool1p43_pool43_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0284 : BasePool := (.node gPool1p43_pool43_part_0276
    gPool1p43_pool43_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0285 : BasePool := (.node gPool1p43_pool43_part_0269
    gPool1p43_pool43_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0286 : BasePool := (.leaf ⟨((-1445, -4160, 2020), (1360,
    -2405, -3980), (4420, -620, 1885)), 1, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0287 : BasePool := (.leaf ⟨((-205, 4760, 880), (2840,
    -595,
    3880), (3920, 680, -2765)), 2, 0, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0288 : BasePool := (.node gPool1p43_pool43_part_0286
    gPool1p43_pool43_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0289 : BasePool := (.leaf ⟨((-4445, -1780, 740), (980,
    -485,
    4720), (-1660, 4480, 805)), 4, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0290 : BasePool := (.leaf ⟨((3825,
    1530, 2550), (1662, -4545, 234), (2466, 690, -4113)), 0, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0291 : BasePool := (.node gPool1p43_pool43_part_0289
    gPool1p43_pool43_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0292 : BasePool := (.node gPool1p43_pool43_part_0288
    gPool1p43_pool43_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0293 : BasePool := (.leaf ⟨((4113, 2466, 690), (2550,
    -3825,
    -1530), (-234, 1662, -4545)), 0, 4, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0294 : BasePool := (.leaf ⟨((-1445, -2020, -4160),
    (-4420,
    1885, 620), (1360, 3980, -2405)), 3, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0295 : BasePool := (.node gPool1p43_pool43_part_0293
    gPool1p43_pool43_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0296 : BasePool := (.leaf ⟨((-2765, 3920, 680), (880,
    -205,
    4760), (3880, 2840, -595)), 4, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0297 : BasePool := (.leaf ⟨((1669, -2180, -3992), (-508,
    -4315, 2144), (-4520, -320, -1715)), 1, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0298 : BasePool := (.node gPool1p43_pool43_part_0296
    gPool1p43_pool43_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0299 : BasePool := (.node gPool1p43_pool43_part_0295
    gPool1p43_pool43_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0300 : BasePool := (.node gPool1p43_pool43_part_0292
    gPool1p43_pool43_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0301 : BasePool := (.leaf ⟨((-2467, -2620, -3244), (3980,
    -355, -2740), (1244, -4060, 2333)), 1, 3,
    12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0302 : BasePool := (.leaf ⟨((-3227, -2240, 2836), (-1120,
    -2995, -3640), (3436, -3080, 1477)), 1, 3, 16,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0303 : BasePool := (.node gPool1p43_pool43_part_0301
    gPool1p43_pool43_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0304 : BasePool := (.leaf ⟨((4613, 1316, 680), (484, 763,
    -4760), (-1400, 4600, 595)), 1, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0305 : BasePool := (.leaf ⟨((-2629, -2728, 3020), (-3880,
    2765, -880), (-1228, -2896, -3685)), 1, 4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0306 : BasePool := (.node gPool1p43_pool43_part_0304
    gPool1p43_pool43_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0307 : BasePool := (.node gPool1p43_pool43_part_0303
    gPool1p43_pool43_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0308 : BasePool := (.leaf ⟨((1573, 2236, 4000), (-964,
    -3973, 2600), (4480, -1640, -845)), 1, 4,
    11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0309 : BasePool := (.leaf ⟨((-485, 4480, 1780), (2048,
    1811,
    -4000), (-4364, 352, -2075)), 1, 4, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0310 : BasePool := (.node gPool1p43_pool43_part_0308
    gPool1p43_pool43_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0311 : BasePool := (.leaf ⟨((-2363, 1684, 3880), (-2516,
    3013, -2840), (-3400, -3400, -595)), 1, 4,
    18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0312 : BasePool := (.leaf ⟨((1445, -4624, 68), (880, 205,
    -4760), (4540, 1432, 901)), 1, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0313 : BasePool := (.node gPool1p43_pool43_part_0311
    gPool1p43_pool43_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0314 : BasePool := (.node gPool1p43_pool43_part_0310
    gPool1p43_pool43_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0315 : BasePool := (.node gPool1p43_pool43_part_0307
    gPool1p43_pool43_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0316 : BasePool := (.node gPool1p43_pool43_part_0300
    gPool1p43_pool43_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0317 : BasePool := (.node gPool1p43_pool43_part_0285
    gPool1p43_pool43_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0318 : BasePool := (.leaf ⟨((-3485, -3332, -476), (-980,
    349, 4732), (-3220,
    3500, -925)), 1, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0319 : BasePool := (.leaf ⟨((3995, 224, 2732), (-2720,
    -275,
    4000), (340, -4832,
    -101)), 1, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0320 : BasePool := (.node gPool1p43_pool43_part_0318
    gPool1p43_pool43_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0321 : BasePool := (.leaf ⟨((-1075, -1720, -4400), (3656,
    2555, -1892), (2992,
    -3740, 731)), 2, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0322 : BasePool := (.leaf ⟨((-4667, -980, -856), (-340,
    3995, -2720), (1256, -2560,
    -3917)), 2, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0323 : BasePool := (.node gPool1p43_pool43_part_0321
    gPool1p43_pool43_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0324 : BasePool := (.node gPool1p43_pool43_part_0320
    gPool1p43_pool43_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0325 : BasePool := (.leaf ⟨((-1979, -3980, 1928), (-2828,
    -485, -3904),
    (3400, -2720, -2125)), 2, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0326 : BasePool := (.leaf ⟨((-2875, -3220, 2200), (-3476,
    3355, 368),
    (-1768, -1360, -4301)), 2, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0327 : BasePool := (.node gPool1p43_pool43_part_0325
    gPool1p43_pool43_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0328 : BasePool := (.leaf ⟨((1285, -4580, 920), (4324,
    805,
    -2032),
    (1768, 1360, 4301)), 2, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0329 : BasePool := (.leaf ⟨((-35, -3620, -3220), (-4844,
    -35, 92), (-92,
    3220, -3619)), 2, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0330 : BasePool := (.node gPool1p43_pool43_part_0328
    gPool1p43_pool43_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0331 : BasePool := (.node gPool1p43_pool43_part_0327
    gPool1p43_pool43_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0332 : BasePool := (.node gPool1p43_pool43_part_0324
    gPool1p43_pool43_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0333 : BasePool := (.leaf ⟨((595, -4520, 1640), (4216,
    1285, 2012), (-2312, 1180, 4091)), 2, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0334 : BasePool := (.leaf ⟨((4165, 2380, 680), (-308,
    1819,
    -4480), (-2456, 3808, 1715)), 2, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0335 : BasePool := (.node gPool1p43_pool43_part_0333
    gPool1p43_pool43_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0336 : BasePool := (.leaf ⟨((1565, -4420, -1220), (-2572,
    221,
    -4100), (3796, 1972, -2275)), 2, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0337 : BasePool := (.leaf ⟨((-667, 3056, 3700), (4144,
    -1517, 2000),
    (2420, 3440, -2405)), 2, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0338 : BasePool := (.node gPool1p43_pool43_part_0336
    gPool1p43_pool43_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0339 : BasePool := (.node gPool1p43_pool43_part_0335
    gPool1p43_pool43_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0340 : BasePool := (.leaf ⟨((-2725, -2224, -3332), (3280,
    1075, -3400), (2300, -4168, 901)), 2, 5, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0341 : BasePool := (.leaf ⟨((2845, 1180, 3740), (-1300,
    4643,
    -476), (-3700, -724, 3043)), 2, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0342 : BasePool := (.node gPool1p43_pool43_part_0340
    gPool1p43_pool43_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0343 : BasePool := (.leaf ⟨((-1885, 3908, -2156), (3980,
    2531,
    1108), (2020, -1340, -4195)), 2, 5, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0344 : BasePool := (.leaf ⟨((1445, 3260, 3280), (-4420,
    -37,
    1984),
    (1360, -3584, 2963)), 2, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0345 : BasePool := (.node gPool1p43_pool43_part_0343
    gPool1p43_pool43_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0346 : BasePool := (.node gPool1p43_pool43_part_0342
    gPool1p43_pool43_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0347 : BasePool := (.node gPool1p43_pool43_part_0339
    gPool1p43_pool43_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0348 : BasePool := (.node gPool1p43_pool43_part_0332
    gPool1p43_pool43_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0349 : BasePool := (.leaf ⟨((925, -3220,
    -3500), (-476, 3485, -3332), (4732, 980, 349)), 3, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0350 : BasePool := (.leaf ⟨((-4189, -1460, -1948),
    (-1852, -605, 4436), (-1580, 4580, -35)), 3, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0351 : BasePool := (.node gPool1p43_pool43_part_0349
    gPool1p43_pool43_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0352 : BasePool := (.leaf ⟨((2405, 1360, 3980),
    (-2992, -2669, 2720), (2956, -3808, -485)), 3, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0353 : BasePool := (.leaf ⟨((2885, -3080, -2380),
    (-3752, -2989, -680), (-1036, 2248, -4165)), 3, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0354 : BasePool := (.node gPool1p43_pool43_part_0352
    gPool1p43_pool43_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0355 : BasePool := (.node gPool1p43_pool43_part_0351
    gPool1p43_pool43_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0356 : BasePool := (.leaf ⟨((355,
    -2740, -3980), (3652, -2461, 2020), (-3164, -3148, 1885)), 3, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0357 : BasePool := (.leaf ⟨((1157,
    -4676, -520), (-3076, -1157, 3560), (-3560, -520, -3245)), 3, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0358 : BasePool := (.node gPool1p43_pool43_part_0356
    gPool1p43_pool43_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0359 : BasePool := (.leaf ⟨((2405, 1360, 3980), (-2000,
    4403, -296), (-3700, -1496, 2747)), 3, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0360 : BasePool := (.leaf ⟨((-845,
    4568, -1376), (-4760, -901, -68), (-320, 1340, 4645)), 3, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0361 : BasePool := (.node gPool1p43_pool43_part_0359
    gPool1p43_pool43_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0362 : BasePool := (.node gPool1p43_pool43_part_0358
    gPool1p43_pool43_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0363 : BasePool := (.node gPool1p43_pool43_part_0355
    gPool1p43_pool43_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0364 : BasePool := (.leaf ⟨((-2075, -976, -4268), (-3280,
    3475, 800), (2900, 3232, -2149)), 3, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0365 : BasePool := (.leaf ⟨((1955, 4420, -340), (-1780,
    1123, 4364), (4060, -1636, 2077)), 3, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0366 : BasePool := (.node gPool1p43_pool43_part_0364
    gPool1p43_pool43_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0367 : BasePool := (.leaf ⟨((-1075, 3280, 3400), (-2224,
    2725, -3332), (-4168, -2300, 901)), 4, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0368 : BasePool := (.leaf ⟨((805, 4580, -1360), (-4324,
    1285, 1768), (2032, 920, 4301)), 4, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0369 : BasePool := (.node gPool1p43_pool43_part_0367
    gPool1p43_pool43_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0370 : BasePool := (.node gPool1p43_pool43_part_0366
    gPool1p43_pool43_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0371 : BasePool := (.leaf ⟨((2851, 3860, 668), (3332,
    -1955,
    -2924), (-2060, 2180, -3805)), 4, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0372 : BasePool := (.leaf ⟨((221, 340, 4828), (-2972,
    -3805,
    404), (3820, -2980, 35)), 4, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0373 : BasePool := (.node gPool1p43_pool43_part_0371
    gPool1p43_pool43_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0374 : BasePool := (.leaf ⟨((3995, 2380, 1360), (-844,
    3355,
    -3392), (-2608, 2560, 3181)), 4, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0375 : BasePool := (.leaf ⟨((539,
    -800, -4748), (4352, 2125, 136), (2060, -4280, 955)), 4, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0376 : BasePool := (.node gPool1p43_pool43_part_0374
    gPool1p43_pool43_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0377 : BasePool := (.node gPool1p43_pool43_part_0373
    gPool1p43_pool43_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0378 : BasePool := (.node gPool1p43_pool43_part_0370
    gPool1p43_pool43_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0379 : BasePool := (.node gPool1p43_pool43_part_0363
    gPool1p43_pool43_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0380 : BasePool := (.node gPool1p43_pool43_part_0348
    gPool1p43_pool43_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0381 : BasePool := (.node gPool1p43_pool43_part_0317
    gPool1p43_pool43_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0382 : BasePool := (.leaf ⟨((485, 1780, 4480), (4364,
    -2075,
    352), (2048, 4000,
    -1811)), 4, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0383 : BasePool := (.leaf ⟨((251, 4060, 2632), (868,
    2555,
    -4024), (-4760, 680, -595)),
    4, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0384 : BasePool := (.node gPool1p43_pool43_part_0382
    gPool1p43_pool43_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0385 : BasePool := (.leaf ⟨((-4403, -1960, -496), (-680,
    2555, -4060), (1904, -3620,
    -2597)), 4, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0386 : BasePool := (.leaf ⟨((205, 4760, -880), (1432,
    -901,
    -4540), (-4624, -68, -1445)),
    4, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0387 : BasePool := (.node gPool1p43_pool43_part_0385
    gPool1p43_pool43_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0388 : BasePool := (.node gPool1p43_pool43_part_0384
    gPool1p43_pool43_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0389 : BasePool := (.leaf ⟨((389, -2552, -4100), (3160,
    3245, -1720), (3652, -2536,
    1925)), 4, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0390 : BasePool := (.leaf ⟨((-3379, 472, -3440), (-40,
    -4805, -620), (-3472, -404, 3355)),
    4, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0391 : BasePool := (.node gPool1p43_pool43_part_0389
    gPool1p43_pool43_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0392 : BasePool := (.leaf ⟨((4195, 140, 2420), (-1628,
    -3421, 3020), (1796, -3428, -2915)),
    4, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0393 : BasePool := (.leaf ⟨((-2531, -4100, -508), (3092,
    -2275, 2956), (-2740, 1220, 3805)), 2, 2,
    15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0394 : BasePool := (.node gPool1p43_pool43_part_0392
    gPool1p43_pool43_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0395 : BasePool := (.node gPool1p43_pool43_part_0391
    gPool1p43_pool43_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0396 : BasePool := (.node gPool1p43_pool43_part_0388
    gPool1p43_pool43_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0397 : BasePool := (.leaf ⟨((2875, 1720, 3500), (-1256,
    4525, -1192), (-3692,
    -200, 3131)), 2, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0398 : BasePool := (.leaf ⟨((2989, 3080, 2248), (3752,
    -2885, -1036), (680, 2380,
    -4165)), 3, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0399 : BasePool := (.node gPool1p43_pool43_part_0397
    gPool1p43_pool43_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0400 : BasePool := (.leaf ⟨((4445, -740, 1780), (-1660,
    805,
    4480), (-980, -4720,
    485)), 4, 0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0401 : BasePool := (.leaf ⟨((2529, 4050, -822), (3930,
    -2655, -990), (-1278, -150, -4671)),
    0, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0402 : BasePool := (.node gPool1p43_pool43_part_0400
    gPool1p43_pool43_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0403 : BasePool := (.node gPool1p43_pool43_part_0399
    gPool1p43_pool43_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0404 : BasePool := (.leaf ⟨((-947, -2720, -3896), (4160,
    1445, -2020), (2296,
    -3740, 2053)), 1, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0405 : BasePool := (.leaf ⟨((-3155, -1400, -3400),
    (-3160,
    3323, 1564), (1880, 3236,
    -3077)), 2, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0406 : BasePool := (.node gPool1p43_pool43_part_0404
    gPool1p43_pool43_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0407 : BasePool := (.leaf ⟨((1445, 4576, 668), (2720,
    -275,
    -4000), (-3740, 1568,
    -2651)), 3, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0408 : BasePool := (.leaf ⟨((605, -3020, -3740), (-2684,
    2915, -2788), (3988, 2420,
    -1309)), 4, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0409 : BasePool := (.node gPool1p43_pool43_part_0407
    gPool1p43_pool43_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0410 : BasePool := (.node gPool1p43_pool43_part_0406
    gPool1p43_pool43_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0411 : BasePool := (.node gPool1p43_pool43_part_0403
    gPool1p43_pool43_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0412 : BasePool := (.node gPool1p43_pool43_part_0396
    gPool1p43_pool43_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0413 : BasePool := (.leaf ⟨((1445, -2020, 4160), (4420,
    1885, -620), (-1360, 3980, 2405)), 1, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0414 : BasePool := (.leaf ⟨((1309, 700, -4612), (-4012,
    -2275,
    -1484), (-2380, 4220, -35)), 2, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0415 : BasePool := (.node gPool1p43_pool43_part_0413
    gPool1p43_pool43_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0416 : BasePool := (.leaf ⟨((-2529, 822, -4050), (-1278,
    -4671, -150), (-3930, 990, 2655)), 0, 4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0417 : BasePool := (.leaf ⟨((-3825, -2550, -1530), (2754,
    -2097, -3390), (1122, -3546, 3105)), 0, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0418 : BasePool := (.node gPool1p43_pool43_part_0416
    gPool1p43_pool43_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0419 : BasePool := (.node gPool1p43_pool43_part_0415
    gPool1p43_pool43_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0420 : BasePool := (.leaf ⟨((-3279, -3222,
    -1530), (-1278, -879, 4590), (-3330, 3510, -255)), 0, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0421 : BasePool := (.leaf ⟨((849, 4518, 1530),
    (-18, -1551, 4590), (4770, -810, -255)), 0, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0422 : BasePool := (.node gPool1p43_pool43_part_0420
    gPool1p43_pool43_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0423 : BasePool := (.leaf ⟨((-4763, -884, 80),
    (-116, 187, -4840), (880, -4760, -205)), 2, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0424 : BasePool := (.leaf ⟨((-901, 3332, 3400), (2180,
    3365, -2720), (-4232, 1024, -2125)), 2, 1, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0425 : BasePool := (.node gPool1p43_pool43_part_0423
    gPool1p43_pool43_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0426 : BasePool := (.node gPool1p43_pool43_part_0422
    gPool1p43_pool43_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0427 : BasePool := (.node gPool1p43_pool43_part_0419
    gPool1p43_pool43_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0428 : BasePool := (.leaf ⟨((-1517,
    -3056, 3440), (4144, 667, 2420), (-2000, 3700, 2405)), 2, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0429 : BasePool := (.leaf ⟨((773, 4520,
    1564), (3400, 595, -3400), (-3364, 1640, -3077)), 2, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0430 : BasePool := (.node gPool1p43_pool43_part_0428
    gPool1p43_pool43_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0431 : BasePool := (.leaf ⟨((-355, 4580,
    1540), (1676, 1565, -4268), (-4532, 220, -1699)), 2, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0432 : BasePool := (.leaf ⟨((-1075, 4280, -2000),
    (-584, 1915, 4412), (4688, 1220, 91)), 2, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0433 : BasePool := (.node gPool1p43_pool43_part_0431
    gPool1p43_pool43_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0434 : BasePool := (.node gPool1p43_pool43_part_0430
    gPool1p43_pool43_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0435 : BasePool := (.leaf ⟨((-1883, -4220,
    -1456), (-1660, -805, 4480), (-4144, 2240, -1133)), 2, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0436 : BasePool := (.leaf ⟨((-3043, 3740,
    -476), (-3700, -2845, 1300), (724, 1180, 4643)), 2, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0437 : BasePool := (.node gPool1p43_pool43_part_0435
    gPool1p43_pool43_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0438 : BasePool := (.leaf ⟨((1885, 4420,
    620), (1972, -221, -4420), (-4004, 1972, -1885)), 2, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0439 : BasePool := (.leaf ⟨((539, 4748, -800),
    (-2060, 955, 4280), (4352, -136, 2125)), 2, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0440 : BasePool := (.node gPool1p43_pool43_part_0438
    gPool1p43_pool43_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0441 : BasePool := (.node gPool1p43_pool43_part_0437
    gPool1p43_pool43_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0442 : BasePool := (.node gPool1p43_pool43_part_0434
    gPool1p43_pool43_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0443 : BasePool := (.node gPool1p43_pool43_part_0427
    gPool1p43_pool43_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0444 : BasePool := (.node gPool1p43_pool43_part_0412
    gPool1p43_pool43_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0445 : BasePool := (.leaf ⟨((-3155, 3400, 1400), (-1880,
    -3077, 3236), (3160, 1564, 3323)), 2, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0446 : BasePool := (.leaf ⟨((-205, -4624, 1432), (880,
    -1445, -4540), (4760, 68, 901)), 2, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0447 : BasePool := (.node gPool1p43_pool43_part_0445
    gPool1p43_pool43_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0448 : BasePool := (.leaf ⟨((4645, 592, 1244), (1360,
    -2669,
    -3808), (220, 4000, -2725)), 2, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0449 : BasePool := (.leaf ⟨((3035, 3644, -992), (-2620,
    1115, -3920), (-2720, 2992, 2669)), 2, 6, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0450 : BasePool := (.node gPool1p43_pool43_part_0448
    gPool1p43_pool43_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0451 : BasePool := (.node gPool1p43_pool43_part_0447
    gPool1p43_pool43_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0452 : BasePool := (.leaf ⟨((3355, 3124, 1568), (3020,
    -3685, 880), (1760, 368, -4499)), 2, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0453 : BasePool := (.leaf ⟨((-3043, -3740, 476), (1460,
    -605, 4580), (-3476, 3020, 1507)), 3, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0454 : BasePool := (.node gPool1p43_pool43_part_0452
    gPool1p43_pool43_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0455 : BasePool := (.leaf ⟨((-403, -1760, 4496), (4000,
    2405, 1300), (-2704, 3820, 1253)), 3, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0456 : BasePool := (.leaf ⟨((-2915, 3020, -2420), (2684,
    -605, -3988), (-2788, -3740, -1309)), 3, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0457 : BasePool := (.node gPool1p43_pool43_part_0455
    gPool1p43_pool43_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0458 : BasePool := (.node gPool1p43_pool43_part_0454
    gPool1p43_pool43_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0459 : BasePool := (.node gPool1p43_pool43_part_0451
    gPool1p43_pool43_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0460 : BasePool := (.leaf ⟨((-251, 4760, 868), (2632,
    -595,
    4024), (4060, 680, -2555)), 3, 3, 2,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0461 : BasePool := (.leaf ⟨((4421, 1972, 200), (1780,
    -4165,
    1720), (872, -1496, -4525)), 3, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0462 : BasePool := (.node gPool1p43_pool43_part_0460
    gPool1p43_pool43_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0463 : BasePool := (.leaf ⟨((-1699, -4268, -1540), (-220,
    -1565, 4580), (-4532, 1676, 355)), 3, 4, 14,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0464 : BasePool := (.leaf ⟨((4195, -2180, -1060), (2284,
    2845, 3188), (-812, -3260, 3491)), 2, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0465 : BasePool := (.node gPool1p43_pool43_part_0463
    gPool1p43_pool43_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0466 : BasePool := (.node gPool1p43_pool43_part_0462
    gPool1p43_pool43_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0467 : BasePool := (.leaf ⟨((-2075, -3824, 2132), (3280,
    205, 3560), (-2900, 2968, 2501)), 2, 6,
    13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0468 : BasePool := (.leaf ⟨((2597, -1220, -3904), (-1220,
    -4645, 640), (-3904, 640, -2797)), 3, 2, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0469 : BasePool := (.node gPool1p43_pool43_part_0467
    gPool1p43_pool43_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0470 : BasePool := (.leaf ⟨((989, 4060, -2452), (4148,
    -1955, -1564), (-2300, -1780, -3875)), 3, 3,
    13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0471 : BasePool := (.leaf ⟨((-1885, 3980, 2020), (-3164,
    355, -3652), (-3148, -2740, 2461)), 2, 2, 12,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0472 : BasePool := (.node gPool1p43_pool43_part_0470
    gPool1p43_pool43_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0473 : BasePool := (.node gPool1p43_pool43_part_0469
    gPool1p43_pool43_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0474 : BasePool := (.node gPool1p43_pool43_part_0466
    gPool1p43_pool43_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0475 : BasePool := (.node gPool1p43_pool43_part_0459
    gPool1p43_pool43_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0476 : BasePool := (.leaf ⟨((-1075, 3656, 2992), (1720,
    -2555, 3740), (4400,
    1892, -731)), 2, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0477 : BasePool := (.leaf ⟨((2725, -1244, -3808), (220,
    4645, -1360), (4000, 592,
    2669)), 2, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0478 : BasePool := (.node gPool1p43_pool43_part_0476
    gPool1p43_pool43_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0479 : BasePool := (.leaf ⟨((-3995, -1972, -1904), (1460,
    -4379, 1472), (-2320, 640,
    4205)), 3, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0480 : BasePool := (.leaf ⟨((-667, 2240, -4244), (640,
    -4205, -2320), (-4756, -880, 283)),
    2, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0481 : BasePool := (.node gPool1p43_pool43_part_0479
    gPool1p43_pool43_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0482 : BasePool := (.node gPool1p43_pool43_part_0478
    gPool1p43_pool43_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0483 : BasePool := (.leaf ⟨((955, 3880, -2740), (-920,
    2893,
    3776), (4660, -224,
    1307)), 2, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0484 : BasePool := (.leaf ⟨((2405, -620, 4160), (3476,
    -2405, -2368), (2368, 4160, -749)),
    3, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0485 : BasePool := (.node gPool1p43_pool43_part_0483
    gPool1p43_pool43_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0486 : BasePool := (.leaf ⟨((3589, 3080, -1052), (-2552,
    3635, 1936), (2020, -880, 4315)),
    3, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0487 : BasePool := (.leaf ⟨((-283, 4756, -880), (-4244,
    -667, -2240), (-2320, 640, 4205)), 3, 1, 7,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0488 : BasePool := (.node gPool1p43_pool43_part_0486
    gPool1p43_pool43_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0489 : BasePool := (.node gPool1p43_pool43_part_0485
    gPool1p43_pool43_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0490 : BasePool := (.node gPool1p43_pool43_part_0482
    gPool1p43_pool43_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0491 : BasePool := (.leaf ⟨((-3035, -2320, 2980), (464,
    3565, 3248), (-3748, 2320,
    -2011)), 3, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0492 : BasePool := (.leaf ⟨((-3355, -1568, -3124), (1760,
    -4499, 368), (-3020, -880,
    3685)), 3, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0493 : BasePool := (.node gPool1p43_pool43_part_0491
    gPool1p43_pool43_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0494 : BasePool := (.leaf ⟨((4545, -366, -1638), (810,
    -3663, 3066), (-1470, -3150,
    -3375)), 0, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0495 : BasePool := (.leaf ⟨((2501, 3560, -2132), (-2968,
    -205, -3824), (-2900, 3280,
    2075)), 2, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0496 : BasePool := (.node gPool1p43_pool43_part_0494
    gPool1p43_pool43_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0497 : BasePool := (.node gPool1p43_pool43_part_0493
    gPool1p43_pool43_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0498 : BasePool := (.leaf ⟨((2501, -2968, -2900), (-3560,
    205, -3280),
    (2132, 3824, -2075)), 2, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0499 : BasePool := (.leaf ⟨((3677, 1564, -2740), (1036,
    -4573, -1220), (-2980,
    340, -3805)), 3, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0500 : BasePool := (.node gPool1p43_pool43_part_0498
    gPool1p43_pool43_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0501 : BasePool := (.leaf ⟨((-3485, -3220, -980), (2380,
    -3355, 2560),
    (-2380, 1360, 3995)), 3, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0502 : BasePool := (.leaf ⟨((2565, 2280, 3420), (-1368,
    4275, -1824), (-3876,
    0, 2907)), 0, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0503 : BasePool := (.node gPool1p43_pool43_part_0501
    gPool1p43_pool43_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0504 : BasePool := (.node gPool1p43_pool43_part_0500
    gPool1p43_pool43_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0505 : BasePool := (.node gPool1p43_pool43_part_0497
    gPool1p43_pool43_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0506 : BasePool := (.node gPool1p43_pool43_part_0490
    gPool1p43_pool43_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0507 : BasePool := (.node gPool1p43_pool43_part_0475
    gPool1p43_pool43_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0508 : BasePool := (.node gPool1p43_pool43_part_0444
    gPool1p43_pool43_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0509 : BasePool := (.node gPool1p43_pool43_part_0381
    gPool1p43_pool43_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43_part_0510 : BasePool := (.node gPool1p43_pool43_part_0254
    gPool1p43_pool43_part_0509)

/-- Generated certificate root. -/
noncomputable def pool43 : BasePool := gPool1p43_pool43_part_0510

theorem pool43_ok : poolValid 17 19 dirs17 dirs19 pool43 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
