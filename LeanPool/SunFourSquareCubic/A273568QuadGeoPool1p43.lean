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
noncomputable abbrev gPool1p43_pool43Part0000 : BasePool := (.leaf ⟨((-3279, 3222, 1530), (1278,
    -879, 4590), (3330, 3510, -255)), 0, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0001 : BasePool := (.leaf ⟨((4421, -1972, -200), (-1780,
    -4165,
    1720), (-872, -1496, -4525)), 2, 1, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0002 : BasePool := (.node gPool1p43_pool43Part0000
    gPool1p43_pool43Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0003 : BasePool := (.leaf ⟨((-1699, 4268, 1540), (220,
    -1565,
    4580), (4532, 1676, 355)), 2, 1, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0004 : BasePool := (.leaf ⟨((-1309, -4612, 700), (-2380,
    35,
    -4220),
    (4012, -1484, -2275)), 2, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0005 : BasePool := (.node gPool1p43_pool43Part0003
    gPool1p43_pool43Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0006 : BasePool := (.node gPool1p43_pool43Part0002
    gPool1p43_pool43Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0007 : BasePool := (.leaf ⟨((-251, -4760, -868), (-2632,
    -595, 4024), (-4060, 680, -2555)), 2, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0008 : BasePool := (.leaf ⟨((-3043, 3740, -476), (-1460,
    -605,
    4580), (3476, 3020, 1507)), 2, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0009 : BasePool := (.node gPool1p43_pool43Part0007
    gPool1p43_pool43Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0010 : BasePool := (.leaf ⟨((-403, 1760, -4496), (-4000,
    2405,
    1300), (2704, 3820, 1253)), 2, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0011 : BasePool := (.leaf ⟨((-2915, -3020, 2420), (-2684,
    -605, -3988),
    (2788, -3740, -1309)), 2, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0012 : BasePool := (.node gPool1p43_pool43Part0010
    gPool1p43_pool43Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0013 : BasePool := (.node gPool1p43_pool43Part0009
    gPool1p43_pool43Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0014 : BasePool := (.node gPool1p43_pool43Part0006
    gPool1p43_pool43Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0015 : BasePool := (.leaf ⟨((-2669, 1360, -3808),
    (592, 4645, 1244), (4000, 220, -2725)), 2, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0016 : BasePool := (.leaf ⟨((1885, -3980, -2020), (-3908,
    -2531, 1340), (-2156, 1108, -4195)), 2, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0017 : BasePool := (.node gPool1p43_pool43Part0015
    gPool1p43_pool43Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0018 : BasePool := (.leaf ⟨((1955, -4420, 340),
    (-2380, -733, 4156), (-3740, -1844, -2467)), 2, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0019 : BasePool := (.leaf ⟨((4165, -2380, -680), (308,
    1819, -4480), (2456, 3808, 1715)), 3, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0020 : BasePool := (.node gPool1p43_pool43Part0018
    gPool1p43_pool43Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0021 : BasePool := (.node gPool1p43_pool43Part0017
    gPool1p43_pool43Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0022 : BasePool := (.leaf ⟨((1885, -4420, -620),
    (-1972, -221, -4420), (4004, 1972, -1885)), 3, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0023 : BasePool := (.leaf ⟨((539, -4748, 800), (2060,
    955, 4280), (-4352, -136, 2125)), 3, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0024 : BasePool := (.node gPool1p43_pool43Part0022
    gPool1p43_pool43Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0025 : BasePool := (.leaf ⟨((1885, 3980, 2020), (3908,
    -2531, 1340), (2156, 1108, -4195)), 3, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0026 : BasePool := (.leaf ⟨((-355, -4580, -1540), (-1676,
    1565, -4268), (4532, 220, -1699)), 3, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0027 : BasePool := (.node gPool1p43_pool43Part0025
    gPool1p43_pool43Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0028 : BasePool := (.node gPool1p43_pool43Part0024
    gPool1p43_pool43Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0029 : BasePool := (.node gPool1p43_pool43Part0021
    gPool1p43_pool43Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0030 : BasePool := (.node gPool1p43_pool43Part0014
    gPool1p43_pool43Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0031 : BasePool := (.leaf ⟨((-3043, -3740, 476), (3700,
    -2845, 1300), (-724, 1180, 4643)), 3, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0032 : BasePool := (.leaf ⟨((-1883, 4220, 1456), (1660,
    -805, 4480), (4144, 2240, -1133)), 3, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0033 : BasePool := (.node gPool1p43_pool43Part0031
    gPool1p43_pool43Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0034 : BasePool := (.leaf ⟨((-1075, -4280, 2000), (584,
    1915, 4412), (-4688, 1220, 91)), 3, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0035 : BasePool := (.leaf ⟨((773,
    -4520, -1564), (-3400, 595, -3400), (3364, 1640, -3077)), 3, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0036 : BasePool := (.node gPool1p43_pool43Part0034
    gPool1p43_pool43Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0037 : BasePool := (.node gPool1p43_pool43Part0033
    gPool1p43_pool43Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0038 : BasePool := (.leaf ⟨((-4667, 980, 856), (340,
    3995,
    -2720), (-1256, -2560, -3917)), 3, 3, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0039 : BasePool := (.leaf ⟨((-901,
    -3332, -3400), (-2180, 3365, -2720), (4232, 1024, -2125)), 3, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0040 : BasePool := (.node gPool1p43_pool43Part0038
    gPool1p43_pool43Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0041 : BasePool := (.leaf ⟨((-4763, 884, -80), (116, 187,
    -4840), (-880, -4760, -205)), 3, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0042 : BasePool := (.leaf ⟨((-1517,
    3056, -3440), (-4144, 667, 2420), (2000, 3700, 2405)), 3, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0043 : BasePool := (.node gPool1p43_pool43Part0041
    gPool1p43_pool43Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0044 : BasePool := (.node gPool1p43_pool43Part0040
    gPool1p43_pool43Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0045 : BasePool := (.node gPool1p43_pool43Part0037
    gPool1p43_pool43Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0046 : BasePool := (.leaf ⟨((-1309, 4612, -700), (2380,
    35,
    -4220), (-4012, -1484, -2275)), 3, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0047 : BasePool := (.leaf ⟨((-3155, -3400, -1400), (1880,
    -3077, 3236), (-3160, 1564, 3323)), 3, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0048 : BasePool := (.node gPool1p43_pool43Part0046
    gPool1p43_pool43Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0049 : BasePool := (.leaf ⟨((-205, 4624, -1432), (-880,
    -1445, -4540), (-4760, 68, 901)), 3, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0050 : BasePool := (.leaf ⟨((3355, -3124, -1568), (-3020,
    -3685, 880), (-1760, 368, -4499)), 3, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0051 : BasePool := (.node gPool1p43_pool43Part0049
    gPool1p43_pool43Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0052 : BasePool := (.node gPool1p43_pool43Part0048
    gPool1p43_pool43Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0053 : BasePool := (.leaf ⟨((4645, -592, -1244), (-1360,
    -2669, -3808), (-220, 4000, -2725)), 3, 6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0054 : BasePool := (.leaf ⟨((3035, -3644, 992), (2620,
    1115,
    -3920), (2720, 2992, 2669)), 3, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0055 : BasePool := (.node gPool1p43_pool43Part0053
    gPool1p43_pool43Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0056 : BasePool := (.leaf ⟨((3677, -1564, 2740), (-1036,
    -4573, -1220), (2980, 340, -3805)), 2, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0057 : BasePool := (.leaf ⟨((2501, 2968, 2900), (3560,
    205,
    -3280), (-2132, 3824, -2075)), 3, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0058 : BasePool := (.node gPool1p43_pool43Part0056
    gPool1p43_pool43Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0059 : BasePool := (.node gPool1p43_pool43Part0055
    gPool1p43_pool43Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0060 : BasePool := (.node gPool1p43_pool43Part0052
    gPool1p43_pool43Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0061 : BasePool := (.node gPool1p43_pool43Part0045
    gPool1p43_pool43Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0062 : BasePool := (.node gPool1p43_pool43Part0030
    gPool1p43_pool43Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0063 : BasePool := (.leaf ⟨((2501, -3560, 2132), (2968,
    -205, -3824), (2900, 3280,
    2075)), 3, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0064 : BasePool := (.leaf ⟨((-3485, 3220, 980), (-2380,
    -3355, 2560), (2380, 1360, 3995)),
    2, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0065 : BasePool := (.node gPool1p43_pool43Part0063
    gPool1p43_pool43Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0066 : BasePool := (.leaf ⟨((-3355, 1568, 3124), (-1760,
    -4499, 368), (3020, -880, 3685)),
    2, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0067 : BasePool := (.leaf ⟨((355, 2740, 3980), (340,
    -3995,
    2720), (4820, 80, -485)), 2, 0, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0068 : BasePool := (.node gPool1p43_pool43Part0066
    gPool1p43_pool43Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0069 : BasePool := (.node gPool1p43_pool43Part0065
    gPool1p43_pool43Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0070 : BasePool := (.leaf ⟨((-3035, 2320, -2980), (-464,
    3565, 3248), (3748, 2320, -2011)),
    2, 2, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0071 : BasePool := (.leaf ⟨((1445, -1360, 4420), (-640,
    -4645, -1220), (4580, -220, -1565)), 2, 0,
    7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0072 : BasePool := (.node gPool1p43_pool43Part0070
    gPool1p43_pool43Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0073 : BasePool := (.leaf ⟨((3589, -3080, 1052), (2552,
    3635, 1936), (-2020, -880, 4315)), 2, 2,
    16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0074 : BasePool := (.leaf ⟨((-283, -4756, 880), (4244,
    -667,
    -2240), (2320, 640, 4205)), 2, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0075 : BasePool := (.node gPool1p43_pool43Part0073
    gPool1p43_pool43Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0076 : BasePool := (.node gPool1p43_pool43Part0072
    gPool1p43_pool43Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0077 : BasePool := (.node gPool1p43_pool43Part0069
    gPool1p43_pool43Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0078 : BasePool := (.leaf ⟨((-1075, 1720, 4400), (-3656,
    2555, -1892), (-2992, -3740, 731)),
    3, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0079 : BasePool := (.leaf ⟨((4545, 366, 1638), (-810,
    -3663,
    3066), (1470, -3150, -3375)), 0, 5, 9,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0080 : BasePool := (.node gPool1p43_pool43Part0078
    gPool1p43_pool43Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0081 : BasePool := (.leaf ⟨((1071, 3150, 3522), (-2550,
    -2655, 3150), (3978, -2550, 1071)), 0, 3, 18,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0082 : BasePool := (.leaf ⟨((-1445, 2020, 4160), (4420,
    1885, 620), (-1360, 3980, -2405)), 2, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0083 : BasePool := (.node gPool1p43_pool43Part0081
    gPool1p43_pool43Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0084 : BasePool := (.node gPool1p43_pool43Part0080
    gPool1p43_pool43Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0085 : BasePool := (.leaf ⟨((2529, -4050, 822), (-3930,
    -2655, -990), (1278, -150, -4671)), 0, 2,
    12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0086 : BasePool := (.leaf ⟨((3825, -1530, -2550), (-1662,
    -4545, 234), (-2466, 690, -4113)), 0, 2, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0087 : BasePool := (.node gPool1p43_pool43Part0085
    gPool1p43_pool43Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0088 : BasePool := (.leaf ⟨((-945, 2322, -4146), (1770,
    4095, 1890), (4410, -1146, -1647)), 0, 6,
    13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0089 : BasePool := (.leaf ⟨((2405, 620, -4160), (-3476,
    -2405, -2368), (-2368, 4160, -749)), 2, 2, 12,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0090 : BasePool := (.node gPool1p43_pool43Part0088
    gPool1p43_pool43Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0091 : BasePool := (.node gPool1p43_pool43Part0087
    gPool1p43_pool43Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0092 : BasePool := (.node gPool1p43_pool43Part0084
    gPool1p43_pool43Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0093 : BasePool := (.node gPool1p43_pool43Part0077
    gPool1p43_pool43Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0094 : BasePool := (.leaf ⟨((-3995, 1972, 1904), (-1460,
    -4379, 1472),
    (2320, 640, 4205)), 2, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0095 : BasePool := (.leaf ⟨((-667, -2240, 4244), (-640,
    -4205, -2320), (4756,
    -880, 283)), 3, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0096 : BasePool := (.node gPool1p43_pool43Part0094
    gPool1p43_pool43Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0097 : BasePool := (.leaf ⟨((4205, 2320, -640), (-880,
    283,
    -4756), (-2240,
    4244, 667)), 3, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0098 : BasePool := (.leaf ⟨((1445, -3260, -3280), (4420,
    -37, 1984), (-1360, -3584,
    2963)), 3, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0099 : BasePool := (.node gPool1p43_pool43Part0097
    gPool1p43_pool43Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0100 : BasePool := (.node gPool1p43_pool43Part0096
    gPool1p43_pool43Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0101 : BasePool := (.leaf ⟨((-1075, -3656, -2992),
    (-1720,
    -2555, 3740),
    (-4400, 1892, -731)), 3, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0102 : BasePool := (.leaf ⟨((955, -3880, 2740), (920,
    2893,
    3776), (-4660,
    -224, 1307)), 3, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0103 : BasePool := (.node gPool1p43_pool43Part0101
    gPool1p43_pool43Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0104 : BasePool := (.leaf ⟨((2597, 1220, 3904), (1220,
    -4645, 640), (3904,
    640, -2797)), 2, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0105 : BasePool := (.leaf ⟨((5, 3080, -3740), (-4840,
    173,
    136), (220, 3736, 3077)),
    2, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0106 : BasePool := (.node gPool1p43_pool43Part0104
    gPool1p43_pool43Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0107 : BasePool := (.node gPool1p43_pool43Part0103
    gPool1p43_pool43Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0108 : BasePool := (.node gPool1p43_pool43Part0100
    gPool1p43_pool43Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0109 : BasePool := (.leaf ⟨((5, -3080, 3740), (4840, 173,
    136), (-220,
    3736, 3077)), 3, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0110 : BasePool := (.leaf ⟨((-355, 1540, 4580), (340,
    -4573,
    1564), (4820, 436,
    227)), 3, 6, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0111 : BasePool := (.node gPool1p43_pool43Part0109
    gPool1p43_pool43Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0112 : BasePool := (.leaf ⟨((989, -4060, 2452), (-4148,
    -1955, -1564), (2300, -1780,
    -3875)), 2, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0113 : BasePool := (.leaf ⟨((4195, 2180, 1060), (-2284,
    2845, 3188), (812, -3260, 3491)),
    3, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0114 : BasePool := (.node gPool1p43_pool43Part0112
    gPool1p43_pool43Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0115 : BasePool := (.node gPool1p43_pool43Part0111
    gPool1p43_pool43Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0116 : BasePool := (.leaf ⟨((-2669, -1360, 3808), (-592,
    4645, 1244), (-4000, 220,
    -2725)), 3, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0117 : BasePool := (.leaf ⟨((-2075, 3824, -2132), (-3280,
    205, 3560), (2900, 2968,
    2501)), 3, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0118 : BasePool := (.node gPool1p43_pool43Part0116
    gPool1p43_pool43Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0119 : BasePool := (.leaf ⟨((-355, -1540, -4580), (-340,
    -4573, 1564), (-4820, 436,
    227)), 2, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0120 : BasePool := (.leaf ⟨((2725, 1244, 3808), (-220,
    4645,
    -1360), (-4000, 592, 2669)), 3,
    6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0121 : BasePool := (.node gPool1p43_pool43Part0119
    gPool1p43_pool43Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0122 : BasePool := (.node gPool1p43_pool43Part0118
    gPool1p43_pool43Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0123 : BasePool := (.node gPool1p43_pool43Part0115
    gPool1p43_pool43Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0124 : BasePool := (.node gPool1p43_pool43Part0108
    gPool1p43_pool43Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0125 : BasePool := (.node gPool1p43_pool43Part0093
    gPool1p43_pool43Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0126 : BasePool := (.node gPool1p43_pool43Part0062
    gPool1p43_pool43Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0127 : BasePool := (.leaf ⟨((-1885, -3980, -2020),
    (3164, 355, -3652), (3148, -2740, 2461)), 3, 3, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0128 : BasePool := (.leaf ⟨((4205, -2320, 640), (880,
    283, -4756), (2240, 4244, 667)), 2, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0129 : BasePool := (.node gPool1p43_pool43Part0127
    gPool1p43_pool43Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0130 : BasePool := (.leaf ⟨((3553, -2546, -2090), (646,
    3553, -3230), (3230, 2090, 2945)), 1, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0131 : BasePool := (.leaf ⟨((3995, -2380, 1360), (1972,
    4165,
    1496), (-1904, -680, 4403)), 2, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0132 : BasePool := (.node gPool1p43_pool43Part0130
    gPool1p43_pool43Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0133 : BasePool := (.node gPool1p43_pool43Part0129
    gPool1p43_pool43Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0134 : BasePool := (.leaf ⟨((-1445, 4160, -2020),
    (-1360, -2405, -3980), (-4420, -620, 1885)), 4, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0135 : BasePool := (.leaf ⟨((3365, -3280, -1180),
    (-2720, -1445, -3740), (2180, 3260, -2845)), 1, 0, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0136 : BasePool := (.node gPool1p43_pool43Part0134
    gPool1p43_pool43Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0137 : BasePool := (.leaf ⟨((-4445, 1780,
    -740), (-980, -485, 4720), (1660, 4480, 805)), 1, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0138 : BasePool := (.leaf ⟨((1445, 4160, 2020),
    (-1360, 2405, -3980), (-4420, 620, 1885)), 2, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0139 : BasePool := (.node gPool1p43_pool43Part0137
    gPool1p43_pool43Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0140 : BasePool := (.node gPool1p43_pool43Part0136
    gPool1p43_pool43Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0141 : BasePool := (.node gPool1p43_pool43Part0133
    gPool1p43_pool43Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0142 : BasePool := (.leaf ⟨((-205, -4760, -880), (-2840,
    -595, 3880), (-3920, 680, -2765)), 3, 0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0143 : BasePool := (.leaf ⟨((-2765, -3920, -680), (-880,
    -205, 4760), (-3880, 2840, -595)), 1, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0144 : BasePool := (.node gPool1p43_pool43Part0142
    gPool1p43_pool43Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0145 : BasePool := (.leaf ⟨((205, -4760, 880), (-1432,
    -901,
    -4540), (4624, -68, -1445)), 1, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0146 : BasePool := (.leaf ⟨((-3379,
    -472, 3440), (40, -4805, -620), (3472, -404, 3355)), 1, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0147 : BasePool := (.node gPool1p43_pool43Part0145
    gPool1p43_pool43Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0148 : BasePool := (.node gPool1p43_pool43Part0144
    gPool1p43_pool43Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0149 : BasePool := (.leaf ⟨((4195, -140, -2420), (1628,
    -3421, 3020), (-1796, -3428, -2915)), 1, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0150 : BasePool := (.leaf ⟨((389, 2552, 4100), (-3160,
    3245,
    -1720), (-3652, -2536, 1925)), 1, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0151 : BasePool := (.node gPool1p43_pool43Part0149
    gPool1p43_pool43Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0152 : BasePool := (.leaf ⟨((251, -4060, -2632), (-868,
    2555, -4024), (4760, 680, -595)), 1, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0153 : BasePool := (.leaf ⟨((-4403, 1960, 496), (680,
    2555,
    -4060), (-1904, -3620, -2597)), 1, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0154 : BasePool := (.node gPool1p43_pool43Part0152
    gPool1p43_pool43Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0155 : BasePool := (.node gPool1p43_pool43Part0151
    gPool1p43_pool43Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0156 : BasePool := (.node gPool1p43_pool43Part0148
    gPool1p43_pool43Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0157 : BasePool := (.node gPool1p43_pool43Part0141
    gPool1p43_pool43Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0158 : BasePool := (.leaf ⟨((805, -4580, 1360), (4324,
    1285,
    1768), (-2032, 920, 4301)), 1,
    3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0159 : BasePool := (.leaf ⟨((-1075, -3280, -3400), (2224,
    2725, -3332), (4168, -2300, 901)), 1, 3, 4,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0160 : BasePool := (.node gPool1p43_pool43Part0158
    gPool1p43_pool43Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0161 : BasePool := (.leaf ⟨((-91, 1220, 4688), (-4412,
    1915,
    -584), (-2000, -4280, 1075)), 1, 3, 5,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0162 : BasePool := (.leaf ⟨((539, 800, 4748), (-4352,
    2125,
    136), (-2060, -4280, 955)), 1, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0163 : BasePool := (.node gPool1p43_pool43Part0161
    gPool1p43_pool43Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0164 : BasePool := (.node gPool1p43_pool43Part0160
    gPool1p43_pool43Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0165 : BasePool := (.leaf ⟨((485, -1780, -4480), (-4364,
    -2075, 352), (-2048, 4000, -1811)), 1, 3,
    10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0166 : BasePool := (.leaf ⟨((3995, -2380, -1360), (844,
    3355, -3392), (2608, 2560, 3181)), 1, 3, 13,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0167 : BasePool := (.node gPool1p43_pool43Part0165
    gPool1p43_pool43Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0168 : BasePool := (.leaf ⟨((221, -340, -4828), (2972,
    -3805, 404), (-3820, -2980, 35)), 1, 3, 14,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0169 : BasePool := (.leaf ⟨((2851, -3860, -668), (-3332,
    -1955, -2924), (2060, 2180, -3805)), 1, 3, 15,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0170 : BasePool := (.node gPool1p43_pool43Part0168
    gPool1p43_pool43Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0171 : BasePool := (.node gPool1p43_pool43Part0167
    gPool1p43_pool43Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0172 : BasePool := (.node gPool1p43_pool43Part0164
    gPool1p43_pool43Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0173 : BasePool := (.leaf ⟨((2885, 3080, 2380), (3752,
    -2989, -680), (1036, 2248,
    -4165)), 2, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0174 : BasePool := (.leaf ⟨((2405, -1360, -3980), (2992,
    -2669, 2720), (-2956, -3808,
    -485)), 2, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0175 : BasePool := (.node gPool1p43_pool43Part0173
    gPool1p43_pool43Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0176 : BasePool := (.leaf ⟨((1157, 4676, 520), (3076,
    -1157,
    3560), (3560, -520,
    -3245)), 2, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0177 : BasePool := (.leaf ⟨((355, 2740, 3980), (-3652,
    -2461, 2020), (3164, -3148, 1885)),
    2, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0178 : BasePool := (.node gPool1p43_pool43Part0176
    gPool1p43_pool43Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0179 : BasePool := (.node gPool1p43_pool43Part0175
    gPool1p43_pool43Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0180 : BasePool := (.leaf ⟨((-4189, 1460, 1948), (1852,
    -605, 4436), (1580, 4580,
    -35)), 2, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0181 : BasePool := (.leaf ⟨((925, 3220, 3500), (476,
    3485,
    -3332), (-4732, 980, 349)), 2, 2,
    12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0182 : BasePool := (.node gPool1p43_pool43Part0180
    gPool1p43_pool43Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0183 : BasePool := (.leaf ⟨((2405, -1360, -3980), (2000,
    4403, -296), (3700, -1496, 2747)), 2,
    5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0184 : BasePool := (.leaf ⟨((-2405, -4112, 884), (-3440,
    2509, 2312), (-2420, 520, -4165)), 2, 5, 4,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0185 : BasePool := (.node gPool1p43_pool43Part0183
    gPool1p43_pool43Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0186 : BasePool := (.node gPool1p43_pool43Part0182
    gPool1p43_pool43Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0187 : BasePool := (.node gPool1p43_pool43Part0179
    gPool1p43_pool43Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0188 : BasePool := (.node gPool1p43_pool43Part0172
    gPool1p43_pool43Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0189 : BasePool := (.node gPool1p43_pool43Part0157
    gPool1p43_pool43Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0190 : BasePool := (.leaf ⟨((1955, -4420, 340), (1780,
    1123,
    4364),
    (-4060, -1636, 2077)), 2, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0191 : BasePool := (.leaf ⟨((-2075, 976, 4268), (3280,
    3475,
    800), (-2900,
    3232, -2149)), 2, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0192 : BasePool := (.node gPool1p43_pool43Part0190
    gPool1p43_pool43Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0193 : BasePool := (.leaf ⟨((-845, -4568, 1376), (4760,
    -901, -68), (320,
    1340, 4645)), 2, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0194 : BasePool := (.leaf ⟨((-1445, 1564, 4352), (4580,
    1115, 1120), (-640, 4448,
    -1811)), 2, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0195 : BasePool := (.node gPool1p43_pool43Part0193
    gPool1p43_pool43Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0196 : BasePool := (.node gPool1p43_pool43Part0192
    gPool1p43_pool43Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0197 : BasePool := (.leaf ⟨((1565, 4420, 1220), (2572,
    221,
    -4100),
    (-3796, 1972, -2275)), 3, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0198 : BasePool := (.leaf ⟨((-667, -3056, -3700), (-4144,
    -1517, 2000),
    (-2420, 3440, -2405)), 3, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0199 : BasePool := (.node gPool1p43_pool43Part0197
    gPool1p43_pool43Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0200 : BasePool := (.leaf ⟨((-2875, 3220, -2200), (3476,
    3355,
    368), (1768, -1360, -4301)), 3, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0201 : BasePool := (.leaf ⟨((-35, 3620, 3220), (4844,
    -35,
    92), (92,
    3220, -3619)), 3, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0202 : BasePool := (.node gPool1p43_pool43Part0200
    gPool1p43_pool43Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0203 : BasePool := (.node gPool1p43_pool43Part0199
    gPool1p43_pool43Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0204 : BasePool := (.node gPool1p43_pool43Part0196
    gPool1p43_pool43Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0205 : BasePool := (.leaf ⟨((1285, 4580, -920), (-4324,
    805, -2032), (-1768, 1360, 4301)), 3, 2, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0206 : BasePool := (.leaf ⟨((595, 4520, -1640), (-4216,
    1285,
    2012), (2312, 1180, 4091)), 3, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0207 : BasePool := (.node gPool1p43_pool43Part0205
    gPool1p43_pool43Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0208 : BasePool := (.leaf ⟨((2363, 3400, 2516), (-3560,
    3155,
    -920), (-2284, -1400, 4037)), 3, 3, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0209 : BasePool := (.leaf ⟨((-1979, 3980, -1928), (2828,
    -485,
    -3904), (-3400, -2720, -2125)), 3, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0210 : BasePool := (.node gPool1p43_pool43Part0208
    gPool1p43_pool43Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0211 : BasePool := (.node gPool1p43_pool43Part0207
    gPool1p43_pool43Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0212 : BasePool := (.leaf ⟨((2845, -1180, -3740),
    (1300, 4643, -476), (3700, -724, 3043)), 3, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0213 : BasePool := (.leaf ⟨((-2725, 2224, 3332), (-3280,
    1075, -3400), (-2300, -4168, 901)), 3, 5, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0214 : BasePool := (.node gPool1p43_pool43Part0212
    gPool1p43_pool43Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0215 : BasePool := (.leaf ⟨((-1445, -1564, -4352),
    (-4580, 1115, 1120), (640, 4448, -1811)), 3, 5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0216 : BasePool := (.leaf ⟨((-1885, -3908, 2156), (-3980,
    2531, 1108), (-2020, -1340, -4195)), 3, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0217 : BasePool := (.node gPool1p43_pool43Part0215
    gPool1p43_pool43Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0218 : BasePool := (.node gPool1p43_pool43Part0214
    gPool1p43_pool43Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0219 : BasePool := (.node gPool1p43_pool43Part0211
    gPool1p43_pool43Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0220 : BasePool := (.node gPool1p43_pool43Part0204
    gPool1p43_pool43Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0221 : BasePool := (.leaf ⟨((1955, 4420, -340), (2380,
    -733,
    4156), (3740, -1844, -2467)), 3, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0222 : BasePool := (.leaf ⟨((4613,
    -1316, -680), (-484, 763, -4760), (1400, 4600, 595)), 4, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0223 : BasePool := (.node gPool1p43_pool43Part0221
    gPool1p43_pool43Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0224 : BasePool := (.leaf ⟨((-485,
    -4480, -1780), (-2048, 1811, -4000), (4364, 352, -2075)), 4, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0225 : BasePool := (.leaf ⟨((1573,
    -2236, -4000), (964, -3973, 2600), (-4480, -1640, -845)), 4, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0226 : BasePool := (.node gPool1p43_pool43Part0224
    gPool1p43_pool43Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0227 : BasePool := (.node gPool1p43_pool43Part0223
    gPool1p43_pool43Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0228 : BasePool := (.leaf ⟨((-2629, 2728, -3020), (3880,
    2765, -880), (1228, -2896, -3685)), 4, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0229 : BasePool := (.leaf ⟨((-2363, -1684, -3880), (2516,
    3013, -2840), (3400, -3400, -595)), 4, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0230 : BasePool := (.node gPool1p43_pool43Part0228
    gPool1p43_pool43Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0231 : BasePool := (.leaf ⟨((-91, -1220, -4688), (4412,
    1915, -584), (2000, -4280, 1075)), 4, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0232 : BasePool := (.leaf ⟨((-3227, 2240, -2836), (1120,
    -2995, -3640), (-3436, -3080, 1477)), 4, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0233 : BasePool := (.node gPool1p43_pool43Part0231
    gPool1p43_pool43Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0234 : BasePool := (.node gPool1p43_pool43Part0230
    gPool1p43_pool43Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0235 : BasePool := (.node gPool1p43_pool43Part0227
    gPool1p43_pool43Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0236 : BasePool := (.leaf ⟨((-2467, 2620, 3244), (-3980,
    -355, -2740), (-1244, -4060,
    2333)), 4, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0237 : BasePool := (.leaf ⟨((1669, 2180, 3992), (508,
    -4315,
    2144), (4520, -320, -1715)),
    4, 2, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0238 : BasePool := (.node gPool1p43_pool43Part0236
    gPool1p43_pool43Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0239 : BasePool := (.leaf ⟨((1445, 4624, -68), (-880,
    205,
    -4760), (-4540, 1432, 901)), 4,
    5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0240 : BasePool := (.leaf ⟨((-3485, 3332, 476), (980,
    349,
    4732), (3220, 3500, -925)), 4, 5, 16,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0241 : BasePool := (.node gPool1p43_pool43Part0239
    gPool1p43_pool43Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0242 : BasePool := (.node gPool1p43_pool43Part0238
    gPool1p43_pool43Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0243 : BasePool := (.leaf ⟨((3995, -224, -2732), (2720,
    -275, 4000), (-340, -4832, -101)),
    4, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0244 : BasePool := (.leaf ⟨((-3825, 2550, 1530), (-2754,
    -2097, -3390), (-1122, -3546, 3105)), 0,
    1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0245 : BasePool := (.node gPool1p43_pool43Part0243
    gPool1p43_pool43Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0246 : BasePool := (.leaf ⟨((-2529, -822, 4050), (1278,
    -4671, -150), (3930, 990, 2655)), 0,
    1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0247 : BasePool := (.leaf ⟨((1445, -4160, -2020), (1360,
    2405, -3980), (4420, 620, 1885)), 3, 0, 18,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0248 : BasePool := (.node gPool1p43_pool43Part0246
    gPool1p43_pool43Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0249 : BasePool := (.node gPool1p43_pool43Part0245
    gPool1p43_pool43Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0250 : BasePool := (.node gPool1p43_pool43Part0242
    gPool1p43_pool43Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0251 : BasePool := (.node gPool1p43_pool43Part0235
    gPool1p43_pool43Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0252 : BasePool := (.node gPool1p43_pool43Part0220
    gPool1p43_pool43Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0253 : BasePool := (.node gPool1p43_pool43Part0189
    gPool1p43_pool43Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0254 : BasePool := (.node gPool1p43_pool43Part0126
    gPool1p43_pool43Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0255 : BasePool := (.leaf ⟨((4445, 740, -1780),
    (1660, 805, 4480), (980, -4720, 485)), 1, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0256 : BasePool := (.leaf ⟨((3365, 3280, 1180), (2720,
    -1445, -3740), (-2180, 3260, -2845)), 4, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0257 : BasePool := (.node gPool1p43_pool43Part0255
    gPool1p43_pool43Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0258 : BasePool := (.leaf ⟨((605, 3020, 3740), (2684,
    2915, -2788), (-3988, 2420, -1309)), 1, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0259 : BasePool := (.leaf ⟨((1445, -4576, -668), (-2720,
    -275,
    -4000), (3740, 1568, -2651)), 2, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0260 : BasePool := (.node gPool1p43_pool43Part0258
    gPool1p43_pool43Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0261 : BasePool := (.node gPool1p43_pool43Part0257
    gPool1p43_pool43Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0262 : BasePool := (.leaf ⟨((-2405, 4112, -884),
    (3440, 2509, 2312), (2420, 520, -4165)), 3, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0263 : BasePool := (.leaf ⟨((-3155, 1400, 3400), (3160,
    3323, 1564), (-1880, 3236, -3077)), 3, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0264 : BasePool := (.node gPool1p43_pool43Part0262
    gPool1p43_pool43Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0265 : BasePool := (.leaf ⟨((-947, 2720, 3896), (-4160,
    1445, -2020), (-2296, -3740, 2053)), 4, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0266 : BasePool := (.leaf ⟨((1309, -700, 4612), (4012,
    -2275,
    -1484), (2380, 4220, -35)), 3, 2, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0267 : BasePool := (.node gPool1p43_pool43Part0265
    gPool1p43_pool43Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0268 : BasePool := (.node gPool1p43_pool43Part0264
    gPool1p43_pool43Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0269 : BasePool := (.node gPool1p43_pool43Part0261
    gPool1p43_pool43Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0270 : BasePool := (.leaf ⟨((1445, 2020,
    -4160), (-4420, 1885, -620), (1360, 3980, 2405)), 4, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0271 : BasePool := (.leaf ⟨((355, -2740, -3980),
    (-340, -3995, 2720), (-4820, 80, -485)), 3, 0, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0272 : BasePool := (.node gPool1p43_pool43Part0270
    gPool1p43_pool43Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0273 : BasePool := (.leaf ⟨((2875, -1720, -3500),
    (1256, 4525, -1192), (3692, -200, 3131)), 3, 2, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0274 : BasePool := (.leaf ⟨((-2531, 4100, 508), (-3092,
    -2275, 2956), (2740, 1220, 3805)), 3, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0275 : BasePool := (.node gPool1p43_pool43Part0273
    gPool1p43_pool43Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0276 : BasePool := (.node gPool1p43_pool43Part0272
    gPool1p43_pool43Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0277 : BasePool := (.leaf ⟨((2989, -3080,
    -2248), (-3752, -2885, -1036), (-680, 2380, -4165)), 2, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0278 : BasePool := (.leaf ⟨((2363, -3400,
    -2516), (3560, 3155, -920), (2284, -1400, 4037)), 2, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0279 : BasePool := (.node gPool1p43_pool43Part0277
    gPool1p43_pool43Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0280 : BasePool := (.leaf ⟨((3553, 2546,
    2090), (-646, 3553, -3230), (-3230, 2090, 2945)), 4, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0281 : BasePool := (.leaf ⟨((3995, 2380, -1360),
    (-1972, 4165, 1496), (1904, -680, 4403)), 3, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0282 : BasePool := (.node gPool1p43_pool43Part0280
    gPool1p43_pool43Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0283 : BasePool := (.node gPool1p43_pool43Part0279
    gPool1p43_pool43Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0284 : BasePool := (.node gPool1p43_pool43Part0276
    gPool1p43_pool43Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0285 : BasePool := (.node gPool1p43_pool43Part0269
    gPool1p43_pool43Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0286 : BasePool := (.leaf ⟨((-1445, -4160, 2020), (1360,
    -2405, -3980), (4420, -620, 1885)), 1, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0287 : BasePool := (.leaf ⟨((-205, 4760, 880), (2840,
    -595,
    3880), (3920, 680, -2765)), 2, 0, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0288 : BasePool := (.node gPool1p43_pool43Part0286
    gPool1p43_pool43Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0289 : BasePool := (.leaf ⟨((-4445, -1780, 740), (980,
    -485,
    4720), (-1660, 4480, 805)), 4, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0290 : BasePool := (.leaf ⟨((3825,
    1530, 2550), (1662, -4545, 234), (2466, 690, -4113)), 0, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0291 : BasePool := (.node gPool1p43_pool43Part0289
    gPool1p43_pool43Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0292 : BasePool := (.node gPool1p43_pool43Part0288
    gPool1p43_pool43Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0293 : BasePool := (.leaf ⟨((4113, 2466, 690), (2550,
    -3825,
    -1530), (-234, 1662, -4545)), 0, 4, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0294 : BasePool := (.leaf ⟨((-1445, -2020, -4160),
    (-4420,
    1885, 620), (1360, 3980, -2405)), 3, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0295 : BasePool := (.node gPool1p43_pool43Part0293
    gPool1p43_pool43Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0296 : BasePool := (.leaf ⟨((-2765, 3920, 680), (880,
    -205,
    4760), (3880, 2840, -595)), 4, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0297 : BasePool := (.leaf ⟨((1669, -2180, -3992), (-508,
    -4315, 2144), (-4520, -320, -1715)), 1, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0298 : BasePool := (.node gPool1p43_pool43Part0296
    gPool1p43_pool43Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0299 : BasePool := (.node gPool1p43_pool43Part0295
    gPool1p43_pool43Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0300 : BasePool := (.node gPool1p43_pool43Part0292
    gPool1p43_pool43Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0301 : BasePool := (.leaf ⟨((-2467, -2620, -3244), (3980,
    -355, -2740), (1244, -4060, 2333)), 1, 3,
    12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0302 : BasePool := (.leaf ⟨((-3227, -2240, 2836), (-1120,
    -2995, -3640), (3436, -3080, 1477)), 1, 3, 16,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0303 : BasePool := (.node gPool1p43_pool43Part0301
    gPool1p43_pool43Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0304 : BasePool := (.leaf ⟨((4613, 1316, 680), (484, 763,
    -4760), (-1400, 4600, 595)), 1, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0305 : BasePool := (.leaf ⟨((-2629, -2728, 3020), (-3880,
    2765, -880), (-1228, -2896, -3685)), 1, 4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0306 : BasePool := (.node gPool1p43_pool43Part0304
    gPool1p43_pool43Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0307 : BasePool := (.node gPool1p43_pool43Part0303
    gPool1p43_pool43Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0308 : BasePool := (.leaf ⟨((1573, 2236, 4000), (-964,
    -3973, 2600), (4480, -1640, -845)), 1, 4,
    11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0309 : BasePool := (.leaf ⟨((-485, 4480, 1780), (2048,
    1811,
    -4000), (-4364, 352, -2075)), 1, 4, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0310 : BasePool := (.node gPool1p43_pool43Part0308
    gPool1p43_pool43Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0311 : BasePool := (.leaf ⟨((-2363, 1684, 3880), (-2516,
    3013, -2840), (-3400, -3400, -595)), 1, 4,
    18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0312 : BasePool := (.leaf ⟨((1445, -4624, 68), (880, 205,
    -4760), (4540, 1432, 901)), 1, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0313 : BasePool := (.node gPool1p43_pool43Part0311
    gPool1p43_pool43Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0314 : BasePool := (.node gPool1p43_pool43Part0310
    gPool1p43_pool43Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0315 : BasePool := (.node gPool1p43_pool43Part0307
    gPool1p43_pool43Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0316 : BasePool := (.node gPool1p43_pool43Part0300
    gPool1p43_pool43Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0317 : BasePool := (.node gPool1p43_pool43Part0285
    gPool1p43_pool43Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0318 : BasePool := (.leaf ⟨((-3485, -3332, -476), (-980,
    349, 4732), (-3220,
    3500, -925)), 1, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0319 : BasePool := (.leaf ⟨((3995, 224, 2732), (-2720,
    -275,
    4000), (340, -4832,
    -101)), 1, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0320 : BasePool := (.node gPool1p43_pool43Part0318
    gPool1p43_pool43Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0321 : BasePool := (.leaf ⟨((-1075, -1720, -4400), (3656,
    2555, -1892), (2992,
    -3740, 731)), 2, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0322 : BasePool := (.leaf ⟨((-4667, -980, -856), (-340,
    3995, -2720), (1256, -2560,
    -3917)), 2, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0323 : BasePool := (.node gPool1p43_pool43Part0321
    gPool1p43_pool43Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0324 : BasePool := (.node gPool1p43_pool43Part0320
    gPool1p43_pool43Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0325 : BasePool := (.leaf ⟨((-1979, -3980, 1928), (-2828,
    -485, -3904),
    (3400, -2720, -2125)), 2, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0326 : BasePool := (.leaf ⟨((-2875, -3220, 2200), (-3476,
    3355, 368),
    (-1768, -1360, -4301)), 2, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0327 : BasePool := (.node gPool1p43_pool43Part0325
    gPool1p43_pool43Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0328 : BasePool := (.leaf ⟨((1285, -4580, 920), (4324,
    805,
    -2032),
    (1768, 1360, 4301)), 2, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0329 : BasePool := (.leaf ⟨((-35, -3620, -3220), (-4844,
    -35, 92), (-92,
    3220, -3619)), 2, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0330 : BasePool := (.node gPool1p43_pool43Part0328
    gPool1p43_pool43Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0331 : BasePool := (.node gPool1p43_pool43Part0327
    gPool1p43_pool43Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0332 : BasePool := (.node gPool1p43_pool43Part0324
    gPool1p43_pool43Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0333 : BasePool := (.leaf ⟨((595, -4520, 1640), (4216,
    1285, 2012), (-2312, 1180, 4091)), 2, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0334 : BasePool := (.leaf ⟨((4165, 2380, 680), (-308,
    1819,
    -4480), (-2456, 3808, 1715)), 2, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0335 : BasePool := (.node gPool1p43_pool43Part0333
    gPool1p43_pool43Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0336 : BasePool := (.leaf ⟨((1565, -4420, -1220), (-2572,
    221,
    -4100), (3796, 1972, -2275)), 2, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0337 : BasePool := (.leaf ⟨((-667, 3056, 3700), (4144,
    -1517, 2000),
    (2420, 3440, -2405)), 2, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0338 : BasePool := (.node gPool1p43_pool43Part0336
    gPool1p43_pool43Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0339 : BasePool := (.node gPool1p43_pool43Part0335
    gPool1p43_pool43Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0340 : BasePool := (.leaf ⟨((-2725, -2224, -3332), (3280,
    1075, -3400), (2300, -4168, 901)), 2, 5, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0341 : BasePool := (.leaf ⟨((2845, 1180, 3740), (-1300,
    4643,
    -476), (-3700, -724, 3043)), 2, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0342 : BasePool := (.node gPool1p43_pool43Part0340
    gPool1p43_pool43Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0343 : BasePool := (.leaf ⟨((-1885, 3908, -2156), (3980,
    2531,
    1108), (2020, -1340, -4195)), 2, 5, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0344 : BasePool := (.leaf ⟨((1445, 3260, 3280), (-4420,
    -37,
    1984),
    (1360, -3584, 2963)), 2, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0345 : BasePool := (.node gPool1p43_pool43Part0343
    gPool1p43_pool43Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0346 : BasePool := (.node gPool1p43_pool43Part0342
    gPool1p43_pool43Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0347 : BasePool := (.node gPool1p43_pool43Part0339
    gPool1p43_pool43Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0348 : BasePool := (.node gPool1p43_pool43Part0332
    gPool1p43_pool43Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0349 : BasePool := (.leaf ⟨((925, -3220,
    -3500), (-476, 3485, -3332), (4732, 980, 349)), 3, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0350 : BasePool := (.leaf ⟨((-4189, -1460, -1948),
    (-1852, -605, 4436), (-1580, 4580, -35)), 3, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0351 : BasePool := (.node gPool1p43_pool43Part0349
    gPool1p43_pool43Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0352 : BasePool := (.leaf ⟨((2405, 1360, 3980),
    (-2992, -2669, 2720), (2956, -3808, -485)), 3, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0353 : BasePool := (.leaf ⟨((2885, -3080, -2380),
    (-3752, -2989, -680), (-1036, 2248, -4165)), 3, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0354 : BasePool := (.node gPool1p43_pool43Part0352
    gPool1p43_pool43Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0355 : BasePool := (.node gPool1p43_pool43Part0351
    gPool1p43_pool43Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0356 : BasePool := (.leaf ⟨((355,
    -2740, -3980), (3652, -2461, 2020), (-3164, -3148, 1885)), 3, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0357 : BasePool := (.leaf ⟨((1157,
    -4676, -520), (-3076, -1157, 3560), (-3560, -520, -3245)), 3, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0358 : BasePool := (.node gPool1p43_pool43Part0356
    gPool1p43_pool43Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0359 : BasePool := (.leaf ⟨((2405, 1360, 3980), (-2000,
    4403, -296), (-3700, -1496, 2747)), 3, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0360 : BasePool := (.leaf ⟨((-845,
    4568, -1376), (-4760, -901, -68), (-320, 1340, 4645)), 3, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0361 : BasePool := (.node gPool1p43_pool43Part0359
    gPool1p43_pool43Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0362 : BasePool := (.node gPool1p43_pool43Part0358
    gPool1p43_pool43Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0363 : BasePool := (.node gPool1p43_pool43Part0355
    gPool1p43_pool43Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0364 : BasePool := (.leaf ⟨((-2075, -976, -4268), (-3280,
    3475, 800), (2900, 3232, -2149)), 3, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0365 : BasePool := (.leaf ⟨((1955, 4420, -340), (-1780,
    1123, 4364), (4060, -1636, 2077)), 3, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0366 : BasePool := (.node gPool1p43_pool43Part0364
    gPool1p43_pool43Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0367 : BasePool := (.leaf ⟨((-1075, 3280, 3400), (-2224,
    2725, -3332), (-4168, -2300, 901)), 4, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0368 : BasePool := (.leaf ⟨((805, 4580, -1360), (-4324,
    1285, 1768), (2032, 920, 4301)), 4, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0369 : BasePool := (.node gPool1p43_pool43Part0367
    gPool1p43_pool43Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0370 : BasePool := (.node gPool1p43_pool43Part0366
    gPool1p43_pool43Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0371 : BasePool := (.leaf ⟨((2851, 3860, 668), (3332,
    -1955,
    -2924), (-2060, 2180, -3805)), 4, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0372 : BasePool := (.leaf ⟨((221, 340, 4828), (-2972,
    -3805,
    404), (3820, -2980, 35)), 4, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0373 : BasePool := (.node gPool1p43_pool43Part0371
    gPool1p43_pool43Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0374 : BasePool := (.leaf ⟨((3995, 2380, 1360), (-844,
    3355,
    -3392), (-2608, 2560, 3181)), 4, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0375 : BasePool := (.leaf ⟨((539,
    -800, -4748), (4352, 2125, 136), (2060, -4280, 955)), 4, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0376 : BasePool := (.node gPool1p43_pool43Part0374
    gPool1p43_pool43Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0377 : BasePool := (.node gPool1p43_pool43Part0373
    gPool1p43_pool43Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0378 : BasePool := (.node gPool1p43_pool43Part0370
    gPool1p43_pool43Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0379 : BasePool := (.node gPool1p43_pool43Part0363
    gPool1p43_pool43Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0380 : BasePool := (.node gPool1p43_pool43Part0348
    gPool1p43_pool43Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0381 : BasePool := (.node gPool1p43_pool43Part0317
    gPool1p43_pool43Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0382 : BasePool := (.leaf ⟨((485, 1780, 4480), (4364,
    -2075,
    352), (2048, 4000,
    -1811)), 4, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0383 : BasePool := (.leaf ⟨((251, 4060, 2632), (868,
    2555,
    -4024), (-4760, 680, -595)),
    4, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0384 : BasePool := (.node gPool1p43_pool43Part0382
    gPool1p43_pool43Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0385 : BasePool := (.leaf ⟨((-4403, -1960, -496), (-680,
    2555, -4060), (1904, -3620,
    -2597)), 4, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0386 : BasePool := (.leaf ⟨((205, 4760, -880), (1432,
    -901,
    -4540), (-4624, -68, -1445)),
    4, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0387 : BasePool := (.node gPool1p43_pool43Part0385
    gPool1p43_pool43Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0388 : BasePool := (.node gPool1p43_pool43Part0384
    gPool1p43_pool43Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0389 : BasePool := (.leaf ⟨((389, -2552, -4100), (3160,
    3245, -1720), (3652, -2536,
    1925)), 4, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0390 : BasePool := (.leaf ⟨((-3379, 472, -3440), (-40,
    -4805, -620), (-3472, -404, 3355)),
    4, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0391 : BasePool := (.node gPool1p43_pool43Part0389
    gPool1p43_pool43Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0392 : BasePool := (.leaf ⟨((4195, 140, 2420), (-1628,
    -3421, 3020), (1796, -3428, -2915)),
    4, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0393 : BasePool := (.leaf ⟨((-2531, -4100, -508), (3092,
    -2275, 2956), (-2740, 1220, 3805)), 2, 2,
    15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0394 : BasePool := (.node gPool1p43_pool43Part0392
    gPool1p43_pool43Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0395 : BasePool := (.node gPool1p43_pool43Part0391
    gPool1p43_pool43Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0396 : BasePool := (.node gPool1p43_pool43Part0388
    gPool1p43_pool43Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0397 : BasePool := (.leaf ⟨((2875, 1720, 3500), (-1256,
    4525, -1192), (-3692,
    -200, 3131)), 2, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0398 : BasePool := (.leaf ⟨((2989, 3080, 2248), (3752,
    -2885, -1036), (680, 2380,
    -4165)), 3, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0399 : BasePool := (.node gPool1p43_pool43Part0397
    gPool1p43_pool43Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0400 : BasePool := (.leaf ⟨((4445, -740, 1780), (-1660,
    805,
    4480), (-980, -4720,
    485)), 4, 0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0401 : BasePool := (.leaf ⟨((2529, 4050, -822), (3930,
    -2655, -990), (-1278, -150, -4671)),
    0, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0402 : BasePool := (.node gPool1p43_pool43Part0400
    gPool1p43_pool43Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0403 : BasePool := (.node gPool1p43_pool43Part0399
    gPool1p43_pool43Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0404 : BasePool := (.leaf ⟨((-947, -2720, -3896), (4160,
    1445, -2020), (2296,
    -3740, 2053)), 1, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0405 : BasePool := (.leaf ⟨((-3155, -1400, -3400),
    (-3160,
    3323, 1564), (1880, 3236,
    -3077)), 2, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0406 : BasePool := (.node gPool1p43_pool43Part0404
    gPool1p43_pool43Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0407 : BasePool := (.leaf ⟨((1445, 4576, 668), (2720,
    -275,
    -4000), (-3740, 1568,
    -2651)), 3, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0408 : BasePool := (.leaf ⟨((605, -3020, -3740), (-2684,
    2915, -2788), (3988, 2420,
    -1309)), 4, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0409 : BasePool := (.node gPool1p43_pool43Part0407
    gPool1p43_pool43Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0410 : BasePool := (.node gPool1p43_pool43Part0406
    gPool1p43_pool43Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0411 : BasePool := (.node gPool1p43_pool43Part0403
    gPool1p43_pool43Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0412 : BasePool := (.node gPool1p43_pool43Part0396
    gPool1p43_pool43Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0413 : BasePool := (.leaf ⟨((1445, -2020, 4160), (4420,
    1885, -620), (-1360, 3980, 2405)), 1, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0414 : BasePool := (.leaf ⟨((1309, 700, -4612), (-4012,
    -2275,
    -1484), (-2380, 4220, -35)), 2, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0415 : BasePool := (.node gPool1p43_pool43Part0413
    gPool1p43_pool43Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0416 : BasePool := (.leaf ⟨((-2529, 822, -4050), (-1278,
    -4671, -150), (-3930, 990, 2655)), 0, 4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0417 : BasePool := (.leaf ⟨((-3825, -2550, -1530), (2754,
    -2097, -3390), (1122, -3546, 3105)), 0, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0418 : BasePool := (.node gPool1p43_pool43Part0416
    gPool1p43_pool43Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0419 : BasePool := (.node gPool1p43_pool43Part0415
    gPool1p43_pool43Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0420 : BasePool := (.leaf ⟨((-3279, -3222,
    -1530), (-1278, -879, 4590), (-3330, 3510, -255)), 0, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0421 : BasePool := (.leaf ⟨((849, 4518, 1530),
    (-18, -1551, 4590), (4770, -810, -255)), 0, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0422 : BasePool := (.node gPool1p43_pool43Part0420
    gPool1p43_pool43Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0423 : BasePool := (.leaf ⟨((-4763, -884, 80),
    (-116, 187, -4840), (880, -4760, -205)), 2, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0424 : BasePool := (.leaf ⟨((-901, 3332, 3400), (2180,
    3365, -2720), (-4232, 1024, -2125)), 2, 1, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0425 : BasePool := (.node gPool1p43_pool43Part0423
    gPool1p43_pool43Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0426 : BasePool := (.node gPool1p43_pool43Part0422
    gPool1p43_pool43Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0427 : BasePool := (.node gPool1p43_pool43Part0419
    gPool1p43_pool43Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0428 : BasePool := (.leaf ⟨((-1517,
    -3056, 3440), (4144, 667, 2420), (-2000, 3700, 2405)), 2, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0429 : BasePool := (.leaf ⟨((773, 4520,
    1564), (3400, 595, -3400), (-3364, 1640, -3077)), 2, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0430 : BasePool := (.node gPool1p43_pool43Part0428
    gPool1p43_pool43Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0431 : BasePool := (.leaf ⟨((-355, 4580,
    1540), (1676, 1565, -4268), (-4532, 220, -1699)), 2, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0432 : BasePool := (.leaf ⟨((-1075, 4280, -2000),
    (-584, 1915, 4412), (4688, 1220, 91)), 2, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0433 : BasePool := (.node gPool1p43_pool43Part0431
    gPool1p43_pool43Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0434 : BasePool := (.node gPool1p43_pool43Part0430
    gPool1p43_pool43Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0435 : BasePool := (.leaf ⟨((-1883, -4220,
    -1456), (-1660, -805, 4480), (-4144, 2240, -1133)), 2, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0436 : BasePool := (.leaf ⟨((-3043, 3740,
    -476), (-3700, -2845, 1300), (724, 1180, 4643)), 2, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0437 : BasePool := (.node gPool1p43_pool43Part0435
    gPool1p43_pool43Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0438 : BasePool := (.leaf ⟨((1885, 4420,
    620), (1972, -221, -4420), (-4004, 1972, -1885)), 2, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0439 : BasePool := (.leaf ⟨((539, 4748, -800),
    (-2060, 955, 4280), (4352, -136, 2125)), 2, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0440 : BasePool := (.node gPool1p43_pool43Part0438
    gPool1p43_pool43Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0441 : BasePool := (.node gPool1p43_pool43Part0437
    gPool1p43_pool43Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0442 : BasePool := (.node gPool1p43_pool43Part0434
    gPool1p43_pool43Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0443 : BasePool := (.node gPool1p43_pool43Part0427
    gPool1p43_pool43Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0444 : BasePool := (.node gPool1p43_pool43Part0412
    gPool1p43_pool43Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0445 : BasePool := (.leaf ⟨((-3155, 3400, 1400), (-1880,
    -3077, 3236), (3160, 1564, 3323)), 2, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0446 : BasePool := (.leaf ⟨((-205, -4624, 1432), (880,
    -1445, -4540), (4760, 68, 901)), 2, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0447 : BasePool := (.node gPool1p43_pool43Part0445
    gPool1p43_pool43Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0448 : BasePool := (.leaf ⟨((4645, 592, 1244), (1360,
    -2669,
    -3808), (220, 4000, -2725)), 2, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0449 : BasePool := (.leaf ⟨((3035, 3644, -992), (-2620,
    1115, -3920), (-2720, 2992, 2669)), 2, 6, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0450 : BasePool := (.node gPool1p43_pool43Part0448
    gPool1p43_pool43Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0451 : BasePool := (.node gPool1p43_pool43Part0447
    gPool1p43_pool43Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0452 : BasePool := (.leaf ⟨((3355, 3124, 1568), (3020,
    -3685, 880), (1760, 368, -4499)), 2, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0453 : BasePool := (.leaf ⟨((-3043, -3740, 476), (1460,
    -605, 4580), (-3476, 3020, 1507)), 3, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0454 : BasePool := (.node gPool1p43_pool43Part0452
    gPool1p43_pool43Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0455 : BasePool := (.leaf ⟨((-403, -1760, 4496), (4000,
    2405, 1300), (-2704, 3820, 1253)), 3, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0456 : BasePool := (.leaf ⟨((-2915, 3020, -2420), (2684,
    -605, -3988), (-2788, -3740, -1309)), 3, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0457 : BasePool := (.node gPool1p43_pool43Part0455
    gPool1p43_pool43Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0458 : BasePool := (.node gPool1p43_pool43Part0454
    gPool1p43_pool43Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0459 : BasePool := (.node gPool1p43_pool43Part0451
    gPool1p43_pool43Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0460 : BasePool := (.leaf ⟨((-251, 4760, 868), (2632,
    -595,
    4024), (4060, 680, -2555)), 3, 3, 2,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0461 : BasePool := (.leaf ⟨((4421, 1972, 200), (1780,
    -4165,
    1720), (872, -1496, -4525)), 3, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0462 : BasePool := (.node gPool1p43_pool43Part0460
    gPool1p43_pool43Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0463 : BasePool := (.leaf ⟨((-1699, -4268, -1540), (-220,
    -1565, 4580), (-4532, 1676, 355)), 3, 4, 14,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0464 : BasePool := (.leaf ⟨((4195, -2180, -1060), (2284,
    2845, 3188), (-812, -3260, 3491)), 2, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0465 : BasePool := (.node gPool1p43_pool43Part0463
    gPool1p43_pool43Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0466 : BasePool := (.node gPool1p43_pool43Part0462
    gPool1p43_pool43Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0467 : BasePool := (.leaf ⟨((-2075, -3824, 2132), (3280,
    205, 3560), (-2900, 2968, 2501)), 2, 6,
    13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0468 : BasePool := (.leaf ⟨((2597, -1220, -3904), (-1220,
    -4645, 640), (-3904, 640, -2797)), 3, 2, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0469 : BasePool := (.node gPool1p43_pool43Part0467
    gPool1p43_pool43Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0470 : BasePool := (.leaf ⟨((989, 4060, -2452), (4148,
    -1955, -1564), (-2300, -1780, -3875)), 3, 3,
    13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0471 : BasePool := (.leaf ⟨((-1885, 3980, 2020), (-3164,
    355, -3652), (-3148, -2740, 2461)), 2, 2, 12,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0472 : BasePool := (.node gPool1p43_pool43Part0470
    gPool1p43_pool43Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0473 : BasePool := (.node gPool1p43_pool43Part0469
    gPool1p43_pool43Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0474 : BasePool := (.node gPool1p43_pool43Part0466
    gPool1p43_pool43Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0475 : BasePool := (.node gPool1p43_pool43Part0459
    gPool1p43_pool43Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0476 : BasePool := (.leaf ⟨((-1075, 3656, 2992), (1720,
    -2555, 3740), (4400,
    1892, -731)), 2, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0477 : BasePool := (.leaf ⟨((2725, -1244, -3808), (220,
    4645, -1360), (4000, 592,
    2669)), 2, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0478 : BasePool := (.node gPool1p43_pool43Part0476
    gPool1p43_pool43Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0479 : BasePool := (.leaf ⟨((-3995, -1972, -1904), (1460,
    -4379, 1472), (-2320, 640,
    4205)), 3, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0480 : BasePool := (.leaf ⟨((-667, 2240, -4244), (640,
    -4205, -2320), (-4756, -880, 283)),
    2, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0481 : BasePool := (.node gPool1p43_pool43Part0479
    gPool1p43_pool43Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0482 : BasePool := (.node gPool1p43_pool43Part0478
    gPool1p43_pool43Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0483 : BasePool := (.leaf ⟨((955, 3880, -2740), (-920,
    2893,
    3776), (4660, -224,
    1307)), 2, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0484 : BasePool := (.leaf ⟨((2405, -620, 4160), (3476,
    -2405, -2368), (2368, 4160, -749)),
    3, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0485 : BasePool := (.node gPool1p43_pool43Part0483
    gPool1p43_pool43Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0486 : BasePool := (.leaf ⟨((3589, 3080, -1052), (-2552,
    3635, 1936), (2020, -880, 4315)),
    3, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0487 : BasePool := (.leaf ⟨((-283, 4756, -880), (-4244,
    -667, -2240), (-2320, 640, 4205)), 3, 1, 7,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0488 : BasePool := (.node gPool1p43_pool43Part0486
    gPool1p43_pool43Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0489 : BasePool := (.node gPool1p43_pool43Part0485
    gPool1p43_pool43Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0490 : BasePool := (.node gPool1p43_pool43Part0482
    gPool1p43_pool43Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0491 : BasePool := (.leaf ⟨((-3035, -2320, 2980), (464,
    3565, 3248), (-3748, 2320,
    -2011)), 3, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0492 : BasePool := (.leaf ⟨((-3355, -1568, -3124), (1760,
    -4499, 368), (-3020, -880,
    3685)), 3, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0493 : BasePool := (.node gPool1p43_pool43Part0491
    gPool1p43_pool43Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0494 : BasePool := (.leaf ⟨((4545, -366, -1638), (810,
    -3663, 3066), (-1470, -3150,
    -3375)), 0, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0495 : BasePool := (.leaf ⟨((2501, 3560, -2132), (-2968,
    -205, -3824), (-2900, 3280,
    2075)), 2, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0496 : BasePool := (.node gPool1p43_pool43Part0494
    gPool1p43_pool43Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0497 : BasePool := (.node gPool1p43_pool43Part0493
    gPool1p43_pool43Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0498 : BasePool := (.leaf ⟨((2501, -2968, -2900), (-3560,
    205, -3280),
    (2132, 3824, -2075)), 2, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0499 : BasePool := (.leaf ⟨((3677, 1564, -2740), (1036,
    -4573, -1220), (-2980,
    340, -3805)), 3, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0500 : BasePool := (.node gPool1p43_pool43Part0498
    gPool1p43_pool43Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0501 : BasePool := (.leaf ⟨((-3485, -3220, -980), (2380,
    -3355, 2560),
    (-2380, 1360, 3995)), 3, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0502 : BasePool := (.leaf ⟨((2565, 2280, 3420), (-1368,
    4275, -1824), (-3876,
    0, 2907)), 0, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0503 : BasePool := (.node gPool1p43_pool43Part0501
    gPool1p43_pool43Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0504 : BasePool := (.node gPool1p43_pool43Part0500
    gPool1p43_pool43Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0505 : BasePool := (.node gPool1p43_pool43Part0497
    gPool1p43_pool43Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0506 : BasePool := (.node gPool1p43_pool43Part0490
    gPool1p43_pool43Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0507 : BasePool := (.node gPool1p43_pool43Part0475
    gPool1p43_pool43Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0508 : BasePool := (.node gPool1p43_pool43Part0444
    gPool1p43_pool43Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0509 : BasePool := (.node gPool1p43_pool43Part0381
    gPool1p43_pool43Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p43_pool43Part0510 : BasePool := (.node gPool1p43_pool43Part0254
    gPool1p43_pool43Part0509)

/-- Generated certificate root. -/
noncomputable def pool43 : BasePool := gPool1p43_pool43Part0510

theorem pool43_ok : poolValid 17 19 dirs17 dirs19 pool43 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
