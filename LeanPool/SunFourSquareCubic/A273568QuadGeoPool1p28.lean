/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p28 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool28` for the quad geo pool1p28 case. -/
noncomputable abbrev gPool1p28_pool28Part0000 : BasePool := (.leaf ⟨((1715, 4520, 320), (-680,
    595,
    -4760), (-4480, 1640, 845)), 1, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0001 : BasePool := (.leaf ⟨((-1935, 4254, -1278), (2070,
    2097, 3846),
    (3930, 990, -2655)), 0, 5, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0002 : BasePool := (.node gPool1p28_pool28Part0000
    gPool1p28_pool28Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0003 : BasePool := (.leaf ⟨((-3995, -2240, 1580), (-2720,
    2893,
    -2776), (340, -3176, -3643)), 2, 5, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0004 : BasePool := (.leaf ⟨((1075, 200, -4720), (1720,
    -4525, 200),
    (-4400, -1720, -1075)), 4, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0005 : BasePool := (.node gPool1p28_pool28Part0003
    gPool1p28_pool28Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0006 : BasePool := (.node gPool1p28_pool28Part0002
    gPool1p28_pool28Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0007 : BasePool := (.leaf ⟨((255, 2754, -3978), (-810,
    -3903, -2754), (-4770, 810, 255)), 0, 5, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0008 : BasePool := (.leaf ⟨((-2395, 1540, 3920), (-1540,
    3877,
    -2464), (-3920, -2464, -1427)), 3, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0009 : BasePool := (.node gPool1p28_pool28Part0007
    gPool1p28_pool28Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0010 : BasePool := (.leaf ⟨((-1615, 1558, -4294), (-3230,
    2831, 2242), (3230, 3610, 95)), 3, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0011 : BasePool := (.leaf ⟨((-1615, 3230, 3230), (4294,
    -95,
    2242),
    (1558, 3610, -2831)), 1, 2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0012 : BasePool := (.node gPool1p28_pool28Part0010
    gPool1p28_pool28Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0013 : BasePool := (.node gPool1p28_pool28Part0009
    gPool1p28_pool28Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0014 : BasePool := (.node gPool1p28_pool28Part0006
    gPool1p28_pool28Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0015 : BasePool := (.leaf ⟨((3635, 880, 3080), (-880,
    -4205, 2240), (3080, -2240, -2995)), 3, 0, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0016 : BasePool := (.leaf ⟨((955, -2060, 4280), (-2740,
    -3805,
    -1220), (3880, -2180, -1915)), 2, 0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0017 : BasePool := (.node gPool1p28_pool28Part0015
    gPool1p28_pool28Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0018 : BasePool := (.leaf ⟨((-945, 3390, 3330), (2934,
    3087,
    -2310), (-3738, 1566, -2655)), 0, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0019 : BasePool := (.leaf ⟨((1935, -1530, -4170), (1902,
    -3825,
    2286), (-4014, -2550, -927)), 0, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0020 : BasePool := (.node gPool1p28_pool28Part0018
    gPool1p28_pool28Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0021 : BasePool := (.node gPool1p28_pool28Part0017
    gPool1p28_pool28Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0022 : BasePool := (.leaf ⟨((-3077, -1640, 3364),
    (-3400, -595, -3400), (1564, -4520, -773)), 1, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0023 : BasePool := (.leaf ⟨((35, -4012, -2716), (-4220,
    1309, -1988), (2380, 2380, -3485)), 1, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0024 : BasePool := (.node gPool1p28_pool28Part0022
    gPool1p28_pool28Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0025 : BasePool := (.leaf ⟨((-3995, -980, 2560), (-340,
    4667, 1256), (-2720, 856, -3917)), 1, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0026 : BasePool := (.leaf ⟨((2405, -1360, 3980), (2000,
    4403,
    296), (-3700, 1496, 2747)), 1, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0027 : BasePool := (.node gPool1p28_pool28Part0025
    gPool1p28_pool28Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0028 : BasePool := (.node gPool1p28_pool28Part0024
    gPool1p28_pool28Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0029 : BasePool := (.node gPool1p28_pool28Part0021
    gPool1p28_pool28Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0030 : BasePool := (.node gPool1p28_pool28Part0014
    gPool1p28_pool28Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0031 : BasePool := (.leaf ⟨((3805, 508,
    2956), (-2740, 2531, 3092), (-1220, -4100, 2275)), 1, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0032 : BasePool := (.leaf ⟨((1925, 3836, -2248),
    (-4220, 805, -2240), (-1400, 2848, 3661)), 1, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0033 : BasePool := (.node gPool1p28_pool28Part0031
    gPool1p28_pool28Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0034 : BasePool := (.leaf ⟨((2917, 256, 3860),
    (-2144, -3917, 1880), (3220, -2840, -2245)), 2, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0035 : BasePool := (.leaf ⟨((205, -3560, -3280),
    (-2968, 2501, -2900), (3824, 2132, -2075)), 2, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0036 : BasePool := (.node gPool1p28_pool28Part0034
    gPool1p28_pool28Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0037 : BasePool := (.node gPool1p28_pool28Part0033
    gPool1p28_pool28Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0038 : BasePool := (.leaf ⟨((101,
    -4000, -2732), (4832, 275, -224), (340, -2720, 3995)), 2, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0039 : BasePool := (.leaf ⟨((-3995, 340,
    2720), (980, 4667, 856), (-2560, 1256, -3917)), 2, 5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0040 : BasePool := (.node gPool1p28_pool28Part0038
    gPool1p28_pool28Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0041 : BasePool := (.leaf ⟨((-1715, 2968,
    -3424), (680, -3451, -3332), (-4480, -1660, 805)), 2, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0042 : BasePool := (.leaf ⟨((3875, 44, 2908),
    (-220, 4835, 220), (-2900, -308, 3869)), 2, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0043 : BasePool := (.node gPool1p28_pool28Part0041
    gPool1p28_pool28Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0044 : BasePool := (.node gPool1p28_pool28Part0040
    gPool1p28_pool28Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0045 : BasePool := (.node gPool1p28_pool28Part0037
    gPool1p28_pool28Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0046 : BasePool := (.leaf ⟨((-845,
    -1376, 4568), (-320, 4645, 1340), (-4760, -68, -901)), 2, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0047 : BasePool := (.leaf ⟨((2461, -1852,
    -3740), (460, -4195, 2380), (-4148, -1564, -1955)), 3, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0048 : BasePool := (.node gPool1p28_pool28Part0046
    gPool1p28_pool28Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0049 : BasePool := (.leaf ⟨((-2893,
    2776, 2720), (-3176, -3643, 340), (2240, -1580, 3995)), 3, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0050 : BasePool := (.leaf ⟨((2629, 3272,
    -2420), (-3560, 3245, 520), (1972, 1496, 4165)), 3, 1, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0051 : BasePool := (.node gPool1p28_pool28Part0049
    gPool1p28_pool28Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0052 : BasePool := (.node gPool1p28_pool28Part0048
    gPool1p28_pool28Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0053 : BasePool := (.leaf ⟨((-1619,
    2408, 3880), (4280, -635, 2180), (1592, 4156, -1915)), 3, 1, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0054 : BasePool := (.leaf ⟨((3859, -1888,
    -2240), (-2720, -3685, -1580), (-1088, 2516, -3995)), 3, 1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0055 : BasePool := (.node gPool1p28_pool28Part0053
    gPool1p28_pool28Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0056 : BasePool := (.leaf ⟨((-1115,
    -1852, 4336), (2620, 3461, 2152), (-3920, 2840, 205)), 3, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0057 : BasePool := (.leaf ⟨((-349, -3500,
    -3332), (4732, -925, 476), (-980, -3220, 3485)), 4, 2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0058 : BasePool := (.node gPool1p28_pool28Part0056
    gPool1p28_pool28Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0059 : BasePool := (.node gPool1p28_pool28Part0055
    gPool1p28_pool28Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0060 : BasePool := (.node gPool1p28_pool28Part0052
    gPool1p28_pool28Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0061 : BasePool := (.node gPool1p28_pool28Part0045
    gPool1p28_pool28Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0062 : BasePool := (.node gPool1p28_pool28Part0030
    gPool1p28_pool28Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0063 : BasePool := (.leaf ⟨((-3475, -2720, -2000), (3104,
    -1445, -3428), (1328, -3740, 2779)), 4, 2, 3,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0064 : BasePool := (.leaf ⟨((-605, 1460, 4580), (-3740,
    -3043, 476), (3020, -3476, 1507)), 4, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0065 : BasePool := (.node gPool1p28_pool28Part0063
    gPool1p28_pool28Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0066 : BasePool := (.leaf ⟨((-2765, -3880, -880), (-680,
    -595, 4760), (-3920, 2840, -205)), 4, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0067 : BasePool := (.leaf ⟨((2995, -3080, -2240), (-3640,
    -1477, -2836), (1120, 3436, -3227)), 1, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0068 : BasePool := (.node gPool1p28_pool28Part0066
    gPool1p28_pool28Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0069 : BasePool := (.node gPool1p28_pool28Part0065
    gPool1p28_pool28Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0070 : BasePool := (.leaf ⟨((-3475, 3104, 1328), (-2720,
    -1445, -3740), (-2000, -3428, 2779)), 1,
    6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0071 : BasePool := (.leaf ⟨((-2845, -1180, 3740), (2180,
    3365, 2720), (-3260, 3280, -1445)), 1, 0, 4,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0072 : BasePool := (.node gPool1p28_pool28Part0070
    gPool1p28_pool28Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0073 : BasePool := (.leaf ⟨((-2885, 3080, -2380), (-3080,
    5,
    3740), (2380, 3740, 1955)), 4, 0, 4,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0074 : BasePool := (.leaf ⟨((-2655, -1566, 3738), (-2310,
    -3087, -2934), (3330, -3390, 945)), 0, 6, 5,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0075 : BasePool := (.node gPool1p28_pool28Part0073
    gPool1p28_pool28Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0076 : BasePool := (.node gPool1p28_pool28Part0072
    gPool1p28_pool28Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0077 : BasePool := (.node gPool1p28_pool28Part0069
    gPool1p28_pool28Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0078 : BasePool := (.leaf ⟨((3355, 3472, -404), (3440,
    -3379, -472), (-620, 40,
    -4805)), 1, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0079 : BasePool := (.leaf ⟨((1133, -1456, 4480), (4144,
    -1883, -1660), (2240, 4220, 805)),
    2, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0080 : BasePool := (.node gPool1p28_pool28Part0078
    gPool1p28_pool28Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0081 : BasePool := (.leaf ⟨((-3227, -2240, -2836),
    (-1120,
    -2995, 3640), (-3436, 3080,
    1477)), 2, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0082 : BasePool := (.leaf ⟨((3043, 2924, 2380), (-3076,
    157,
    3740), (2180, -3860, 1955)),
    3, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0083 : BasePool := (.node gPool1p28_pool28Part0081
    gPool1p28_pool28Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0084 : BasePool := (.node gPool1p28_pool28Part0080
    gPool1p28_pool28Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0085 : BasePool := (.leaf ⟨((-3707, 1724, -2600), (3076,
    2693, -2600), (520, -3640,
    -3155)), 3, 1, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0086 : BasePool := (.leaf ⟨((-4403, 296, -2000), (-1496,
    2747, 3700), (1360, 3980,
    -2405)), 3, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0087 : BasePool := (.node gPool1p28_pool28Part0085
    gPool1p28_pool28Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0088 : BasePool := (.leaf ⟨((-3995, -2380, 1360), (1460,
    187, 4616), (-2320, 4216,
    563)), 3, 5, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0089 : BasePool := (.leaf ⟨((595, -3400, 3400), (2840,
    3013,
    2516), (-3880, 1684, 2363)), 3,
    6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0090 : BasePool := (.node gPool1p28_pool28Part0088
    gPool1p28_pool28Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0091 : BasePool := (.node gPool1p28_pool28Part0087
    gPool1p28_pool28Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0092 : BasePool := (.node gPool1p28_pool28Part0084
    gPool1p28_pool28Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0093 : BasePool := (.node gPool1p28_pool28Part0077
    gPool1p28_pool28Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0094 : BasePool := (.leaf ⟨((-2915, -3868, 124), (3820,
    -2851, 868),
    (-620, 620, 4765)), 3, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0095 : BasePool := (.leaf ⟨((2831, -2242, -3230), (3610,
    -95, 3230), (-1558,
    -4294, 1615)), 2, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0096 : BasePool := (.node gPool1p28_pool28Part0094
    gPool1p28_pool28Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0097 : BasePool := (.leaf ⟨((-1615, -4522, -646), (-4370,
    1729, -1178),
    (1330, 190, -4655)), 1, 5, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0098 : BasePool := (.leaf ⟨((817, 2090, 4294), (-4750,
    -95,
    950), (494, -4370,
    2033)), 3, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0099 : BasePool := (.node gPool1p28_pool28Part0097
    gPool1p28_pool28Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0100 : BasePool := (.node gPool1p28_pool28Part0096
    gPool1p28_pool28Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0101 : BasePool := (.leaf ⟨((2555, 4060, -680), (3740,
    -1955, 2380), (1720,
    -1780, -4165)), 4, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0102 : BasePool := (.leaf ⟨((-4205, -2240, 880), (2240,
    -2995, 3080), (-880, 3080,
    3635)), 1, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0103 : BasePool := (.node gPool1p28_pool28Part0101
    gPool1p28_pool28Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0104 : BasePool := (.leaf ⟨((-605, 1180, 4660), (4580,
    -1285, 920), (1460, 4520,
    -955)), 1, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0105 : BasePool := (.leaf ⟨((-4165, 1720, 1780), (-680,
    2555, -4060), (-2380, -3740,
    -1955)), 4, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0106 : BasePool := (.node gPool1p28_pool28Part0104
    gPool1p28_pool28Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0107 : BasePool := (.node gPool1p28_pool28Part0103
    gPool1p28_pool28Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0108 : BasePool := (.node gPool1p28_pool28Part0100
    gPool1p28_pool28Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0109 : BasePool := (.leaf ⟨((-2125, 2720, -3400), (-800,
    3475,
    3280), (4280, 2000, -1075)), 1, 0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0110 : BasePool := (.leaf ⟨((2395, 1120, 4060), (3920,
    1115,
    -2620),
    (-1540, 4580, -355)), 1, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0111 : BasePool := (.node gPool1p28_pool28Part0109
    gPool1p28_pool28Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0112 : BasePool := (.leaf ⟨((-1075, -1720, -4400), (200,
    -4525,
    1720), (-4720, 200, 1075)), 2, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0113 : BasePool := (.leaf ⟨((485, 4720, -980), (4480,
    -805,
    -1660),
    (-1780, -740, -4445)), 4, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0114 : BasePool := (.node gPool1p28_pool28Part0112
    gPool1p28_pool28Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0115 : BasePool := (.node gPool1p28_pool28Part0111
    gPool1p28_pool28Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0116 : BasePool := (.leaf ⟨((35, -3620, 3220), (2980,
    2555,
    2840), (-3820, 1960, 2245)), 4, 0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0117 : BasePool := (.leaf ⟨((-3995, -2320, 1460), (-2720,
    3035,
    -2620), (340, -2980, -3805)), 4, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0118 : BasePool := (.node gPool1p28_pool28Part0116
    gPool1p28_pool28Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0119 : BasePool := (.leaf ⟨((-3087, 2934, 2310), (3390,
    945,
    3330), (1566, 3738, -2655)), 0, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0120 : BasePool := (.leaf ⟨((3201, 630, 3582), (3150,
    1905,
    -3150),
    (-1818, 4410, 849)), 0, 3, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0121 : BasePool := (.node gPool1p28_pool28Part0119
    gPool1p28_pool28Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0122 : BasePool := (.node gPool1p28_pool28Part0118
    gPool1p28_pool28Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0123 : BasePool := (.node gPool1p28_pool28Part0115
    gPool1p28_pool28Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0124 : BasePool := (.node gPool1p28_pool28Part0108
    gPool1p28_pool28Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0125 : BasePool := (.node gPool1p28_pool28Part0093
    gPool1p28_pool28Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0126 : BasePool := (.node gPool1p28_pool28Part0062
    gPool1p28_pool28Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0127 : BasePool := (.leaf ⟨((1905, 3906, -2142), (-4410,
    1983, -306), (630, 2070, 4335)), 0, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0128 : BasePool := (.leaf ⟨((3105,
    3630, -810), (3510, -2511, 2202), (1230, -1998, -4239)), 0, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0129 : BasePool := (.node gPool1p28_pool28Part0127
    gPool1p28_pool28Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0130 : BasePool := (.leaf ⟨((-1551, 1782, -4230), (4482,
    1551, -990), (990, -4230, -2145)), 0, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0131 : BasePool := (.leaf ⟨((-3519, -2142, 2550), (42,
    3681,
    3150), (-3330, 2310, -2655)), 0, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0132 : BasePool := (.node gPool1p28_pool28Part0130
    gPool1p28_pool28Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0133 : BasePool := (.node gPool1p28_pool28Part0129
    gPool1p28_pool28Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0134 : BasePool := (.leaf ⟨((849, 3150, 3582), (4410,
    -1905,
    630), (1818, 3150, -3201)), 0, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0135 : BasePool := (.leaf ⟨((3105, -1230, -3510), (-3258,
    -3105, -1794), (-1794, 3510, -2817)), 0, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0136 : BasePool := (.node gPool1p28_pool28Part0134
    gPool1p28_pool28Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0137 : BasePool := (.leaf ⟨((4305, 1170, -1890), (198,
    -4305, -2214), (-2214, 1890, -3873)), 0, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0138 : BasePool := (.leaf ⟨((-879, -3510, 3222), (4590,
    255,
    1530), (-1278, 3330, 3279)), 0, 3, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0139 : BasePool := (.node gPool1p28_pool28Part0137
    gPool1p28_pool28Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0140 : BasePool := (.node gPool1p28_pool28Part0136
    gPool1p28_pool28Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0141 : BasePool := (.node gPool1p28_pool28Part0133
    gPool1p28_pool28Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0142 : BasePool := (.leaf ⟨((2385, -1134, 4062), (-4170,
    63,
    2466), (-630, -4710, -945)), 0, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0143 : BasePool := (.leaf ⟨((1377, -714, -4590), (3150,
    -3375, 1470), (-3414, -3402, -495)), 0, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0144 : BasePool := (.node gPool1p28_pool28Part0142
    gPool1p28_pool28Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0145 : BasePool := (.leaf ⟨((-3681, -3150, -42), (2310,
    -2655, -3330), (2142, -2550, 3519)), 0, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0146 : BasePool := (.leaf ⟨((447, 3654, -3150), (3150,
    2175,
    2970), (3654, -2322, -2175)), 0, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0147 : BasePool := (.node gPool1p28_pool28Part0145
    gPool1p28_pool28Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0148 : BasePool := (.node gPool1p28_pool28Part0144
    gPool1p28_pool28Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0149 : BasePool := (.leaf ⟨((-1071, -4122, 2310), (1122,
    2079, 4230), (-4590, 1470, 495)), 0, 4,
    17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0150 : BasePool := (.leaf ⟨((-2655, -990, -3930), (3846,
    -2097, -2070), (-1278, -4254, 1935)), 0, 1, 15,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0151 : BasePool := (.node gPool1p28_pool28Part0149
    gPool1p28_pool28Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0152 : BasePool := (.leaf ⟨((-927, 810, -4686), (3714,
    3105,
    -198), (2970, -3630, -1215)), 0, 2, 6,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0153 : BasePool := (.leaf ⟨((3519, -690, -3258), (-1530,
    -4545, -690), (-2958, 1530, -3519)), 0, 2, 17,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0154 : BasePool := (.node gPool1p28_pool28Part0152
    gPool1p28_pool28Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0155 : BasePool := (.node gPool1p28_pool28Part0151
    gPool1p28_pool28Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0156 : BasePool := (.node gPool1p28_pool28Part0148
    gPool1p28_pool28Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0157 : BasePool := (.node gPool1p28_pool28Part0141
    gPool1p28_pool28Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0158 : BasePool := (.leaf ⟨((-1377, -1530, -4386), (4386,
    -1935, -702),
    (-1530, -4170, 1935)), 0, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0159 : BasePool := (.leaf ⟨((3293, 2924, -2020), (3524,
    -3043, 1340), (-460,
    -2380, -4195)), 1, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0160 : BasePool := (.node gPool1p28_pool28Part0158
    gPool1p28_pool28Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0161 : BasePool := (.leaf ⟨((-3131, 1192, -3500), (200,
    -4525, -1720),
    (-3692, -1256, 2875)), 1, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0162 : BasePool := (.leaf ⟨((-2555, 1960, -3620), (4088,
    1709, -1960), (484,
    -4088, -2555)), 1, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0163 : BasePool := (.node gPool1p28_pool28Part0161
    gPool1p28_pool28Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0164 : BasePool := (.node gPool1p28_pool28Part0160
    gPool1p28_pool28Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0165 : BasePool := (.leaf ⟨((1133, -1456, -4480), (4144,
    -1883,
    1660), (-2240, -4220, 805)), 1, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0166 : BasePool := (.leaf ⟨((955, -2060, -4280), (4748,
    539,
    800),
    (136, -4352, 2125)), 1, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0167 : BasePool := (.node gPool1p28_pool28Part0165
    gPool1p28_pool28Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0168 : BasePool := (.leaf ⟨((3355, -1760, -3020), (-1568,
    -4499, 880),
    (-3124, 368, -3685)), 1, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0169 : BasePool := (.leaf ⟨((2467, 340, 4156), (-3740,
    -1955, 2380), (1844,
    -4420, -733)), 1, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0170 : BasePool := (.node gPool1p28_pool28Part0168
    gPool1p28_pool28Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0171 : BasePool := (.node gPool1p28_pool28Part0167
    gPool1p28_pool28Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0172 : BasePool := (.node gPool1p28_pool28Part0164
    gPool1p28_pool28Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0173 : BasePool := (.leaf ⟨((157, -3740, 3076), (3860,
    1955,
    2180), (-2924, 2380, 3043)), 1, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0174 : BasePool := (.leaf ⟨((-901, -3400, 3332), (-4232,
    2125, 1024),
    (-2180, -2720, -3365)), 1, 2, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0175 : BasePool := (.node gPool1p28_pool28Part0173
    gPool1p28_pool28Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0176 : BasePool := (.leaf ⟨((-2363, 340, 4216), (-620,
    -4805, 40),
    (4184, -520, 2387)), 1, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0177 : BasePool := (.leaf ⟨((1955, -2380, 3740), (-1564,
    -4195, -1852), (4148,
    -460, -2461)), 1, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0178 : BasePool := (.node gPool1p28_pool28Part0176
    gPool1p28_pool28Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0179 : BasePool := (.node gPool1p28_pool28Part0175
    gPool1p28_pool28Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0180 : BasePool := (.leaf ⟨((-2989, 680, 3752), (-2248,
    -4165,
    -1036), (3080, -2380, 2885)), 1, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0181 : BasePool := (.leaf ⟨((1885, -620, 4420), (4004,
    -1885, -1972),
    (1972, 4420, -221)), 1, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0182 : BasePool := (.node gPool1p28_pool28Part0180
    gPool1p28_pool28Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0183 : BasePool := (.leaf ⟨((-2083, 2420, 3644), (1060,
    4195, -2180),
    (-4244, -140, -2333)), 1, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0184 : BasePool := (.leaf ⟨((-595, 680, 4760), (-4024,
    2555,
    -868), (-2632,
    -4060, 251)), 1, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0185 : BasePool := (.node gPool1p28_pool28Part0183
    gPool1p28_pool28Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0186 : BasePool := (.node gPool1p28_pool28Part0182
    gPool1p28_pool28Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0187 : BasePool := (.node gPool1p28_pool28Part0179
    gPool1p28_pool28Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0188 : BasePool := (.node gPool1p28_pool28Part0172
    gPool1p28_pool28Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0189 : BasePool := (.node gPool1p28_pool28Part0157
    gPool1p28_pool28Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0190 : BasePool := (.leaf ⟨((2629, -2420,
    -3272), (1972, 4165, -1496), (3560, -520, 3245)), 1, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0191 : BasePool := (.leaf ⟨((-389, 3160, 3652),
    (-2552, -3245, 2536), (4100, -1720, 1925)), 1, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0192 : BasePool := (.node gPool1p28_pool28Part0190
    gPool1p28_pool28Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0193 : BasePool := (.leaf ⟨((4333, -320,
    -2144), (320, -4645, 1340), (-2144, -1340, -4133)), 1, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0194 : BasePool := (.leaf ⟨((-2669, -2720,
    2992), (3808, -485, 2956), (-1360, 3980, 2405)), 1, 3, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0195 : BasePool := (.node gPool1p28_pool28Part0193
    gPool1p28_pool28Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0196 : BasePool := (.node gPool1p28_pool28Part0192
    gPool1p28_pool28Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0197 : BasePool := (.leaf ⟨((2245,
    340, -4280), (812, 4709, 800), (4216, -1088, 2125)), 1, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0198 : BasePool := (.leaf ⟨((3451, -68, 3400),
    (3260, 1445, -3280), (-968, 4624, 1075)), 1, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0199 : BasePool := (.node gPool1p28_pool28Part0197
    gPool1p28_pool28Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0200 : BasePool := (.leaf ⟨((-4261, 1148, 2000),
    (-2180, -635, -4280), (-752, -4664, 1075)), 1, 4, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0201 : BasePool := (.leaf ⟨((-3635, 880, -3080), (2992,
    -731, -3740), (-1144, -4708, 5)), 1, 4, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0202 : BasePool := (.node gPool1p28_pool28Part0200
    gPool1p28_pool28Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0203 : BasePool := (.node gPool1p28_pool28Part0199
    gPool1p28_pool28Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0204 : BasePool := (.node gPool1p28_pool28Part0196
    gPool1p28_pool28Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0205 : BasePool := (.leaf ⟨((2531, -1108,
    3980), (-1340, 4195, 2020), (-3908, -2156, 1885)), 1, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0206 : BasePool := (.leaf ⟨((3805, -668,
    -2924), (2060, -2851, 3332), (-2180, -3860, -1955)), 1, 5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0207 : BasePool := (.node gPool1p28_pool28Part0205
    gPool1p28_pool28Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0208 : BasePool := (.leaf ⟨((2555,
    -1960, 3620), (680, 4403, 1904), (-4060, -496, 2597)), 1, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0209 : BasePool := (.leaf ⟨((-2125, 1088,
    -4216), (4000, 2341, -1412), (1720, -4100, -1925)), 1, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0210 : BasePool := (.node gPool1p28_pool28Part0208
    gPool1p28_pool28Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0211 : BasePool := (.node gPool1p28_pool28Part0207
    gPool1p28_pool28Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0212 : BasePool := (.leaf ⟨((-1915, 1796, -4072), (-1220,
    -4475, -1400), (-4280, 472, 2221)), 1, 5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0213 : BasePool := (.leaf ⟨((845, -3112, -3616), (-1640,
    3259, -3188), (4480, 1780, -485)), 1, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0214 : BasePool := (.node gPool1p28_pool28Part0212
    gPool1p28_pool28Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0215 : BasePool := (.leaf ⟨((-1445, 2116, -4112), (-4420,
    635, 1880), (1360, 4312, 1741)), 1, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0216 : BasePool := (.leaf ⟨((1445, 3428, 3104), (-3740,
    2779, -1328), (-2720, -2000, 3475)), 1, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0217 : BasePool := (.node gPool1p28_pool28Part0215
    gPool1p28_pool28Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0218 : BasePool := (.node gPool1p28_pool28Part0214
    gPool1p28_pool28Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0219 : BasePool := (.node gPool1p28_pool28Part0211
    gPool1p28_pool28Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0220 : BasePool := (.node gPool1p28_pool28Part0204
    gPool1p28_pool28Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0221 : BasePool := (.leaf ⟨((-1115, -4448, 1564), (-1120,
    1811, 4352), (-4580, 640, -1445)),
    1, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0222 : BasePool := (.leaf ⟨((1955, -2380, 3740), (2180,
    -3043, -3076), (3860, 2924, -157)), 1, 6, 2,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0223 : BasePool := (.node gPool1p28_pool28Part0221
    gPool1p28_pool28Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0224 : BasePool := (.leaf ⟨((2245, 724, -4232), (3220,
    2875,
    2200), (2840, -3832, 851)), 1, 6, 9,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0225 : BasePool := (.leaf ⟨((955, -1544, 4492), (-920,
    4435,
    1720), (-4660, -1192, 581)), 1, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0226 : BasePool := (.node gPool1p28_pool28Part0224
    gPool1p28_pool28Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0227 : BasePool := (.node gPool1p28_pool28Part0223
    gPool1p28_pool28Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0228 : BasePool := (.leaf ⟨((-485, -212, 4816), (4820,
    59,
    488), (-80, 4840, 205)), 1, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0229 : BasePool := (.leaf ⟨((-1075, 752, 4664), (-2000,
    4261, -1148), (-4280, -2180, -635)), 1, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0230 : BasePool := (.node gPool1p28_pool28Part0228
    gPool1p28_pool28Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0231 : BasePool := (.leaf ⟨((-5, 220, 4840), (3740, 3077,
    -136), (-3080, 3736, -173)), 1, 6, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0232 : BasePool := (.leaf ⟨((-595, -4600, 1400), (-680,
    1477, 4564), (-4760, 364, -827)), 1, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0233 : BasePool := (.node gPool1p28_pool28Part0231
    gPool1p28_pool28Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0234 : BasePool := (.node gPool1p28_pool28Part0230
    gPool1p28_pool28Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0235 : BasePool := (.node gPool1p28_pool28Part0227
    gPool1p28_pool28Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0236 : BasePool := (.leaf ⟨((4403, 1904, -680), (-496,
    2597,
    4060), (1960, -3620, 2555)), 2, 1, 15,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0237 : BasePool := (.leaf ⟨((731, -2992, -3740), (4400,
    -1075, 1720), (-1892, -3656, 2555)), 2, 1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0238 : BasePool := (.node gPool1p28_pool28Part0236
    gPool1p28_pool28Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0239 : BasePool := (.leaf ⟨((-4525, 200, 1720), (-872,
    -4421, -1780), (1496, -1972, 4165)), 2, 1, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0240 : BasePool := (.leaf ⟨((3997, 796, -2620), (-1804,
    4253, -1460), (2060, 2180, 3805)), 2, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0241 : BasePool := (.node gPool1p28_pool28Part0239
    gPool1p28_pool28Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0242 : BasePool := (.node gPool1p28_pool28Part0238
    gPool1p28_pool28Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0243 : BasePool := (.leaf ⟨((-1939, -880, -4352), (1552,
    4315, -1564), (4160, -2020, -1445)), 2, 2,
    1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0244 : BasePool := (.leaf ⟨((2765, 3920, -680), (-2576,
    2395, 3332), (3032, -1540, 3451)), 2, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0245 : BasePool := (.node gPool1p28_pool28Part0243
    gPool1p28_pool28Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0246 : BasePool := (.leaf ⟨((2309, -3640, 2212), (-1288,
    -2995, -3584), (4060, 1120, -2395)), 2, 2, 6,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0247 : BasePool := (.leaf ⟨((1613, -2560, 3784), (-1760,
    3355, 3020), (-4216, -2380, 187)), 2, 2, 7,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0248 : BasePool := (.node gPool1p28_pool28Part0246
    gPool1p28_pool28Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0249 : BasePool := (.node gPool1p28_pool28Part0245
    gPool1p28_pool28Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0250 : BasePool := (.node gPool1p28_pool28Part0242
    gPool1p28_pool28Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0251 : BasePool := (.node gPool1p28_pool28Part0235
    gPool1p28_pool28Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0252 : BasePool := (.node gPool1p28_pool28Part0220
    gPool1p28_pool28Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0253 : BasePool := (.node gPool1p28_pool28Part0189
    gPool1p28_pool28Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0254 : BasePool := (.node gPool1p28_pool28Part0126
    gPool1p28_pool28Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0255 : BasePool := (.leaf ⟨((2077, 340, 4364),
    (4060, -1955, -1780), (1636, 4420, -1123)), 2, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0256 : BasePool := (.leaf ⟨((-3397, -3160, 1396),
    (-1720, 3245, 3160), (-2996, 1720, -3397)), 2, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0257 : BasePool := (.node gPool1p28_pool28Part0255
    gPool1p28_pool28Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0258 : BasePool := (.leaf ⟨((2765, -880, 3880),
    (2896, 3685, -1228), (-2728, 3020, 2629)), 2, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0259 : BasePool := (.leaf ⟨((-1531, 4580, -392), (-2908,
    -1285, -3656), (-3560, -920, 3155)), 2, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0260 : BasePool := (.node gPool1p28_pool28Part0258
    gPool1p28_pool28Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0261 : BasePool := (.node gPool1p28_pool28Part0257
    gPool1p28_pool28Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0262 : BasePool := (.leaf ⟨((1477, -3080,
    -3436), (-3640, -2995, 1120), (-2836, 2240, -3227)), 2, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0263 : BasePool := (.leaf ⟨((2611, 520,
    -4048), (3848, -1915, 2236), (-1360, -4420, -1445)), 2, 3, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0264 : BasePool := (.node gPool1p28_pool28Part0262
    gPool1p28_pool28Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0265 : BasePool := (.leaf ⟨((3259,
    1780, -3112), (-3188, -485, -3616), (-1640, 4480, 845)), 2, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0266 : BasePool := (.leaf ⟨((2077, 4060,
    -1636), (-340, 1955, 4420), (4364, -1780, 1123)), 2, 3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0267 : BasePool := (.node gPool1p28_pool28Part0265
    gPool1p28_pool28Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0268 : BasePool := (.node gPool1p28_pool28Part0264
    gPool1p28_pool28Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0269 : BasePool := (.node gPool1p28_pool28Part0261
    gPool1p28_pool28Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0270 : BasePool := (.leaf ⟨((955, -4280, 2060), (-136,
    -2125, -4352), (4748, 800, -539)), 2, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0271 : BasePool := (.leaf ⟨((-1699,
    -1540, -4268), (4532, -355, -1676), (220, -4580, 1565)), 2, 3, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0272 : BasePool := (.node gPool1p28_pool28Part0270
    gPool1p28_pool28Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0273 : BasePool := (.leaf ⟨((-221, 4420, -1972), (1972,
    1885, 4004), (4420, -620, -1885)), 2, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0274 : BasePool := (.leaf ⟨((485,
    2720, -3980), (3808, -2669, -1360), (-2956, -2992, -2405)), 2, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0275 : BasePool := (.node gPool1p28_pool28Part0273
    gPool1p28_pool28Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0276 : BasePool := (.node gPool1p28_pool28Part0272
    gPool1p28_pool28Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0277 : BasePool := (.leaf ⟨((2845, -3260, 2180), (-3188,
    -3491, -1060), (2284, -812, -4195)), 2, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0278 : BasePool := (.leaf ⟨((4741, 712, -700), (-920,
    4435,
    -1720), (388, 1816, 4475)), 2, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0279 : BasePool := (.node gPool1p28_pool28Part0277
    gPool1p28_pool28Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0280 : BasePool := (.leaf ⟨((4067, 2444, -980), (2044,
    -4067, -1660), (-1660, 980, -4445)), 2, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0281 : BasePool := (.leaf ⟨((1955, -340, 4420), (572,
    -4771,
    -620), (4396, 772, -1885)), 2, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0282 : BasePool := (.node gPool1p28_pool28Part0280
    gPool1p28_pool28Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0283 : BasePool := (.node gPool1p28_pool28Part0279
    gPool1p28_pool28Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0284 : BasePool := (.node gPool1p28_pool28Part0276
    gPool1p28_pool28Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0285 : BasePool := (.node gPool1p28_pool28Part0269
    gPool1p28_pool28Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0286 : BasePool := (.leaf ⟨((485, -4480, 1780), (-2048,
    -1811, -4000), (4364, -352, -2075)), 2, 4,
    14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0287 : BasePool := (.leaf ⟨((-2125, 800, -4280), (-4352,
    -539, 2060), (-136, 4748, 955)), 2, 4, 18,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0288 : BasePool := (.node gPool1p28_pool28Part0286
    gPool1p28_pool28Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0289 : BasePool := (.leaf ⟨((4205, 1472, -1904), (-640,
    4379, 1972), (2320, -1460, 3995)), 2, 5, 1,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0290 : BasePool := (.leaf ⟨((-3355, -1360, 3220), (3440,
    -493, 3376), (-620, 4624, 1307)), 2, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0291 : BasePool := (.node gPool1p28_pool28Part0289
    gPool1p28_pool28Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0292 : BasePool := (.node gPool1p28_pool28Part0288
    gPool1p28_pool28Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0293 : BasePool := (.leaf ⟨((-605, 2788, -3916), (-4660,
    -1309, -212), (-1180, 3740, 2845)), 2, 5,
    3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0294 : BasePool := (.leaf ⟨((-1075, 3896, -2672), (1720,
    2875, 3500), (4400, -172, -2021)), 2, 5, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0295 : BasePool := (.node gPool1p28_pool28Part0293
    gPool1p28_pool28Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0296 : BasePool := (.leaf ⟨((-35, -1484, -4612), (-4220,
    2275, -700), (2380, 4012, -1309)), 2, 5, 8,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0297 : BasePool := (.leaf ⟨((-2875, 1256, -3692), (-1720,
    -4525, -200), (-3500, 1192, 3131)), 2, 5, 11,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0298 : BasePool := (.node gPool1p28_pool28Part0296
    gPool1p28_pool28Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0299 : BasePool := (.node gPool1p28_pool28Part0295
    gPool1p28_pool28Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0300 : BasePool := (.node gPool1p28_pool28Part0292
    gPool1p28_pool28Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0301 : BasePool := (.leaf ⟨((635, 4664, -1148), (-4280,
    1075, 2000), (2180, 752,
    4261)), 2, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0302 : BasePool := (.leaf ⟨((3355, 3220, -1360), (-620,
    -1307, -4624), (-3440, 3376,
    -493)), 2, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0303 : BasePool := (.node gPool1p28_pool28Part0301
    gPool1p28_pool28Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0304 : BasePool := (.leaf ⟨((-2995, -3640, 1120), (-3080,
    1477, -3436), (2240,
    -2836, -3227)), 2, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0305 : BasePool := (.leaf ⟨((1885, -2156, 3908), (2020,
    4195, 1340), (-3980, 1108,
    2531)), 2, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0306 : BasePool := (.node gPool1p28_pool28Part0304
    gPool1p28_pool28Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0307 : BasePool := (.node gPool1p28_pool28Part0303
    gPool1p28_pool28Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0308 : BasePool := (.leaf ⟨((2501, -2132, 3560), (2900,
    -2075, -3280),
    (2968, 3824, 205)), 3, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0309 : BasePool := (.leaf ⟨((2395, -1540, -3920), (3332,
    3451, 680), (2576,
    -3032, 2765)), 3, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0310 : BasePool := (.node gPool1p28_pool28Part0308
    gPool1p28_pool28Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0311 : BasePool := (.leaf ⟨((-901, 1432, -4540), (4760,
    205,
    -880), (-68,
    -4624, -1445)), 3, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0312 : BasePool := (.leaf ⟨((-1253, -3820, 2704), (1300,
    2405, 4000), (-4496,
    1760, 403)), 3, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0313 : BasePool := (.node gPool1p28_pool28Part0311
    gPool1p28_pool28Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0314 : BasePool := (.node gPool1p28_pool28Part0310
    gPool1p28_pool28Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0315 : BasePool := (.node gPool1p28_pool28Part0307
    gPool1p28_pool28Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0316 : BasePool := (.node gPool1p28_pool28Part0300
    gPool1p28_pool28Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0317 : BasePool := (.node gPool1p28_pool28Part0285
    gPool1p28_pool28Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0318 : BasePool := (.leaf ⟨((2221, 1400,
    4072), (472, 4475, -1796), (-4280, 1220, 1915)), 3, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0319 : BasePool := (.leaf ⟨((-4027, -2060, 1736),
    (1460, 955, 4520), (-2264, 4280, -173)), 3, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0320 : BasePool := (.node gPool1p28_pool28Part0318
    gPool1p28_pool28Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0321 : BasePool := (.leaf ⟨((605, -3740, 3020),
    (-3988, 1309, 2420), (-2684, -2788, -2915)), 3, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0322 : BasePool := (.leaf ⟨((5, -3740, 3080), (4708,
    731, 880), (-1144, 2992, 3635)), 3, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0323 : BasePool := (.node gPool1p28_pool28Part0321
    gPool1p28_pool28Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0324 : BasePool := (.node gPool1p28_pool28Part0320
    gPool1p28_pool28Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0325 : BasePool := (.leaf ⟨((-2651, 668, 4000),
    (3740, -1445, 2720), (1568, 4576, 275)), 3, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0326 : BasePool := (.leaf ⟨((4195, -1060, -2180), (812,
    -3491, 3260), (-2284, -3188, -2845)), 3, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0327 : BasePool := (.node gPool1p28_pool28Part0325
    gPool1p28_pool28Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0328 : BasePool := (.leaf ⟨((-2995, -2240, 3080),
    (-3808, 1819, -2380), (-56, -3892, -2885)), 3, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0329 : BasePool := (.leaf ⟨((3365, 3280, -1180), (112,
    -1741, -4520), (-3484, 3112, -1285)), 3, 4, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0330 : BasePool := (.node gPool1p28_pool28Part0328
    gPool1p28_pool28Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0331 : BasePool := (.node gPool1p28_pool28Part0327
    gPool1p28_pool28Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0332 : BasePool := (.node gPool1p28_pool28Part0324
    gPool1p28_pool28Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0333 : BasePool := (.leaf ⟨((-389,
    2552, -4100), (3160, 3245, 1720), (3652, -2536, -1925)), 3, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0334 : BasePool := (.leaf ⟨((1627, 464,
    4540), (-1136, -4627, 880), (4420, -1360, -1445)), 3, 4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0335 : BasePool := (.node gPool1p28_pool28Part0333
    gPool1p28_pool28Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0336 : BasePool := (.leaf ⟨((-403,
    2704, -4000), (-4496, 1253, 1300), (1760, 3820, 2405)), 3, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0337 : BasePool := (.leaf ⟨((-3043, 724,
    -3700), (476, -4643, -1300), (-3740, -1180, 2845)), 3, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0338 : BasePool := (.node gPool1p28_pool28Part0336
    gPool1p28_pool28Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0339 : BasePool := (.node gPool1p28_pool28Part0335
    gPool1p28_pool28Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0340 : BasePool := (.leaf ⟨((2245, 4280, 340), (-1960,
    1363,
    -4216), (-3820, 1816, 2363)), 3, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0341 : BasePool := (.leaf ⟨((2245,
    -3628, 2296), (3860, 571, -2872), (1880, 3160, 3155)), 3, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0342 : BasePool := (.node gPool1p28_pool28Part0340
    gPool1p28_pool28Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0343 : BasePool := (.leaf ⟨((-605,
    -172, 4804), (4540, 1571, 628), (-1580, 4580, -35)), 3, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0344 : BasePool := (.leaf ⟨((4165, 308,
    -2456), (2380, -1819, 3808), (-680, -4480, -1715)), 3, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0345 : BasePool := (.node gPool1p28_pool28Part0343
    gPool1p28_pool28Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0346 : BasePool := (.node gPool1p28_pool28Part0342
    gPool1p28_pool28Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0347 : BasePool := (.node gPool1p28_pool28Part0339
    gPool1p28_pool28Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0348 : BasePool := (.node gPool1p28_pool28Part0332
    gPool1p28_pool28Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0349 : BasePool := (.leaf ⟨((-1955, -1012, -4316), (3740,
    -2909, -1012), (-2380, -3740, 1955)), 3, 5, 17,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0350 : BasePool := (.leaf ⟨((2405, -884, 4112), (2420,
    4165,
    -520), (-3440, 2312, 2509)), 3, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0351 : BasePool := (.node gPool1p28_pool28Part0349
    gPool1p28_pool28Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0352 : BasePool := (.leaf ⟨((-355, -4532, 1676), (1540,
    -1699, -4268), (4580, 220, 1565)), 3, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0353 : BasePool := (.leaf ⟨((-35, -1948, -4436), (1580,
    4189, -1852), (4580, -1460, 605)), 3, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0354 : BasePool := (.node gPool1p28_pool28Part0352
    gPool1p28_pool28Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0355 : BasePool := (.node gPool1p28_pool28Part0351
    gPool1p28_pool28Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0356 : BasePool := (.leaf ⟨((-605, 2684, 3988), (3020,
    -2915, 2420), (3740, 2788, -1309)), 3, 6,
    16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0357 : BasePool := (.leaf ⟨((3155, 3640, -520), (-2600,
    2693, 3076), (2600, -1724, 3707)), 3, 6, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0358 : BasePool := (.node gPool1p28_pool28Part0356
    gPool1p28_pool28Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0359 : BasePool := (.leaf ⟨((-1445, -1360, -4420), (4112,
    1741, -1880), (2116, -4312, 635)), 4, 1,
    8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0360 : BasePool := (.leaf ⟨((-2875, -3500, 1720), (-172,
    -2021, -4400), (3896, -2672, 1075)), 4, 1, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0361 : BasePool := (.node gPool1p28_pool28Part0359
    gPool1p28_pool28Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0362 : BasePool := (.node gPool1p28_pool28Part0358
    gPool1p28_pool28Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0363 : BasePool := (.node gPool1p28_pool28Part0355
    gPool1p28_pool28Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0364 : BasePool := (.leaf ⟨((2011, 3248, -2980), (2320,
    -3565, -2320), (-3748, -464,
    -3035)), 4, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0365 : BasePool := (.leaf ⟨((613, -460, 4784), (460,
    -4795,
    -520), (4784, 520, -563)), 4,
    2, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0366 : BasePool := (.node gPool1p28_pool28Part0364
    gPool1p28_pool28Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0367 : BasePool := (.leaf ⟨((4403, 1360, -1496), (1360,
    -4645, -220), (-1496, -220, -4603)),
    4, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0368 : BasePool := (.leaf ⟨((205, -3280, 3560), (3824,
    -2075, -2132), (2968, 2900, 2501)), 4, 3,
    12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0369 : BasePool := (.node gPool1p28_pool28Part0367
    gPool1p28_pool28Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0370 : BasePool := (.node gPool1p28_pool28Part0366
    gPool1p28_pool28Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0371 : BasePool := (.leaf ⟨((-1811, -4480, -352), (2048,
    -485, -4364), (4000, -1780,
    2075)), 4, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0372 : BasePool := (.leaf ⟨((-667, -2240, -4244), (-640,
    -4205, 2320), (-4756, 880, 283)),
    4, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0373 : BasePool := (.node gPool1p28_pool28Part0371
    gPool1p28_pool28Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0374 : BasePool := (.leaf ⟨((-1309, 700, 4612), (-4012,
    2275, -1484), (-2380, -4220, -35)),
    4, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0375 : BasePool := (.leaf ⟨((221, -4100, 2572), (-1972,
    2275, 3796), (-4420, -1220, -1565)), 4, 3,
    18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0376 : BasePool := (.node gPool1p28_pool28Part0374
    gPool1p28_pool28Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0377 : BasePool := (.node gPool1p28_pool28Part0373
    gPool1p28_pool28Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0378 : BasePool := (.node gPool1p28_pool28Part0370
    gPool1p28_pool28Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0379 : BasePool := (.node gPool1p28_pool28Part0363
    gPool1p28_pool28Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0380 : BasePool := (.node gPool1p28_pool28Part0348
    gPool1p28_pool28Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0381 : BasePool := (.node gPool1p28_pool28Part0317
    gPool1p28_pool28Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0382 : BasePool := (.leaf ⟨((-3043, -476, -3740), (-3476,
    -1507, 3020), (-1460, 4580, 605)), 4, 4, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0383 : BasePool := (.leaf ⟨((901, -1768, -4420), (-520,
    4435,
    -1880), (4732, 824, 635)), 4, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0384 : BasePool := (.node gPool1p28_pool28Part0382
    gPool1p28_pool28Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0385 : BasePool := (.leaf ⟨((4333, 1856, -1120), (1856,
    -1883,
    4060), (1120, -4060, -2395)), 4, 4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0386 : BasePool := (.leaf ⟨((2149, -3232, 2900), (-800,
    -3475,
    -3280), (4268, 976, -2075)), 4, 4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0387 : BasePool := (.node gPool1p28_pool28Part0385
    gPool1p28_pool28Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0388 : BasePool := (.node gPool1p28_pool28Part0384
    gPool1p28_pool28Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0389 : BasePool := (.leaf ⟨((4301, 2032, -920), (1360,
    -805, 4580), (1768, -4324, -1285)), 4, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0390 : BasePool := (.leaf ⟨((-221, -1972, -4420), (-4420,
    1885, -620), (1972, 4004, -1885)), 4, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0391 : BasePool := (.node gPool1p28_pool28Part0389
    gPool1p28_pool28Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0392 : BasePool := (.leaf ⟨((-3155, -3400, 1400), (1880,
    -3077, -3236), (3160, -1564, 3323)), 4, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0393 : BasePool := (.leaf ⟨((605, 4540, -1580), (-4660,
    163,
    -1316), (-1180, 1684, 4387)), 4, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0394 : BasePool := (.node gPool1p28_pool28Part0392
    gPool1p28_pool28Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0395 : BasePool := (.node gPool1p28_pool28Part0391
    gPool1p28_pool28Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0396 : BasePool := (.node gPool1p28_pool28Part0388
    gPool1p28_pool28Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0397 : BasePool := (.leaf ⟨((-2555, 2840,
    -2980), (-1720, -3923, -2264), (-3740, -136, 3077)), 4, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0398 : BasePool := (.leaf ⟨((205, -3280, 3560),
    (-3920, -2203, -1804), (2840, -2804, -2747)), 4, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0399 : BasePool := (.node gPool1p28_pool28Part0397
    gPool1p28_pool28Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0400 : BasePool := (.leaf ⟨((3355, 3440,
    620), (-1360, 493, 4624), (3220, -3376, 1307)), 4, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0401 : BasePool := (.leaf ⟨((-1915, -3848, 2236),
    (-520, 2611, 4048), (-4420, 1360, -1445)), 4, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0402 : BasePool := (.node gPool1p28_pool28Part0400
    gPool1p28_pool28Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0403 : BasePool := (.node gPool1p28_pool28Part0399
    gPool1p28_pool28Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0404 : BasePool := (.leaf ⟨((635,
    -1148, -4664), (2180, 4261, -752), (4280, -2000, 1075)), 4, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0405 : BasePool := (.leaf ⟨((-1955, -4396,
    572), (4420, -1885, 620), (-340, 772, 4771)), 4, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0406 : BasePool := (.node gPool1p28_pool28Part0404
    gPool1p28_pool28Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0407 : BasePool := (.leaf ⟨((-3155, 1400,
    -3400), (3160, 3323, -1564), (1880, -3236, -3077)), 4, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0408 : BasePool := (.leaf ⟨((-4315, -1052,
    1936), (-2020, 3589, -2552), (-880, -3080, -3635)), 4, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0409 : BasePool := (.node gPool1p28_pool28Part0407
    gPool1p28_pool28Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0410 : BasePool := (.node gPool1p28_pool28Part0406
    gPool1p28_pool28Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0411 : BasePool := (.node gPool1p28_pool28Part0403
    gPool1p28_pool28Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0412 : BasePool := (.node gPool1p28_pool28Part0396
    gPool1p28_pool28Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0413 : BasePool := (.leaf ⟨((3035, -992, -3644), (-2720,
    2669, -2992), (2620, 3920, 1115)), 4, 6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0414 : BasePool := (.leaf ⟨((-2075, 2132, 3824), (-2900,
    2501, -2968), (-3280, -3560, 205)), 4, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0415 : BasePool := (.node gPool1p28_pool28Part0413
    gPool1p28_pool28Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0416 : BasePool := (.leaf ⟨((2405, 3820, -1760), (1300,
    1253, 4496), (4000, -2704, -403)), 4, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0417 : BasePool := (.leaf ⟨((-3035, -3748, 464), (2980,
    -2011, 3248), (-2320, 2320, 3565)), 4, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0418 : BasePool := (.node gPool1p28_pool28Part0416
    gPool1p28_pool28Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0419 : BasePool := (.node gPool1p28_pool28Part0415
    gPool1p28_pool28Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0420 : BasePool := (.leaf ⟨((-1955, 3332, 2924), (-340,
    -3299, 3532), (4420, 1220, 1565)), 4, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0421 : BasePool := (.leaf ⟨((-2831, 1558, 3610), (3230,
    -1615, 3230), (2242, 4294, -95)), 1, 4, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0422 : BasePool := (.node gPool1p28_pool28Part0420
    gPool1p28_pool28Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0423 : BasePool := (.leaf ⟨((3663, 366, 3150), (-810,
    -4545,
    1470), (3066, -1638, -3375)), 0, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0424 : BasePool := (.leaf ⟨((2175, -738, -4266), (1530,
    -4335, 1530), (-4050, -2034, -1713)), 0, 6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0425 : BasePool := (.node gPool1p28_pool28Part0423
    gPool1p28_pool28Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0426 : BasePool := (.node gPool1p28_pool28Part0422
    gPool1p28_pool28Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0427 : BasePool := (.node gPool1p28_pool28Part0419
    gPool1p28_pool28Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0428 : BasePool := (.leaf ⟨((-3805, 2060, 2180), (2740,
    955,
    3880), (1220, 4280, -1915)), 1, 0, 12,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0429 : BasePool := (.leaf ⟨((-1377, 3714, -2790), (1530,
    -2385, -3930), (-4386, -1998, -495)), 0, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0430 : BasePool := (.node gPool1p28_pool28Part0428
    gPool1p28_pool28Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0431 : BasePool := (.leaf ⟨((-63, 1134, 4710), (4170,
    -2385,
    630), (2466, 4062, -945)), 0, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0432 : BasePool := (.leaf ⟨((-4095, -1146, 2322), (1890,
    1647, 4146), (-1770, 4410, -945)), 0, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0433 : BasePool := (.node gPool1p28_pool28Part0431
    gPool1p28_pool28Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0434 : BasePool := (.node gPool1p28_pool28Part0430
    gPool1p28_pool28Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0435 : BasePool := (.leaf ⟨((255, 1530, -4590), (-4770,
    849,
    18), (810, 4518, 1551)), 0, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0436 : BasePool := (.leaf ⟨((-1647, 4554, 150), (-3630,
    -1215, -2970), (-2754, -1122, 3825)), 0, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0437 : BasePool := (.node gPool1p28_pool28Part0435
    gPool1p28_pool28Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0438 : BasePool := (.leaf ⟨((3519, -2742, 1890), (-2142,
    -3969, -1770), (2550, 450, -4095)), 0, 4, 17,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0439 : BasePool := (.leaf ⟨((1459, 4000, -2312), (-4288,
    2075, 884), (1720, 1780, 4165)), 1, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0440 : BasePool := (.node gPool1p28_pool28Part0438
    gPool1p28_pool28Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0441 : BasePool := (.node gPool1p28_pool28Part0437
    gPool1p28_pool28Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0442 : BasePool := (.node gPool1p28_pool28Part0434
    gPool1p28_pool28Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0443 : BasePool := (.node gPool1p28_pool28Part0427
    gPool1p28_pool28Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0444 : BasePool := (.node gPool1p28_pool28Part0412
    gPool1p28_pool28Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0445 : BasePool := (.leaf ⟨((-4475, 700, 1720), (388,
    4741,
    -920), (-1816,
    -712, -4435)), 1, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0446 : BasePool := (.leaf ⟨((-3875, -44, 2908), (220,
    -4835,
    220), (2900, 308,
    3869)), 1, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0447 : BasePool := (.node gPool1p28_pool28Part0445
    gPool1p28_pool28Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0448 : BasePool := (.leaf ⟨((-1885, -2020, -3980), (2156,
    -4195, 1108), (-3908,
    -1340, 2531)), 2, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0449 : BasePool := (.leaf ⟨((-605, -1460, 4580), (1852,
    4189, 1580), (-4436, 1948,
    35)), 2, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0450 : BasePool := (.node gPool1p28_pool28Part0448
    gPool1p28_pool28Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0451 : BasePool := (.node gPool1p28_pool28Part0447
    gPool1p28_pool28Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0452 : BasePool := (.leaf ⟨((-3077, 136, 3740), (-2264,
    -3923, -1720), (2980,
    -2840, 2555)), 2, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0453 : BasePool := (.leaf ⟨((2363, -2284, -3560), (-2516,
    -4037, 920), (-3400, 1400,
    -3155)), 2, 4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0454 : BasePool := (.node gPool1p28_pool28Part0452
    gPool1p28_pool28Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0455 : BasePool := (.leaf ⟨((-355, -4828, 196), (-340,
    221,
    4828), (-4820, 340,
    -355)), 2, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0456 : BasePool := (.leaf ⟨((-1715, 3424, -2968), (4480,
    805, -1660), (-680, -3332, -3451)),
    2, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0457 : BasePool := (.node gPool1p28_pool28Part0455
    gPool1p28_pool28Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0458 : BasePool := (.node gPool1p28_pool28Part0454
    gPool1p28_pool28Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0459 : BasePool := (.node gPool1p28_pool28Part0451
    gPool1p28_pool28Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0460 : BasePool := (.leaf ⟨((-2275, 3092, 2956), (-4100,
    -2531, -508),
    (1220, -2740, 3805)), 2, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0461 : BasePool := (.leaf ⟨((-2915, 964, -3748), (-3820,
    35,
    2980), (620,
    4748, 739)), 2, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0462 : BasePool := (.node gPool1p28_pool28Part0460
    gPool1p28_pool28Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0463 : BasePool := (.leaf ⟨((-4435, 1544, 1192), (920,
    -955,
    4660), (1720,
    4492, 581)), 2, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0464 : BasePool := (.leaf ⟨((4165, -392, 2444), (-680,
    -4781, 392), (2380, -680,
    -4165)), 2, 5, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0465 : BasePool := (.node gPool1p28_pool28Part0463
    gPool1p28_pool28Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0466 : BasePool := (.node gPool1p28_pool28Part0462
    gPool1p28_pool28Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0467 : BasePool := (.leaf ⟨((2125, 136, 4352), (-4280,
    955,
    2060), (-800,
    -4748, 539)), 2, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0468 : BasePool := (.leaf ⟨((-2531, -1108, -3980), (1340,
    4195, -2020), (3908, -2156,
    -1885)), 3, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0469 : BasePool := (.node gPool1p28_pool28Part0467
    gPool1p28_pool28Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0470 : BasePool := (.leaf ⟨((2125, -4000, 1720), (4352,
    2011, -700), (-136, 1852,
    4475)), 3, 1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0471 : BasePool := (.leaf ⟨((1157, -3560, -3076), (-520,
    -3245, 3560), (-4676, -520,
    -1157)), 3, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0472 : BasePool := (.node gPool1p28_pool28Part0470
    gPool1p28_pool28Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0473 : BasePool := (.node gPool1p28_pool28Part0469
    gPool1p28_pool28Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0474 : BasePool := (.node gPool1p28_pool28Part0466
    gPool1p28_pool28Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0475 : BasePool := (.node gPool1p28_pool28Part0459
    gPool1p28_pool28Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0476 : BasePool := (.leaf ⟨((2125, -1720, 4000), (136,
    4475, 1852), (-4352, -700, 2011)), 3, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0477 : BasePool := (.leaf ⟨((2245, 2840, 3220), (4232,
    -851,
    -2200), (-724, 3832, -2875)), 3, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0478 : BasePool := (.node gPool1p28_pool28Part0476
    gPool1p28_pool28Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0479 : BasePool := (.leaf ⟨((925, 3500, 3220), (868,
    3101,
    -3620), (-4676, 1268, -35)), 3, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0480 : BasePool := (.leaf ⟨((-605, 4580, -1460), (3020,
    1507, 3476),
    (3740, -476, -3043)), 3, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0481 : BasePool := (.node gPool1p28_pool28Part0479
    gPool1p28_pool28Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0482 : BasePool := (.node gPool1p28_pool28Part0478
    gPool1p28_pool28Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0483 : BasePool := (.leaf ⟨((955, 1544, 4492), (920,
    4435,
    -1720), (-4660, 1192, 581)), 3, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0484 : BasePool := (.leaf ⟨((-4165, -884, 2312), (-1780,
    -2075,
    -4000), (1720, -4288, 1459)), 3, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0485 : BasePool := (.node gPool1p28_pool28Part0483
    gPool1p28_pool28Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0486 : BasePool := (.leaf ⟨((-2125, -1088, -4216),
    (-4000,
    2341, 1412), (1720, 4100, -1925)), 3, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0487 : BasePool := (.leaf ⟨((-179, 128, -4840), (4000,
    -2725,
    -220), (-2728, -4004, -5)), 4, 1, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0488 : BasePool := (.node gPool1p28_pool28Part0486
    gPool1p28_pool28Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0489 : BasePool := (.node gPool1p28_pool28Part0485
    gPool1p28_pool28Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0490 : BasePool := (.node gPool1p28_pool28Part0482
    gPool1p28_pool28Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0491 : BasePool := (.leaf ⟨((2629, -1972,
    3560), (-2420, -4165, -520), (3272, -1496, -3245)), 4, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0492 : BasePool := (.leaf ⟨((-3859, -1088,
    -2720), (-2240, 3995, 1580), (1888, 2516, -3685)), 4, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0493 : BasePool := (.node gPool1p28_pool28Part0491
    gPool1p28_pool28Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0494 : BasePool := (.leaf ⟨((-947, 3896,
    2720), (2296, -2053, 3740), (4160, 2020, -1445)), 4, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0495 : BasePool := (.leaf ⟨((-635, 1880, -4420),
    (-4312, 1741, 1360), (2116, 4112, 1445)), 4, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0496 : BasePool := (.node gPool1p28_pool28Part0494
    gPool1p28_pool28Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0497 : BasePool := (.node gPool1p28_pool28Part0493
    gPool1p28_pool28Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0498 : BasePool := (.leaf ⟨((-2915, 2420,
    3020), (-2788, 1309, -3740), (-2684, -3988, 605)), 4, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0499 : BasePool := (.leaf ⟨((-2125, -800,
    -4280), (-1088, 4709, -340), (4216, 812, -2245)), 4, 4, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0500 : BasePool := (.node gPool1p28_pool28Part0498
    gPool1p28_pool28Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0501 : BasePool := (.leaf ⟨((2845,
    -1300, -3700), (1180, 4643, -724), (3740, -476, 3043)), 4, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0502 : BasePool := (.leaf ⟨((-1503, -4554,
    -690), (690, 495, -4770), (4554, -1578, 495)), 0, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0503 : BasePool := (.node gPool1p28_pool28Part0501
    gPool1p28_pool28Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0504 : BasePool := (.node gPool1p28_pool28Part0500
    gPool1p28_pool28Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0505 : BasePool := (.node gPool1p28_pool28Part0497
    gPool1p28_pool28Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0506 : BasePool := (.node gPool1p28_pool28Part0490
    gPool1p28_pool28Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0507 : BasePool := (.node gPool1p28_pool28Part0475
    gPool1p28_pool28Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0508 : BasePool := (.node gPool1p28_pool28Part0444
    gPool1p28_pool28Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0509 : BasePool := (.node gPool1p28_pool28Part0381
    gPool1p28_pool28Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p28_pool28Part0510 : BasePool := (.node gPool1p28_pool28Part0254
    gPool1p28_pool28Part0509)

/-- Generated certificate root. -/
noncomputable def pool28 : BasePool := gPool1p28_pool28Part0510

theorem pool28_ok : poolValid 17 19 dirs17 dirs19 pool28 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
