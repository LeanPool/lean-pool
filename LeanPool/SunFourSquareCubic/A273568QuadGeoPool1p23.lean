/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p23 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool23` for the quad geo pool1p23 case. -/
noncomputable abbrev gPool1p23_pool23Part0000 : BasePool := (.leaf ⟨((1565, -4580, -220), (3628,
    1379, -2900), (2804, 772, 3875)), 3, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0001 : BasePool := (.leaf ⟨((-3749, -2032, -2300), (-80,
    -3565,
    3280), (-3068, 2576, 2725)), 3, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0002 : BasePool := (.node gPool1p23_pool23Part0000
    gPool1p23_pool23Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0003 : BasePool := (.leaf ⟨((-3995, -2560, -980), (-1088,
    -109, 4720), (-2516, 4112, -485)), 3, 1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0004 : BasePool := (.leaf ⟨((4165, 2420, 520), (1972,
    -2629,
    -3560), (-1496, 3272, -3245)), 3, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0005 : BasePool := (.node gPool1p23_pool23Part0003
    gPool1p23_pool23Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0006 : BasePool := (.node gPool1p23_pool23Part0002
    gPool1p23_pool23Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0007 : BasePool := (.leaf ⟨((4261, 2180, -752),
    (-1148, 635, -4664), (-2000, 4280, 1075)), 3, 2, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0008 : BasePool := (.leaf ⟨((-1477, 3640, -2836), (-3080,
    -2995, -2240), (-3436, 1120, 3227)), 3, 2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0009 : BasePool := (.node gPool1p23_pool23Part0007
    gPool1p23_pool23Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0010 : BasePool := (.leaf ⟨((2275, 1220, -4100),
    (-2956, 3805, -508), (3092, 2740, 2531)), 3, 2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0011 : BasePool := (.leaf ⟨((3043, 1460, -3476), (-3740,
    605, -3020), (-476, 4580, 1507)), 3, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0012 : BasePool := (.node gPool1p23_pool23Part0010
    gPool1p23_pool23Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0013 : BasePool := (.node gPool1p23_pool23Part0009
    gPool1p23_pool23Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0014 : BasePool := (.node gPool1p23_pool23Part0006
    gPool1p23_pool23Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0015 : BasePool := (.leaf ⟨((2747, -2840,
    2804), (3560, 205, -3280), (1804, 3920, 2203)), 3, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0016 : BasePool := (.leaf ⟨((1379, -4580, -772),
    (-3628, -1565, 2804), (-2900, -220, -3875)), 3, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0017 : BasePool := (.node gPool1p23_pool23Part0015
    gPool1p23_pool23Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0018 : BasePool := (.leaf ⟨((-667, 3700,
    3056), (2420, -2405, 3440), (4144, 2000, -1517)), 3, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0019 : BasePool := (.leaf ⟨((1925, -4220, 1400),
    (3836, 805, -2848), (2248, 2240, 3661)), 3, 3, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0020 : BasePool := (.node gPool1p23_pool23Part0018
    gPool1p23_pool23Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0021 : BasePool := (.node gPool1p23_pool23Part0017
    gPool1p23_pool23Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0022 : BasePool := (.leaf ⟨((3451, 3260,
    -968), (-68, 1445, 4624), (3400, -3280, 1075)), 3, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0023 : BasePool := (.leaf ⟨((-3859, -1088, 2720),
    (-2240, 3995, -1580), (-1888, -2516, -3685)), 3, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0024 : BasePool := (.node gPool1p23_pool23Part0022
    gPool1p23_pool23Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0025 : BasePool := (.leaf ⟨((901, -4168,
    -2300), (-3400, 1075, -3280), (3332, 2224, -2725)), 3, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0026 : BasePool := (.leaf ⟨((5, -3740, 3080),
    (220, 3077, 3736), (-4840, 136, 173)), 3, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0027 : BasePool := (.node gPool1p23_pool23Part0025
    gPool1p23_pool23Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0028 : BasePool := (.node gPool1p23_pool23Part0024
    gPool1p23_pool23Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0029 : BasePool := (.node gPool1p23_pool23Part0021
    gPool1p23_pool23Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0030 : BasePool := (.node gPool1p23_pool23Part0014
    gPool1p23_pool23Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0031 : BasePool := (.leaf ⟨((2725, 3068, -2576), (2300,
    -3749, -2032), (-3280, -80, -3565)), 3, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0032 : BasePool := (.leaf ⟨((-485, -1552, 4564), (80,
    -4589,
    -1552), (4820, -80, 485)), 3, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0033 : BasePool := (.node gPool1p23_pool23Part0031
    gPool1p23_pool23Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0034 : BasePool := (.leaf ⟨((-1955, 3332, -2924), (-340,
    -3299, -3532), (-4420, -1220, 1565)), 3, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0035 : BasePool := (.leaf ⟨((1445, -4580, -640), (3740,
    763,
    2984), (-2720, -1384, 3763)), 3, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0036 : BasePool := (.node gPool1p23_pool23Part0034
    gPool1p23_pool23Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0037 : BasePool := (.node gPool1p23_pool23Part0033
    gPool1p23_pool23Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0038 : BasePool := (.leaf ⟨((-2875, -3896, -172), (1720,
    -1075, -4400), (3500, -2672, 2021)), 3, 6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0039 : BasePool := (.leaf ⟨((-4165, -884, 2312), (-2420,
    2405, -3440), (-520, -4112, -2509)), 3, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0040 : BasePool := (.node gPool1p23_pool23Part0038
    gPool1p23_pool23Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0041 : BasePool := (.leaf ⟨((2915, 3748, -964), (-620,
    -739,
    -4748), (-3820, 2980, 35)), 3, 6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0042 : BasePool := (.leaf ⟨((-605, -4660, 1180), (4540,
    -163, 1684), (-1580, 1316, 4387)), 3, 6, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0043 : BasePool := (.node gPool1p23_pool23Part0041
    gPool1p23_pool23Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0044 : BasePool := (.node gPool1p23_pool23Part0040
    gPool1p23_pool23Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0045 : BasePool := (.node gPool1p23_pool23Part0037
    gPool1p23_pool23Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0046 : BasePool := (.leaf ⟨((2125, -3208, 2944), (3400,
    3269, 1108), (-2720, 1580, 3685)),
    3, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0047 : BasePool := (.leaf ⟨((-2945, 1330, 3610), (-3230,
    1615, -3230), (-2090, -4370, -95)), 1, 0,
    14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0048 : BasePool := (.node gPool1p23_pool23Part0046
    gPool1p23_pool23Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0049 : BasePool := (.leaf ⟨((-1955, 340, 4420), (-2380,
    3995, -1360), (-3740, -2720, -1445)), 1,
    0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0050 : BasePool := (.leaf ⟨((2363, -340, -4216), (-2516,
    -3995, -1088), (-3400, 2720, -2125)), 1, 2, 0,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0051 : BasePool := (.node gPool1p23_pool23Part0049
    gPool1p23_pool23Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0052 : BasePool := (.node gPool1p23_pool23Part0048
    gPool1p23_pool23Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0053 : BasePool := (.leaf ⟨((-4165, -2380, 680), (-1972,
    3995, 1904), (-1496, 1360, -4403)),
    1, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0054 : BasePool := (.leaf ⟨((-4165, 680, -2380), (1496,
    4403, -1360), (1972, -1904, -3995)), 1, 1,
    0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0055 : BasePool := (.node gPool1p23_pool23Part0053
    gPool1p23_pool23Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0056 : BasePool := (.leaf ⟨((-1445, 1360, 4420), (1360,
    -4301, 1768), (4420, 1768, 901)), 1, 6, 0,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0057 : BasePool := (.leaf ⟨((3995, 1904, -1972), (1360,
    -4403, -1496), (-2380, 680, -4165)), 1, 6, 0,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0058 : BasePool := (.node gPool1p23_pool23Part0056
    gPool1p23_pool23Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0059 : BasePool := (.node gPool1p23_pool23Part0055
    gPool1p23_pool23Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0060 : BasePool := (.node gPool1p23_pool23Part0052
    gPool1p23_pool23Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0061 : BasePool := (.node gPool1p23_pool23Part0045
    gPool1p23_pool23Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0062 : BasePool := (.node gPool1p23_pool23Part0030
    gPool1p23_pool23Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0063 : BasePool := (.leaf ⟨((2125, 3400, -2720), (-1720,
    -2125,
    -4000), (-4000, 2720, 275)), 1, 0, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0064 : BasePool := (.leaf ⟨((-355, -340, 4820), (2740,
    -3995, -80),
    (3980, 2720, 485)), 1, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0065 : BasePool := (.node gPool1p23_pool23Part0063
    gPool1p23_pool23Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0066 : BasePool := (.leaf ⟨((-2995, 1120, -3640), (1120,
    4685, 520),
    (3640, -520, -3155)), 3, 0, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0067 : BasePool := (.leaf ⟨((1955, 4060, -1780), (-3740,
    2555, 1720), (2380,
    680, 4165)), 3, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0068 : BasePool := (.node gPool1p23_pool23Part0066
    gPool1p23_pool23Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0069 : BasePool := (.node gPool1p23_pool23Part0065
    gPool1p23_pool23Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0070 : BasePool := (.leaf ⟨((-495, 690, 4770), (-4554,
    1503,
    -690),
    (-1578, -4554, 495)), 0, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0071 : BasePool := (.leaf ⟨((-1983, -306, 4410), (-2070,
    4335, -630), (-3906,
    -2142, -1905)), 0, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0072 : BasePool := (.node gPool1p23_pool23Part0070
    gPool1p23_pool23Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0073 : BasePool := (.leaf ⟨((-3245, -3560, 520), (-3160,
    3155, 1880),
    (-1720, 920, -4435)), 1, 0, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0074 : BasePool := (.leaf ⟨((-3805, 1220, -2740), (-2180,
    1915, 3880), (2060,
    4280, -955)), 1, 0, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0075 : BasePool := (.node gPool1p23_pool23Part0073
    gPool1p23_pool23Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0076 : BasePool := (.node gPool1p23_pool23Part0072
    gPool1p23_pool23Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0077 : BasePool := (.node gPool1p23_pool23Part0069
    gPool1p23_pool23Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0078 : BasePool := (.leaf ⟨((3633, 594, -3150), (2970,
    -2415, 2970), (-1206, -4158, -2175)), 0, 1, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0079 : BasePool := (.leaf ⟨((3969, -1770, -2142), (-450,
    -4095, 2550), (-2742, -1890, -3519)), 0, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0080 : BasePool := (.node gPool1p23_pool23Part0078
    gPool1p23_pool23Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0081 : BasePool := (.leaf ⟨((-4061, -1148, 2380),
    (-2380, 3485, -2380), (-1148, -3164, -3485)), 1, 1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0082 : BasePool := (.leaf ⟨((-1939, 4160, -1552),
    (-4352, -1445, 1564), (880, 2020, 4315)), 1, 2, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0083 : BasePool := (.node gPool1p23_pool23Part0081
    gPool1p23_pool23Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0084 : BasePool := (.node gPool1p23_pool23Part0080
    gPool1p23_pool23Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0085 : BasePool := (.leaf ⟨((-1379, -2900,
    3628), (772, -3875, -2804), (4580, -220, 1565)), 1, 2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0086 : BasePool := (.leaf ⟨((901, -68, -4760),
    (4540, -1445, 880), (-1432, -4624, -205)), 1, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0087 : BasePool := (.node gPool1p23_pool23Part0085
    gPool1p23_pool23Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0088 : BasePool := (.leaf ⟨((-2509, 2312, 3440),
    (-520, -4165, 2420), (4112, 884, 2405)), 1, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0089 : BasePool := (.leaf ⟨((2885, -2380, 3080), (-3892,
    -1819, 2240), (56, -3808, -2995)), 1, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0090 : BasePool := (.node gPool1p23_pool23Part0088
    gPool1p23_pool23Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0091 : BasePool := (.node gPool1p23_pool23Part0087
    gPool1p23_pool23Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0092 : BasePool := (.node gPool1p23_pool23Part0084
    gPool1p23_pool23Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0093 : BasePool := (.node gPool1p23_pool23Part0077
    gPool1p23_pool23Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0094 : BasePool := (.leaf ⟨((-4627, 1136, -880), (-464,
    1627, 4540), (1360, 4420, -1445)), 1, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0095 : BasePool := (.leaf ⟨((2725, 3808, -1244), (4000,
    -2669, 592), (-220, -1360, -4645)), 1, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0096 : BasePool := (.node gPool1p23_pool23Part0094
    gPool1p23_pool23Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0097 : BasePool := (.leaf ⟨((2395, 4060, -1120), (-2212,
    2309, 3640), (3584, -1288, 2995)), 2, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0098 : BasePool := (.leaf ⟨((1531, -392, 4580), (-3560,
    -3155, 920), (2908, -3656, -1285)), 2, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0099 : BasePool := (.node gPool1p23_pool23Part0097
    gPool1p23_pool23Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0100 : BasePool := (.node gPool1p23_pool23Part0096
    gPool1p23_pool23Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0101 : BasePool := (.leaf ⟨((581, -1720, 4492), (-1192,
    -4435, -1544), (4660, -920, -955)), 2, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0102 : BasePool := (.leaf ⟨((595, -4760, 680), (-4600,
    -763,
    -1316), (1400, -484, -4613)), 2, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0103 : BasePool := (.node gPool1p23_pool23Part0101
    gPool1p23_pool23Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0104 : BasePool := (.leaf ⟨((-1627, -1136, -4420), (-464,
    -4627, 1360), (-4540, 880, 1445)), 3, 1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0105 : BasePool := (.leaf ⟨((251, 868, 4760), (4060,
    2555,
    -680), (-2632, 4024, -595)), 3, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0106 : BasePool := (.node gPool1p23_pool23Part0104
    gPool1p23_pool23Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0107 : BasePool := (.node gPool1p23_pool23Part0103
    gPool1p23_pool23Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0108 : BasePool := (.node gPool1p23_pool23Part0100
    gPool1p23_pool23Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0109 : BasePool := (.leaf ⟨((-2333, -3244, 2740), (1244,
    2467, 3980), (-4060, 2620, -355)), 3, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0110 : BasePool := (.leaf ⟨((-275, 2720, 4000), (224,
    -3995,
    2732), (4832, 340, 101)), 3, 2, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0111 : BasePool := (.node gPool1p23_pool23Part0109
    gPool1p23_pool23Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0112 : BasePool := (.leaf ⟨((-3299, 1220, -3332), (3532,
    1565, -2924), (340, -4420, -1955)), 3, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0113 : BasePool := (.leaf ⟨((1445, 880, -4540), (-4624,
    205,
    -1432), (-68, 4760, 901)), 3, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0114 : BasePool := (.node gPool1p23_pool23Part0112
    gPool1p23_pool23Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0115 : BasePool := (.node gPool1p23_pool23Part0111
    gPool1p23_pool23Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0116 : BasePool := (.leaf ⟨((-2275, 1972, -3796), (4100,
    -221, -2572), (-1220, -4420, -1565)), 3, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0117 : BasePool := (.leaf ⟨((-2555, 680, 4060), (1960,
    4403,
    496), (-3620, 1904, -2597)), 3, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0118 : BasePool := (.node gPool1p23_pool23Part0116
    gPool1p23_pool23Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0119 : BasePool := (.leaf ⟨((-1285, 1768, -4324), (-920,
    4301, 2032), (4580, 1360, -805)), 3, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0120 : BasePool := (.leaf ⟨((-945, 1230, 4590), (-3390,
    3105, -1530), (-3330, -3510, 255)), 0, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0121 : BasePool := (.node gPool1p23_pool23Part0119
    gPool1p23_pool23Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0122 : BasePool := (.node gPool1p23_pool23Part0118
    gPool1p23_pool23Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0123 : BasePool := (.node gPool1p23_pool23Part0115
    gPool1p23_pool23Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0124 : BasePool := (.node gPool1p23_pool23Part0108
    gPool1p23_pool23Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0125 : BasePool := (.node gPool1p23_pool23Part0093
    gPool1p23_pool23Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0126 : BasePool := (.node gPool1p23_pool23Part0062
    gPool1p23_pool23Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0127 : BasePool := (.leaf ⟨((-95, 3610, -3230), (-2242,
    2831, 3230), (4294,
    1558, 1615)), 1, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0128 : BasePool := (.leaf ⟨((-3995, -1088, -2516), (2720,
    -2125, -3400), (-340, -4216,
    2363)), 1, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0129 : BasePool := (.node gPool1p23_pool23Part0127
    gPool1p23_pool23Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0130 : BasePool := (.leaf ⟨((3825, 150, -2970), (2550,
    -2655, 3150), (-1530, -4050,
    -2175)), 0, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0131 : BasePool := (.leaf ⟨((-2831, -3610, 1558), (-2242,
    -95, -4294), (3230, -3230,
    -1615)), 3, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0132 : BasePool := (.node gPool1p23_pool23Part0130
    gPool1p23_pool23Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0133 : BasePool := (.node gPool1p23_pool23Part0129
    gPool1p23_pool23Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0134 : BasePool := (.leaf ⟨((275, -4000, 2720), (-2720,
    2125, 3400),
    (-4000, -1720, -2125)), 1, 0, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0135 : BasePool := (.leaf ⟨((3903, -810, 2754), (-2754,
    255,
    3978), (-810,
    -4770, -255)), 0, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0136 : BasePool := (.node gPool1p23_pool23Part0134
    gPool1p23_pool23Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0137 : BasePool := (.leaf ⟨((2385, -1530, -3930), (-3714,
    1377, -2790),
    (1998, 4386, -495)), 0, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0138 : BasePool := (.leaf ⟨((3105, 810, -3630), (3714,
    -927,
    2970), (-198,
    -4686, -1215)), 0, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0139 : BasePool := (.node gPool1p23_pool23Part0137
    gPool1p23_pool23Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0140 : BasePool := (.node gPool1p23_pool23Part0136
    gPool1p23_pool23Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0141 : BasePool := (.node gPool1p23_pool23Part0133
    gPool1p23_pool23Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0142 : BasePool := (.leaf ⟨((1915, 520, 4420), (-3848,
    2611, 1360), (-2236, -4048, 1445)), 1, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0143 : BasePool := (.leaf ⟨((-901, 3332, -3400), (2180,
    3365,
    2720), (4232, -1024, -2125)), 1, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0144 : BasePool := (.node gPool1p23_pool23Part0142
    gPool1p23_pool23Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0145 : BasePool := (.leaf ⟨((3245, -520, 3560), (1496,
    -4165,
    -1972), (3272, 2420, -2629)), 1, 2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0146 : BasePool := (.leaf ⟨((3245, 1496, 3272), (-520,
    -4165, 2420),
    (3560, -1972, -2629)), 1, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0147 : BasePool := (.node gPool1p23_pool23Part0145
    gPool1p23_pool23Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0148 : BasePool := (.node gPool1p23_pool23Part0144
    gPool1p23_pool23Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0149 : BasePool := (.leaf ⟨((2851, -668, 3860), (2060,
    -3805,
    -2180), (3332, 2924, -1955)), 2, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0150 : BasePool := (.leaf ⟨((-901, 68, 4760), (3332,
    -3451,
    680),
    (3400, 3400, 595)), 1, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0151 : BasePool := (.node gPool1p23_pool23Part0149
    gPool1p23_pool23Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0152 : BasePool := (.leaf ⟨((1521, 2310, 3978), (-450,
    -4095, 2550),
    (4578, -1170, -1071)), 0, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0153 : BasePool := (.leaf ⟨((4095, -2310, -1170), (1770,
    4095, -1890),
    (1890, 1170, 4305)), 0, 0, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0154 : BasePool := (.node gPool1p23_pool23Part0152
    gPool1p23_pool23Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0155 : BasePool := (.node gPool1p23_pool23Part0151
    gPool1p23_pool23Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0156 : BasePool := (.node gPool1p23_pool23Part0148
    gPool1p23_pool23Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0157 : BasePool := (.node gPool1p23_pool23Part0141
    gPool1p23_pool23Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0158 : BasePool := (.leaf ⟨((4645, -1340,
    -320), (-1060, -4195, 2180), (-880, -2020, -4315)), 1, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0159 : BasePool := (.leaf ⟨((-595, -3400, 3400),
    (4600, 595, 1400), (-1400, 3400, 3155)), 2, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0160 : BasePool := (.node gPool1p23_pool23Part0158
    gPool1p23_pool23Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0161 : BasePool := (.leaf ⟨((-4795, -680, 140),
    (520, -4165, -2420), (460, -2380, 4195)), 3, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0162 : BasePool := (.leaf ⟨((-4767, -306, 810), (-630,
    4335, -2070), (-594, -2142, -4305)), 0, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0163 : BasePool := (.node gPool1p23_pool23Part0161
    gPool1p23_pool23Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0164 : BasePool := (.node gPool1p23_pool23Part0160
    gPool1p23_pool23Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0165 : BasePool := (.leaf ⟨((3519, -2550,
    -2142), (1890, 4095, -1770), (2742, 450, 3969)), 0, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0166 : BasePool := (.leaf ⟨((1473, 486, -4590),
    (-4050, -2175, -1530), (-2214, 4302, -255)), 0, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0167 : BasePool := (.node gPool1p23_pool23Part0165
    gPool1p23_pool23Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0168 : BasePool := (.leaf ⟨((3995, 1088,
    2516), (-2240, 3859, 1888), (-1580, -2720, 3685)), 1, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0169 : BasePool := (.leaf ⟨((2629, -2420, 3272),
    (1972, 4165, 1496), (-3560, 520, 3245)), 2, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0170 : BasePool := (.node gPool1p23_pool23Part0168
    gPool1p23_pool23Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0171 : BasePool := (.node gPool1p23_pool23Part0167
    gPool1p23_pool23Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0172 : BasePool := (.node gPool1p23_pool23Part0164
    gPool1p23_pool23Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0173 : BasePool := (.leaf ⟨((4403,
    1360, 1496), (1360, -4645, 220), (1496, 220, -4603)), 3, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0174 : BasePool := (.leaf ⟨((95, -418,
    -4826), (2090, -4351, 418), (-4370, -2090, 95)), 2, 6, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0175 : BasePool := (.node gPool1p23_pool23Part0173
    gPool1p23_pool23Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0176 : BasePool := (.leaf ⟨((1615, -1330,
    -4370), (646, 4655, -1178), (4522, -190, 1729)), 3, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0177 : BasePool := (.leaf ⟨((-355, -1540, 4580),
    (4060, 2395, 1120), (-2620, 3920, 1115)), 1, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0178 : BasePool := (.node gPool1p23_pool23Part0176
    gPool1p23_pool23Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0179 : BasePool := (.node gPool1p23_pool23Part0175
    gPool1p23_pool23Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0180 : BasePool := (.leaf ⟨((955, 2740,
    -3880), (2060, -3805, -2180), (-4280, -1220, -1915)), 2, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0181 : BasePool := (.leaf ⟨((-849, -18,
    -4770), (-4518, -1551, 810), (-1530, 4590, 255)), 0, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0182 : BasePool := (.node gPool1p23_pool23Part0180
    gPool1p23_pool23Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0183 : BasePool := (.leaf ⟨((109, -1088,
    -4720), (-2560, 3995, -980), (4112, 2516, -485)), 2, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0184 : BasePool := (.leaf ⟨((3105, 1530, 3390),
    (-1122, -3825, 2754), (3546, -2550, -2097)), 0, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0185 : BasePool := (.node gPool1p23_pool23Part0183
    gPool1p23_pool23Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0186 : BasePool := (.node gPool1p23_pool23Part0182
    gPool1p23_pool23Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0187 : BasePool := (.node gPool1p23_pool23Part0179
    gPool1p23_pool23Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0188 : BasePool := (.node gPool1p23_pool23Part0172
    gPool1p23_pool23Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0189 : BasePool := (.node gPool1p23_pool23Part0157
    gPool1p23_pool23Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0190 : BasePool := (.leaf ⟨((4335, -1530, 1530), (-1278,
    -4575, -954), (1746, 450, -4497)), 0, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0191 : BasePool := (.leaf ⟨((81, 2658, -4050), (4842, 81,
    150), (150, -4050, -2655)), 0, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0192 : BasePool := (.node gPool1p23_pool23Part0190
    gPool1p23_pool23Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0193 : BasePool := (.leaf ⟨((-3231, 3390, 1242), (2070,
    3105, -3090), (-2958, -1530, -3519)), 0, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0194 : BasePool := (.leaf ⟨((447, -3150, -3654), (3654,
    -2175, 2322), (-3150, -2970, 2175)), 0, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0195 : BasePool := (.node gPool1p23_pool23Part0193
    gPool1p23_pool23Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0196 : BasePool := (.node gPool1p23_pool23Part0192
    gPool1p23_pool23Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0197 : BasePool := (.leaf ⟨((2079, 4230, -1122), (-1470,
    -495, -4590), (-4122, 2310, 1071)), 0, 3,
    1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0198 : BasePool := (.leaf ⟨((1905, -2142, -3906), (-630,
    -4335, 2070), (-4410, -306, -1983)), 0, 5, 3,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0199 : BasePool := (.node gPool1p23_pool23Part0197
    gPool1p23_pool23Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0200 : BasePool := (.leaf ⟨((-2655, -3738, 1566), (3330,
    -945, 3390), (-2310, 2934, 3087)), 0, 5, 8,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0201 : BasePool := (.leaf ⟨((2175, 2322, 3654), (2970,
    2175,
    -3150), (-3150, 3654, -447)), 0, 6, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0202 : BasePool := (.node gPool1p23_pool23Part0200
    gPool1p23_pool23Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0203 : BasePool := (.node gPool1p23_pool23Part0199
    gPool1p23_pool23Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0204 : BasePool := (.node gPool1p23_pool23Part0196
    gPool1p23_pool23Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0205 : BasePool := (.leaf ⟨((3661, 2248, -2240), (1400,
    1925, 4220), (2848, -3836, 805)), 1,
    1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0206 : BasePool := (.leaf ⟨((2597, -3904, 1220), (3904,
    2797, 640), (-1220, 640, 4645)), 1, 1, 15,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0207 : BasePool := (.node gPool1p23_pool23Part0205
    gPool1p23_pool23Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0208 : BasePool := (.leaf ⟨((1517, 2000, -4144), (3440,
    2405, 2420), (3056, -3700, -667)), 1, 2, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0209 : BasePool := (.leaf ⟨((-2461, -1852, 3740), (460,
    4195, 2380), (-4148, 1564, -1955)), 1, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0210 : BasePool := (.node gPool1p23_pool23Part0208
    gPool1p23_pool23Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0211 : BasePool := (.node gPool1p23_pool23Part0207
    gPool1p23_pool23Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0212 : BasePool := (.leaf ⟨((2509, -4112, 520), (3440,
    2405,
    2420), (-2312, -884, 4165)), 1, 4, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0213 : BasePool := (.leaf ⟨((3995, -2380, -1360), (-1460,
    187, -4616), (2320, 4216, -563)), 1, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0214 : BasePool := (.node gPool1p23_pool23Part0212
    gPool1p23_pool23Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0215 : BasePool := (.leaf ⟨((-1915, 3224, 3068), (520,
    -3155, 3640), (4420, 1768, 901)), 1, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0216 : BasePool := (.leaf ⟨((-1915, -2236, 3848), (4420,
    -1445, 1360), (520, 4048, 2611)), 1, 6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0217 : BasePool := (.node gPool1p23_pool23Part0215
    gPool1p23_pool23Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0218 : BasePool := (.node gPool1p23_pool23Part0214
    gPool1p23_pool23Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0219 : BasePool := (.node gPool1p23_pool23Part0211
    gPool1p23_pool23Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0220 : BasePool := (.node gPool1p23_pool23Part0204
    gPool1p23_pool23Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0221 : BasePool := (.leaf ⟨((3461, -2152, 2620), (-2840,
    205, 3920), (-1852, -4336,
    -1115)), 2, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0222 : BasePool := (.leaf ⟨((1445, -2020, -4160), (1564,
    4315, -1552), (4352, -880,
    1939)), 2, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0223 : BasePool := (.node gPool1p23_pool23Part0221
    gPool1p23_pool23Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0224 : BasePool := (.leaf ⟨((-4205, -2320, 640), (1904,
    -3995, -1972), (1472,
    -1460, 4379)), 3, 3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0225 : BasePool := (.leaf ⟨((-703, 646, -4750), (3154,
    -3553, -950), (-3610, -3230,
    95)), 3, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0226 : BasePool := (.node gPool1p23_pool23Part0224
    gPool1p23_pool23Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0227 : BasePool := (.node gPool1p23_pool23Part0223
    gPool1p23_pool23Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0228 : BasePool := (.leaf ⟨((3043, -2380, -2924), (-476,
    3485, -3332), (3740,
    2380, 1955)), 3, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0229 : BasePool := (.leaf ⟨((-4095, -282, 2574), (1170,
    4095, 2310), (-2310, 2574,
    -3393)), 0, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0230 : BasePool := (.node gPool1p23_pool23Part0228
    gPool1p23_pool23Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0231 : BasePool := (.leaf ⟨((-4335, -2034, 738), (-1530,
    1713, -4266), (1530,
    -4050, -2175)), 0, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0232 : BasePool := (.leaf ⟨((-595, 2632, -4024), (4760,
    -251, -868), (-680, -4060,
    -2555)), 3, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0233 : BasePool := (.node gPool1p23_pool23Part0231
    gPool1p23_pool23Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0234 : BasePool := (.node gPool1p23_pool23Part0230
    gPool1p23_pool23Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0235 : BasePool := (.node gPool1p23_pool23Part0227
    gPool1p23_pool23Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0236 : BasePool := (.leaf ⟨((845, 4760, -320), (1640,
    -595,
    -4520), (-4480, 680, -1715)), 2, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0237 : BasePool := (.leaf ⟨((485, 980, 4720), (-2516,
    -3995,
    1088),
    (4112, -2560, 109)), 2, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0238 : BasePool := (.node gPool1p23_pool23Part0236
    gPool1p23_pool23Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0239 : BasePool := (.leaf ⟨((2125, -3776, 2168), (-2720,
    -3035,
    -2620), (3400, -68, -3451)), 2, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0240 : BasePool := (.leaf ⟨((-1363, 4216, -1960), (-1816,
    -2363,
    -3820), (-4280, -340, 2245)), 3, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0241 : BasePool := (.node gPool1p23_pool23Part0239
    gPool1p23_pool23Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0242 : BasePool := (.node gPool1p23_pool23Part0238
    gPool1p23_pool23Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0243 : BasePool := (.leaf ⟨((2363, 1684, -3880),
    (2516, 3013, 2840), (3400, -3400, 595)), 3, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0244 : BasePool := (.leaf ⟨((-1915, 520, -4420), (3848,
    2611, -1360), (2236, -4048, -1445)), 3, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0245 : BasePool := (.node gPool1p23_pool23Part0243
    gPool1p23_pool23Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0246 : BasePool := (.leaf ⟨((1309, -4012, 2380),
    (-4220, 35, 2380), (-1988, -2716, -3485)), 3, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0247 : BasePool := (.leaf ⟨((-275, -224, 4832), (2720,
    3995, 340), (-4000, 2732, -101)), 2, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0248 : BasePool := (.node gPool1p23_pool23Part0246
    gPool1p23_pool23Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0249 : BasePool := (.node gPool1p23_pool23Part0245
    gPool1p23_pool23Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0250 : BasePool := (.node gPool1p23_pool23Part0242
    gPool1p23_pool23Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0251 : BasePool := (.node gPool1p23_pool23Part0235
    gPool1p23_pool23Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0252 : BasePool := (.node gPool1p23_pool23Part0220
    gPool1p23_pool23Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0253 : BasePool := (.node gPool1p23_pool23Part0189
    gPool1p23_pool23Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0254 : BasePool := (.node gPool1p23_pool23Part0126
    gPool1p23_pool23Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0255 : BasePool := (.leaf ⟨((-3035, 2320, 2980), (-2720,
    -3995, 340), (2620, -1460, 3805)), 1, 0,
    12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0256 : BasePool := (.leaf ⟨((-4575, 1530, -450), (-1278,
    -4335, -1746), (-954, -1530, 4497)), 0, 3, 3,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0257 : BasePool := (.node gPool1p23_pool23Part0255
    gPool1p23_pool23Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0258 : BasePool := (.leaf ⟨((-2655, -3930, 990), (-1278,
    1935, 4254), (-3846, 2070, -2097)), 0, 3,
    11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0259 : BasePool := (.leaf ⟨((1565, -4420, -1220), (4580,
    1445, 640), (-220, -1360, 4645)), 2, 0, 3,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0260 : BasePool := (.node gPool1p23_pool23Part0258
    gPool1p23_pool23Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0261 : BasePool := (.node gPool1p23_pool23Part0257
    gPool1p23_pool23Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0262 : BasePool := (.leaf ⟨((-3565, -3280, -80), (-80,
    205,
    -4840), (3280, -3560, -205)), 2,
    0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0263 : BasePool := (.leaf ⟨((205, -3920, 2840), (-880,
    2765,
    3880), (-4760, -680, -595)), 2, 0, 15,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0264 : BasePool := (.node gPool1p23_pool23Part0262
    gPool1p23_pool23Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0265 : BasePool := (.leaf ⟨((-1935, -4170, 1530), (702,
    -1935, -4386), (4386, -1530, 1377)), 0, 3,
    4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0266 : BasePool := (.leaf ⟨((801, -2718, 3930), (282,
    -3951,
    -2790), (4770, 690, -495)), 0, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0267 : BasePool := (.node gPool1p23_pool23Part0265
    gPool1p23_pool23Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0268 : BasePool := (.node gPool1p23_pool23Part0264
    gPool1p23_pool23Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0269 : BasePool := (.node gPool1p23_pool23Part0261
    gPool1p23_pool23Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0270 : BasePool := (.leaf ⟨((-4165, 680, -2380), (2248,
    2989, -3080), (1036, -3752, -2885)),
    1, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0271 : BasePool := (.leaf ⟨((4531, -992, -1400), (-640,
    -4645, 1220), (-1592, -956, -4475)), 1, 1,
    8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0272 : BasePool := (.node gPool1p23_pool23Part0270
    gPool1p23_pool23Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0273 : BasePool := (.leaf ⟨((-179, 2728, 4000), (4840,
    -5,
    220), (128, 4004, -2725)), 1, 1, 12,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0274 : BasePool := (.leaf ⟨((955, 2740, 3880), (-2188,
    -3259, 2840), (4216, -2312, 595)), 1, 1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0275 : BasePool := (.node gPool1p23_pool23Part0273
    gPool1p23_pool23Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0276 : BasePool := (.node gPool1p23_pool23Part0272
    gPool1p23_pool23Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0277 : BasePool := (.leaf ⟨((-1699, 4268, -1540), (220,
    -1565, -4580), (-4532, -1676, 355)), 1, 1,
    12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0278 : BasePool := (.leaf ⟨((1531, -4580, -392), (-2908,
    -1285, 3656), (-3560, -920, -3155)), 1, 2, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0279 : BasePool := (.node gPool1p23_pool23Part0277
    gPool1p23_pool23Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0280 : BasePool := (.leaf ⟨((-1619, -4280, -1592), (2408,
    635, -4156), (3880, -2180, 1915)), 1, 2,
    14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0281 : BasePool := (.leaf ⟨((-3995, 980, 2560), (2516,
    -485,
    4112), (1088, 4720, -109)), 3, 3, 18,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0282 : BasePool := (.node gPool1p23_pool23Part0280
    gPool1p23_pool23Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0283 : BasePool := (.node gPool1p23_pool23Part0279
    gPool1p23_pool23Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0284 : BasePool := (.node gPool1p23_pool23Part0276
    gPool1p23_pool23Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0285 : BasePool := (.node gPool1p23_pool23Part0269
    gPool1p23_pool23Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0286 : BasePool := (.leaf ⟨((-1955, -4060, 1780), (-4148,
    989, -2300), (1564,
    -2452, -3875)), 3, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0287 : BasePool := (.leaf ⟨((-2669, 1360, 3808), (-1360,
    3995, -2380), (-3808,
    -2380, -1819)), 1, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0288 : BasePool := (.node gPool1p23_pool23Part0286
    gPool1p23_pool23Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0289 : BasePool := (.leaf ⟨((-255, -1530, 4590), (810,
    -4545, -1470),
    (4770, 690, 495)), 0, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0290 : BasePool := (.leaf ⟨((2145, -3330, 2790), (3978,
    255,
    -2754), (1746,
    3510, 2847)), 0, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0291 : BasePool := (.node gPool1p23_pool23Part0289
    gPool1p23_pool23Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0292 : BasePool := (.node gPool1p23_pool23Part0288
    gPool1p23_pool23Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0293 : BasePool := (.leaf ⟨((-3105, 1230, 3510), (-810,
    4239, -2202),
    (-3630, -1998, -2511)), 0, 6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0294 : BasePool := (.leaf ⟨((2765, 880, -3880), (-1808,
    -3931, -2180),
    (-3544, 2692, -1915)), 3, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0295 : BasePool := (.node gPool1p23_pool23Part0293
    gPool1p23_pool23Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0296 : BasePool := (.leaf ⟨((1445, 2720, 3740), (-1360,
    3995,
    -2380), (-4420, -340, 1955)), 1, 0, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0297 : BasePool := (.leaf ⟨((3485, 2380, -2380), (-3220,
    3355,
    -1360), (980, 2560, 3995)), 3, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0298 : BasePool := (.node gPool1p23_pool23Part0296
    gPool1p23_pool23Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0299 : BasePool := (.node gPool1p23_pool23Part0295
    gPool1p23_pool23Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0300 : BasePool := (.node gPool1p23_pool23Part0292
    gPool1p23_pool23Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0301 : BasePool := (.leaf ⟨((945, 4710, 630),
    (2466, 63, -4170), (-4062, 1134, -2385)), 0, 1, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0302 : BasePool := (.leaf ⟨((-2245, -3220, -2840), (724,
    2875, -3832), (4232, -2200, -851)), 2, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0303 : BasePool := (.node gPool1p23_pool23Part0301
    gPool1p23_pool23Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0304 : BasePool := (.leaf ⟨((1565, -1220, -4420),
    (-3796, 2275, -1972), (2572, 4100, -221)), 3, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0305 : BasePool := (.leaf ⟨((-635, 4280, -2180), (-1880,
    -2245, -3860), (-4420, 340, 1955)), 3, 0, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0306 : BasePool := (.node gPool1p23_pool23Part0304
    gPool1p23_pool23Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0307 : BasePool := (.node gPool1p23_pool23Part0303
    gPool1p23_pool23Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0308 : BasePool := (.leaf ⟨((1445, 4420,
    -1360), (-68, 1445, 4624), (4624, -1360, 493)), 3, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0309 : BasePool := (.leaf ⟨((-4165, 1496, 1972),
    (680, 4403, -1904), (-2380, -1360, -3995)), 2, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0310 : BasePool := (.node gPool1p23_pool23Part0308
    gPool1p23_pool23Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0311 : BasePool := (.leaf ⟨((-3379, -40, 3472),
    (-472, 4805, -404), (-3440, -620, -3355)), 2, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0312 : BasePool := (.leaf ⟨((-2125, -3400, 2720),
    (4216, -2363, 340), (1088, 2516, 3995)), 1, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0313 : BasePool := (.node gPool1p23_pool23Part0311
    gPool1p23_pool23Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0314 : BasePool := (.node gPool1p23_pool23Part0310
    gPool1p23_pool23Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0315 : BasePool := (.node gPool1p23_pool23Part0307
    gPool1p23_pool23Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0316 : BasePool := (.node gPool1p23_pool23Part0300
    gPool1p23_pool23Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0317 : BasePool := (.node gPool1p23_pool23Part0285
    gPool1p23_pool23Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0318 : BasePool := (.leaf ⟨((3805, 2980, 340), (2620,
    -3035,
    -2720), (-1460, 2320, -3995)), 1, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0319 : BasePool := (.leaf ⟨((-1565, 220, -4580), (1220,
    -4645, -640), (-4420, -1360, 1445)), 1, 0, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0320 : BasePool := (.node gPool1p23_pool23Part0318
    gPool1p23_pool23Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0321 : BasePool := (.leaf ⟨((2555, -680, -4060), (1720,
    -4165, 1780), (-3740, -2380, -1955)), 3, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0322 : BasePool := (.leaf ⟨((4685, 520, -1120), (520,
    3155,
    3640), (1120, -3640, 2995)), 3, 0, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0323 : BasePool := (.node gPool1p23_pool23Part0321
    gPool1p23_pool23Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0324 : BasePool := (.node gPool1p23_pool23Part0320
    gPool1p23_pool23Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0325 : BasePool := (.leaf ⟨((-255, 1530, -4590), (3510,
    -3105, -1230), (-3330, -3390, -945)), 0, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0326 : BasePool := (.leaf ⟨((-4335, 1530, 1530), (2070,
    1935, 3930), (630, 4170, -2385)), 0, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0327 : BasePool := (.node gPool1p23_pool23Part0325
    gPool1p23_pool23Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0328 : BasePool := (.leaf ⟨((-1925, -4100, 1720), (4220,
    -2275, -700), (1400, 1220, 4475)), 1, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0329 : BasePool := (.leaf ⟨((2765, -880, -3880), (3920,
    -205, 2840), (-680, -4760, 595)), 1, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0330 : BasePool := (.node gPool1p23_pool23Part0328
    gPool1p23_pool23Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0331 : BasePool := (.node gPool1p23_pool23Part0327
    gPool1p23_pool23Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0332 : BasePool := (.node gPool1p23_pool23Part0324
    gPool1p23_pool23Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0333 : BasePool := (.leaf ⟨((4315, 320, -2180), (880,
    -4645,
    1060), (-2020, -1340, -4195)), 3, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0334 : BasePool := (.leaf ⟨((-2145, -1746, 3978), (-2790,
    -2847, -2754), (3330, -3510, 255)), 0, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0335 : BasePool := (.node gPool1p23_pool23Part0333
    gPool1p23_pool23Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0336 : BasePool := (.leaf ⟨((945, -630, 4710), (4410,
    1905,
    -630), (-1770, 4410, 945)), 0, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0337 : BasePool := (.leaf ⟨((-2725, -3280, 2300), (-4000,
    2075, -1780), (220, -2900, -3875)), 1, 0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0338 : BasePool := (.node gPool1p23_pool23Part0336
    gPool1p23_pool23Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0339 : BasePool := (.node gPool1p23_pool23Part0335
    gPool1p23_pool23Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0340 : BasePool := (.leaf ⟨((2995, -2240, 3080), (2240,
    4205, 880), (-3080, 880, 3635)), 2, 0, 15,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0341 : BasePool := (.leaf ⟨((-1955, 2380, 3740), (2380,
    -2885, 3080), (3740, 3080, -5)), 2, 0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0342 : BasePool := (.node gPool1p23_pool23Part0340
    gPool1p23_pool23Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0343 : BasePool := (.leaf ⟨((485, -980, -4720), (-1780,
    -4445, 740), (-4480, 1660, -805)), 3, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0344 : BasePool := (.leaf ⟨((-81, -150, 4842), (4050,
    2655,
    150), (-2658, 4050, 81)), 0, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0345 : BasePool := (.node gPool1p23_pool23Part0343
    gPool1p23_pool23Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0346 : BasePool := (.node gPool1p23_pool23Part0342
    gPool1p23_pool23Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0347 : BasePool := (.node gPool1p23_pool23Part0339
    gPool1p23_pool23Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0348 : BasePool := (.node gPool1p23_pool23Part0332
    gPool1p23_pool23Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0349 : BasePool := (.leaf ⟨((801, -2718, -3930), (282,
    -3951, 2790), (-4770, -690, -495)),
    0, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0350 : BasePool := (.leaf ⟨((-4335, 1278, 1746), (-1530,
    -4575, -450), (1530, -954, 4497)), 0, 6,
    18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0351 : BasePool := (.node gPool1p23_pool23Part0349
    gPool1p23_pool23Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0352 : BasePool := (.leaf ⟨((-773, -4664, 1060), (-4664,
    973, 880), (-1060, -880, -4645)), 1, 1,
    7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0353 : BasePool := (.leaf ⟨((-2915, -620, 3820), (3748,
    739,
    2980), (-964, 4748, 35)), 1, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0354 : BasePool := (.node gPool1p23_pool23Part0352
    gPool1p23_pool23Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0355 : BasePool := (.node gPool1p23_pool23Part0351
    gPool1p23_pool23Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0356 : BasePool := (.leaf ⟨((-355, -2740, 3980), (-3652,
    -2461, -2020), (3164, -3148, -1885)), 1,
    1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0357 : BasePool := (.leaf ⟨((-3365, -2180, -2720), (1916,
    -4315, 1088), (-2912, -320, 3859)), 1, 2,
    1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0358 : BasePool := (.node gPool1p23_pool23Part0356
    gPool1p23_pool23Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0359 : BasePool := (.leaf ⟨((2893, -920, -3776), (3880,
    955,
    2740), (224, -4660, 1307)), 1, 2, 8,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0360 : BasePool := (.leaf ⟨((3365, 1916, 2912), (-2180,
    4315, -320), (-2720, -1088, 3859)), 1, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0361 : BasePool := (.node gPool1p23_pool23Part0359
    gPool1p23_pool23Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0362 : BasePool := (.node gPool1p23_pool23Part0358
    gPool1p23_pool23Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0363 : BasePool := (.node gPool1p23_pool23Part0355
    gPool1p23_pool23Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0364 : BasePool := (.leaf ⟨((-3973, 1640, 2236), (-2600,
    -845, -4000), (-964, -4480, 1573)),
    2, 2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0365 : BasePool := (.leaf ⟨((2893, 3880, 224), (920,
    -955,
    4660), (3776, -2740, -1307)), 2, 2, 15,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0366 : BasePool := (.node gPool1p23_pool23Part0364
    gPool1p23_pool23Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0367 : BasePool := (.leaf ⟨((3181, 2560, -2608), (3392,
    -3355, 844), (-1360, -2380, -3995)), 2, 3,
    8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0368 : BasePool := (.leaf ⟨((-4435, -1720, 920), (-520,
    3245, 3560), (-1880, 3160, -3155)), 1, 0, 15,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0369 : BasePool := (.node gPool1p23_pool23Part0367
    gPool1p23_pool23Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0370 : BasePool := (.node gPool1p23_pool23Part0366
    gPool1p23_pool23Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0371 : BasePool := (.leaf ⟨((-1445, -880, 4540), (-2720,
    -3685, -1580), (3740, -3020, 605)),
    3, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0372 : BasePool := (.leaf ⟨((-495, 2310, 4230), (-126,
    -4257, 2310), (4818, 126, 495)), 0, 4, 11,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0373 : BasePool := (.node gPool1p23_pool23Part0371
    gPool1p23_pool23Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0374 : BasePool := (.leaf ⟨((-1075, 4664, -752), (-4280,
    -635, 2180), (2000, 1148, 4261)), 2, 6, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0375 : BasePool := (.leaf ⟨((-2555, -1892, 3656), (3740,
    731, 2992), (-1720, 4400, 1075)), 2, 6, 11,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0376 : BasePool := (.node gPool1p23_pool23Part0374
    gPool1p23_pool23Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0377 : BasePool := (.node gPool1p23_pool23Part0373
    gPool1p23_pool23Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0378 : BasePool := (.node gPool1p23_pool23Part0370
    gPool1p23_pool23Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0379 : BasePool := (.node gPool1p23_pool23Part0363
    gPool1p23_pool23Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0380 : BasePool := (.node gPool1p23_pool23Part0348
    gPool1p23_pool23Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0381 : BasePool := (.node gPool1p23_pool23Part0317
    gPool1p23_pool23Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0382 : BasePool := (.leaf ⟨((-95, 3230, 3610), (4370,
    1615,
    -1330), (-2090, 3230, -2945)), 3, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0383 : BasePool := (.leaf ⟨((2125, -2720, 3400), (-2720,
    2125, 3400),
    (-3400, -3400, -595)), 1, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0384 : BasePool := (.node gPool1p23_pool23Part0382
    gPool1p23_pool23Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0385 : BasePool := (.leaf ⟨((-1445, -3740, -2720),
    (-4420,
    1955,
    -340), (1360, 2380, -3995)), 1, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0386 : BasePool := (.leaf ⟨((2125, 2720, -3400), (2720,
    2125, 3400),
    (3400, -3400, -595)), 4, 0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0387 : BasePool := (.node gPool1p23_pool23Part0385
    gPool1p23_pool23Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0388 : BasePool := (.node gPool1p23_pool23Part0384
    gPool1p23_pool23Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0389 : BasePool := (.leaf ⟨((-1445, 3740, 2720), (4420,
    1955,
    -340), (-1360, 2380, -3995)), 4, 0, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0390 : BasePool := (.leaf ⟨((-1615, -646, 4522), (-4370,
    1615,
    -1330), (-1330, -4522, -1121)), 2, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0391 : BasePool := (.node gPool1p23_pool23Part0389
    gPool1p23_pool23Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0392 : BasePool := (.leaf ⟨((-1615, 3686, 2698), (3230,
    2945, -2090), (-3230, 1102, -3439)), 2, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0393 : BasePool := (.leaf ⟨((3553, 3230, 646), (2090,
    -2945,
    3230), (2546, -2090, -3553)), 3, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0394 : BasePool := (.node gPool1p23_pool23Part0392
    gPool1p23_pool23Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0395 : BasePool := (.node gPool1p23_pool23Part0391
    gPool1p23_pool23Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0396 : BasePool := (.node gPool1p23_pool23Part0388
    gPool1p23_pool23Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0397 : BasePool := (.leaf ⟨((817, 494, 4750),
    (-4294, -2033, 950), (2090, -4370, 95)), 3, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0398 : BasePool := (.leaf ⟨((95, 418, -4826), (-2090,
    -4351, -418), (-4370, 2090, 95)), 4, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0399 : BasePool := (.node gPool1p23_pool23Part0397
    gPool1p23_pool23Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0400 : BasePool := (.leaf ⟨((-95, -950, 4750), (3230,
    -3553, -646), (3610, 3154, 703)), 1, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0401 : BasePool := (.leaf ⟨((1955, 4148, 1564), (4420,
    -1955,
    -340), (340, 1564, -4573)), 2, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0402 : BasePool := (.node gPool1p23_pool23Part0400
    gPool1p23_pool23Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0403 : BasePool := (.node gPool1p23_pool23Part0399
    gPool1p23_pool23Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0404 : BasePool := (.leaf ⟨((1445, -1360, 4420),
    (-1360, 4301, 1768), (-4420, -1768, 901)), 2, 5, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0405 : BasePool := (.leaf ⟨((1955, -2380, -3740), (3740,
    -1309, 2788), (-2380, -4012, 1309)), 2, 5, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0406 : BasePool := (.node gPool1p23_pool23Part0404
    gPool1p23_pool23Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0407 : BasePool := (.leaf ⟨((1445, 1360, -4420),
    (1360, 4301, 1768), (4420, -1768, 901)), 3, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0408 : BasePool := (.leaf ⟨((-1955, 3740, 2380), (-2380,
    1309, -4012), (-3740, -2788, 1309)), 3, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0409 : BasePool := (.node gPool1p23_pool23Part0407
    gPool1p23_pool23Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0410 : BasePool := (.node gPool1p23_pool23Part0406
    gPool1p23_pool23Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0411 : BasePool := (.node gPool1p23_pool23Part0403
    gPool1p23_pool23Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0412 : BasePool := (.node gPool1p23_pool23Part0396
    gPool1p23_pool23Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0413 : BasePool := (.leaf ⟨((2655, -2310, -3330), (-3930,
    -495, -2790), (990, 4230, -2145)), 0, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0414 : BasePool := (.leaf ⟨((-2655, 2310, -3330), (-3930,
    -495, 2790), (990, 4230, 2145)), 0, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0415 : BasePool := (.node gPool1p23_pool23Part0413
    gPool1p23_pool23Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0416 : BasePool := (.leaf ⟨((1955, -3740, -2380), (2924,
    3043, -2380), (3332, -476, 3485)), 3, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0417 : BasePool := (.leaf ⟨((-2175, 2970, -3150), (-1530,
    -3825, -2550), (-4050, -150, 2655)), 0, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0418 : BasePool := (.node gPool1p23_pool23Part0416
    gPool1p23_pool23Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0419 : BasePool := (.node gPool1p23_pool23Part0415
    gPool1p23_pool23Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0420 : BasePool := (.leaf ⟨((4709, -340, 1088), (-340,
    3995,
    2720), (-1088, -2720, 3859)), 1, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0421 : BasePool := (.leaf ⟨((595, 680, -4760), (2312,
    4165,
    884), (4216, -2380, 187)), 3, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0422 : BasePool := (.node gPool1p23_pool23Part0420
    gPool1p23_pool23Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0423 : BasePool := (.leaf ⟨((-2655, 3150, 2550), (4050,
    2175, 1530), (-150, 2970, -3825)), 0, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0424 : BasePool := (.leaf ⟨((-2669, 2720, 2992), (-2720,
    1445, -3740), (-2992, -3740, 731)), 3, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0425 : BasePool := (.node gPool1p23_pool23Part0423
    gPool1p23_pool23Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0426 : BasePool := (.node gPool1p23_pool23Part0422
    gPool1p23_pool23Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0427 : BasePool := (.node gPool1p23_pool23Part0419
    gPool1p23_pool23Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0428 : BasePool := (.leaf ⟨((1935, 3930, 2070), (4170,
    -2385, 630), (1530, 1530, -4335)), 0, 0, 14,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0429 : BasePool := (.leaf ⟨((-2655, -3150, -2550),
    (-4050,
    2175, 1530), (150, 2970, -3825)), 0, 0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0430 : BasePool := (.node gPool1p23_pool23Part0428
    gPool1p23_pool23Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0431 : BasePool := (.leaf ⟨((2275, 700, -4220), (1220,
    4475,
    1400), (4100, -1720, 1925)), 1, 0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0432 : BasePool := (.leaf ⟨((1915, -3880, -2180), (-4280,
    -955, -2060), (1220, 2740, -3805)), 3, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0433 : BasePool := (.node gPool1p23_pool23Part0431
    gPool1p23_pool23Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0434 : BasePool := (.node gPool1p23_pool23Part0430
    gPool1p23_pool23Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0435 : BasePool := (.leaf ⟨((-355, -4580, -1540), (2620,
    1115, -3920), (4060, -1120, 2395)), 3, 0,
    7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0436 : BasePool := (.leaf ⟨((635, -2180, 4280), (-4420,
    -1955, -340), (1880, -3860, -2245)), 3, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0437 : BasePool := (.node gPool1p23_pool23Part0435
    gPool1p23_pool23Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0438 : BasePool := (.leaf ⟨((2555, -2840, -2980), (-1960,
    2245, -3820), (3620, 3220, 35)), 3, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0439 : BasePool := (.leaf ⟨((-845, -4000, -2600), (-4000,
    -845, 2600), (-2600, 2600, -3155)), 3, 0, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0440 : BasePool := (.node gPool1p23_pool23Part0438
    gPool1p23_pool23Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0441 : BasePool := (.node gPool1p23_pool23Part0437
    gPool1p23_pool23Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0442 : BasePool := (.node gPool1p23_pool23Part0434
    gPool1p23_pool23Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0443 : BasePool := (.node gPool1p23_pool23Part0427
    gPool1p23_pool23Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0444 : BasePool := (.node gPool1p23_pool23Part0412
    gPool1p23_pool23Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0445 : BasePool := (.leaf ⟨((-255, 1530, 4590), (4770,
    849,
    -18), (-810, 4518,
    -1551)), 0, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0446 : BasePool := (.leaf ⟨((-2655, 150, 4050), (990,
    -4671,
    822), (3930, 1278, 2529)), 0,
    5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0447 : BasePool := (.node gPool1p23_pool23Part0445
    gPool1p23_pool23Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0448 : BasePool := (.leaf ⟨((2655, 3846, 1278), (990,
    -2097,
    4254), (3930, -2070, -1935)), 0,
    5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0449 : BasePool := (.leaf ⟨((3105, 3546, 1122), (-3390,
    2097, 2754), (1530, -2550, 3825)), 0, 6, 4,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0450 : BasePool := (.node gPool1p23_pool23Part0448
    gPool1p23_pool23Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0451 : BasePool := (.node gPool1p23_pool23Part0447
    gPool1p23_pool23Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0452 : BasePool := (.leaf ⟨((35, -2980, -3820), (3620,
    2555,
    -1960), (3220, -2840, 2245)),
    1, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0453 : BasePool := (.leaf ⟨((-805, 2240, 4220), (1360,
    -3995, 2380), (4580, 1580, 35)), 1, 0, 6,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0454 : BasePool := (.node gPool1p23_pool23Part0452
    gPool1p23_pool23Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0455 : BasePool := (.leaf ⟨((-1915, 1220, 4280), (2180,
    -3805, 2060), (3880, 2740, 955)), 1, 0, 8,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0456 : BasePool := (.leaf ⟨((3995, 2240, 1580), (1360,
    805,
    -4580), (-2380, 4220, 35)), 1, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0457 : BasePool := (.node gPool1p23_pool23Part0455
    gPool1p23_pool23Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0458 : BasePool := (.node gPool1p23_pool23Part0454
    gPool1p23_pool23Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0459 : BasePool := (.node gPool1p23_pool23Part0451
    gPool1p23_pool23Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0460 : BasePool := (.leaf ⟨((1915, -2180, -3880), (1220,
    -3805, 2740), (-4280, -2060,
    -955)), 2, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0461 : BasePool := (.leaf ⟨((1915, 3880, 2180), (4280,
    -955,
    -2060), (-1220, 2740, -3805)),
    2, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0462 : BasePool := (.node gPool1p23_pool23Part0460
    gPool1p23_pool23Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0463 : BasePool := (.leaf ⟨((-3355, 620, -3440), (-3020,
    -2915, 2420), (-1760, 3820, 2405)),
    2, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0464 : BasePool := (.leaf ⟨((-2725, -220, 4000), (2300,
    3875, 1780), (-3280, 2900, -2075)), 2, 0,
    10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0465 : BasePool := (.node gPool1p23_pool23Part0463
    gPool1p23_pool23Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0466 : BasePool := (.node gPool1p23_pool23Part0462
    gPool1p23_pool23Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0467 : BasePool := (.leaf ⟨((595, -680, 4760), (4520,
    1715,
    -320), (-1640, 4480, 845)),
    2, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0468 : BasePool := (.leaf ⟨((1115, -1120, -4580), (3920,
    -2395, 1540), (-2620, -4060, 355)), 2, 0,
    15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0469 : BasePool := (.node gPool1p23_pool23Part0467
    gPool1p23_pool23Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0470 : BasePool := (.leaf ⟨((-5, 220, -4840), (220,
    -4835,
    -220), (-4840, -220, -5)), 2, 0, 16,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0471 : BasePool := (.leaf ⟨((-355, -4820, -340), (-3980,
    485, -2720), (2740, 80, -3995)), 3, 0, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0472 : BasePool := (.node gPool1p23_pool23Part0470
    gPool1p23_pool23Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0473 : BasePool := (.node gPool1p23_pool23Part0469
    gPool1p23_pool23Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0474 : BasePool := (.node gPool1p23_pool23Part0466
    gPool1p23_pool23Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0475 : BasePool := (.node gPool1p23_pool23Part0459
    gPool1p23_pool23Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0476 : BasePool := (.leaf ⟨((-2405, 3440, -2420), (1760,
    3355, 3020), (3820, 620,
    -2915)), 3, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0477 : BasePool := (.leaf ⟨((2405, -2420, 3440), (-3820,
    -2915, 620), (1760, -3020,
    -3355)), 3, 0, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0478 : BasePool := (.node gPool1p23_pool23Part0476
    gPool1p23_pool23Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0479 : BasePool := (.leaf ⟨((-1955, -340, 4420), (-3860,
    -2245, -1880), (2180,
    -4280, 635)), 3, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0480 : BasePool := (.leaf ⟨((595, 680, -4760), (-4520,
    1715,
    -320), (1640, 4480,
    845)), 3, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0481 : BasePool := (.node gPool1p23_pool23Part0479
    gPool1p23_pool23Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0482 : BasePool := (.node gPool1p23_pool23Part0478
    gPool1p23_pool23Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0483 : BasePool := (.leaf ⟨((-205, -80, 4840), (-3280,
    3565,
    -80), (-3560,
    -3280, -205)), 4, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0484 : BasePool := (.leaf ⟨((4435, -520, 1880), (-1720,
    -3245, 3160), (920, -3560,
    -3155)), 4, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0485 : BasePool := (.node gPool1p23_pool23Part0483
    gPool1p23_pool23Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0486 : BasePool := (.leaf ⟨((-845, 2600, -4000), (2600,
    -3155, -2600), (-4000,
    -2600, -845)), 4, 0, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0487 : BasePool := (.leaf ⟨((205, 2840, 3920), (-4760,
    -595,
    680), (880, -3880,
    2765)), 4, 0, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0488 : BasePool := (.node gPool1p23_pool23Part0486
    gPool1p23_pool23Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0489 : BasePool := (.node gPool1p23_pool23Part0485
    gPool1p23_pool23Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0490 : BasePool := (.node gPool1p23_pool23Part0482
    gPool1p23_pool23Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0491 : BasePool := (.leaf ⟨((2275, -700, 4220), (-1220,
    4475,
    1400), (-4100, -1720, 1925)), 4, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0492 : BasePool := (.leaf ⟨((-1445, 2720, 3740), (880,
    -3685, 3020),
    (4540, 1580, 605)), 4, 0, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0493 : BasePool := (.node gPool1p23_pool23Part0491
    gPool1p23_pool23Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0494 : BasePool := (.leaf ⟨((3355, 3020, 1760), (620,
    -2915,
    3820),
    (3440, -2420, -2405)), 4, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0495 : BasePool := (.leaf ⟨((-2125, 1720, 4000), (-3400,
    2125, -2720),
    (-2720, -4000, 275)), 4, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0496 : BasePool := (.node gPool1p23_pool23Part0494
    gPool1p23_pool23Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0497 : BasePool := (.node gPool1p23_pool23Part0493
    gPool1p23_pool23Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0498 : BasePool := (.leaf ⟨((-1445, -640, 4580), (-1360,
    4645, 220), (-4420, -1220, -1565)), 4, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0499 : BasePool := (.leaf ⟨((-2079, 1470, 4122), (4230,
    -495,
    2310), (1122, 4590, -1071)), 0, 3, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0500 : BasePool := (.node gPool1p23_pool23Part0498
    gPool1p23_pool23Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0501 : BasePool := (.leaf ⟨((2961, 1902, 3330), (3402,
    639,
    -3390), (-1770, 4410, -945)), 0, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0502 : BasePool := (.leaf ⟨((3441, 1962, 2790), (-738,
    -3441, 3330),
    (3330, -2790, -2145)), 0, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0503 : BasePool := (.node gPool1p23_pool23Part0501
    gPool1p23_pool23Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0504 : BasePool := (.node gPool1p23_pool23Part0500
    gPool1p23_pool23Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0505 : BasePool := (.node gPool1p23_pool23Part0497
    gPool1p23_pool23Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0506 : BasePool := (.node gPool1p23_pool23Part0490
    gPool1p23_pool23Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0507 : BasePool := (.node gPool1p23_pool23Part0475
    gPool1p23_pool23Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0508 : BasePool := (.node gPool1p23_pool23Part0444
    gPool1p23_pool23Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0509 : BasePool := (.node gPool1p23_pool23Part0381
    gPool1p23_pool23Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p23_pool23Part0510 : BasePool := (.node gPool1p23_pool23Part0254
    gPool1p23_pool23Part0509)

/-- Generated certificate root. -/
noncomputable def pool23 : BasePool := gPool1p23_pool23Part0510

theorem pool23_ok : poolValid 17 19 dirs17 dirs19 pool23 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
