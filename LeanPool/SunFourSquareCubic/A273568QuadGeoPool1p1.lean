/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p1 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool1` for the quad geo pool1p1 case. -/
noncomputable abbrev gPool1p1_pool1Part0000 : BasePool := (.leaf ⟨((-4573, 1220, 1036), (-340,
    -3805, 2980), (1564, 2740, 3677)), 2, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0001 : BasePool := (.leaf ⟨((221, -3820, -2972), (-4828,
    35,
    -404), (340, 2980, -3805)), 2, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0002 : BasePool := (.node gPool1p1_pool1Part0000
    gPool1p1_pool1Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0003 : BasePool := (.leaf ⟨((-4037, -920, 2516), (1400,
    3155,
    3400), (-2284, 3560, -2363)), 2, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0004 : BasePool := (.leaf ⟨((-4061, 2380, 1148), (1148,
    3485,
    -3164),
    (-2380, -2380, -3485)), 2, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0005 : BasePool := (.node gPool1p1_pool1Part0003
    gPool1p1_pool1Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0006 : BasePool := (.node gPool1p1_pool1Part0002
    gPool1p1_pool1Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0007 : BasePool := (.leaf ⟨((-827, -4760, -364), (-1400,
    595, -4600), (4564, -680, -1477)), 2, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0008 : BasePool := (.leaf ⟨((-2651, -3740, 1568), (668,
    1445,
    4576), (-4000, 2720, -275)), 2, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0009 : BasePool := (.node gPool1p1_pool1Part0007
    gPool1p1_pool1Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0010 : BasePool := (.leaf ⟨((4573, 340, -1564), (-1220,
    3805,
    -2740), (1036, 2980, 3677)), 2, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0011 : BasePool := (.leaf ⟨((-749, -4160, -2368), (2368,
    -2405, 3476),
    (-4160, -620, 2405)), 2, 3, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0012 : BasePool := (.node gPool1p1_pool1Part0010
    gPool1p1_pool1Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0013 : BasePool := (.node gPool1p1_pool1Part0009
    gPool1p1_pool1Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0014 : BasePool := (.node gPool1p1_pool1Part0006
    gPool1p1_pool1Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0015 : BasePool := (.leaf ⟨((-4835, 220, -220), (-44,
    -3875, -2908), (-308, -2900, 3869)), 2, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0016 : BasePool := (.leaf ⟨((2405, 2420, -3440), (884,
    -4165,
    -2312), (-4112, 520, -2509)), 2, 3, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0017 : BasePool := (.node gPool1p1_pool1Part0015
    gPool1p1_pool1Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0018 : BasePool := (.leaf ⟨((3461, -2620, 2152), (1852,
    -1115, -4336), (2840, 3920, 205)), 2, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0019 : BasePool := (.leaf ⟨((-4067, 1660, -2044), (-980,
    -4445,
    -1660), (-2444, -980, 4067)), 2, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0020 : BasePool := (.node gPool1p1_pool1Part0018
    gPool1p1_pool1Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0021 : BasePool := (.node gPool1p1_pool1Part0017
    gPool1p1_pool1Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0022 : BasePool := (.leaf ⟨((205, 3280, 3560),
    (-3824, -2075, 2132), (2968, -2900, 2501)), 2, 3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0023 : BasePool := (.leaf ⟨((3565, 3280, 80), (2576,
    -2725, -3068), (-2032, 2300, -3749)), 2, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0024 : BasePool := (.node gPool1p1_pool1Part0022
    gPool1p1_pool1Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0025 : BasePool := (.leaf ⟨((-3101, -3500, 1268),
    (868, 925, 4676), (-3620, 3220, 35)), 2, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0026 : BasePool := (.leaf ⟨((-1445, -4580, -640), (1564,
    -1115, 4448), (-4352, 1120, 1811)), 2, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0027 : BasePool := (.node gPool1p1_pool1Part0025
    gPool1p1_pool1Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0028 : BasePool := (.node gPool1p1_pool1Part0024
    gPool1p1_pool1Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0029 : BasePool := (.node gPool1p1_pool1Part0021
    gPool1p1_pool1Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0030 : BasePool := (.node gPool1p1_pool1Part0014
    gPool1p1_pool1Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0031 : BasePool := (.leaf ⟨((-4709, -800, 812), (1088,
    -2125,
    4216), (-340, 4280, 2245)), 2, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0032 : BasePool := (.leaf ⟨((4165,
    1780, -1720), (884, 2075, 4288), (2312, -4000, 1459)), 2, 3, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0033 : BasePool := (.node gPool1p1_pool1Part0031
    gPool1p1_pool1Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0034 : BasePool := (.leaf ⟨((-563,
    -4616, -1360), (4216, 187, -2380), (2320, -1460, 3995)), 2, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0035 : BasePool := (.leaf ⟨((-2245, -340,
    -4280), (-812, -4709, 800), (-4216, 1088, 2125)), 2, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0036 : BasePool := (.node gPool1p1_pool1Part0034
    gPool1p1_pool1Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0037 : BasePool := (.node gPool1p1_pool1Part0033
    gPool1p1_pool1Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0038 : BasePool := (.leaf ⟨((-1715, -680, -4480), (-2968,
    -3451, 1660), (-3424, 3332, 805)), 2, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0039 : BasePool := (.leaf ⟨((-3323, 1564, -3160), (3236,
    3077,
    -1880), (1400, -3400, -3155)), 2, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0040 : BasePool := (.node gPool1p1_pool1Part0038
    gPool1p1_pool1Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0041 : BasePool := (.leaf ⟨((-3485, 2380, -2380), (-1988,
    1309, 4220), (2716, 4012, 35)), 2, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0042 : BasePool := (.leaf ⟨((-4253, 1804, 1460), (796,
    3997,
    -2620), (-2180, -2060, -3805)), 2, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0043 : BasePool := (.node gPool1p1_pool1Part0041
    gPool1p1_pool1Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0044 : BasePool := (.node gPool1p1_pool1Part0040
    gPool1p1_pool1Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0045 : BasePool := (.node gPool1p1_pool1Part0037
    gPool1p1_pool1Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0046 : BasePool := (.leaf ⟨((-4667, 856, 980), (-1256,
    -3917,
    -2560), (340, -2720, 3995)), 2, 4, 7,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0047 : BasePool := (.leaf ⟨((-2747, -2804, 2840), (1804,
    2203,
    3920), (-3560, 3280, -205)), 2, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0048 : BasePool := (.node gPool1p1_pool1Part0046
    gPool1p1_pool1Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0049 : BasePool := (.leaf ⟨((-4699, -868, -800), (-1180,
    3365,
    3280), (-32, 3376, -3475)), 2, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0050 : BasePool := (.leaf ⟨((-3917, -2144, 1880), (256,
    2917,
    3860), (-2840, 3220, -2245)), 2, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0051 : BasePool := (.node gPool1p1_pool1Part0049
    gPool1p1_pool1Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0052 : BasePool := (.node gPool1p1_pool1Part0048
    gPool1p1_pool1Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0053 : BasePool := (.leaf ⟨((3931, 2692, -880), (-2180,
    1915,
    -3880), (-1808, 3544, 2765)), 2, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0054 : BasePool := (.leaf ⟨((-4699, 32, 1180), (800, -3475,
    3280), (868, 3376, 3365)), 2, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0055 : BasePool := (.node gPool1p1_pool1Part0053
    gPool1p1_pool1Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0056 : BasePool := (.leaf ⟨((-4387, 1316, -1580), (-1684,
    -163, 4540), (1180, 4660, 605)), 2, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0057 : BasePool := (.leaf ⟨((-2275, -700, -4220), (-4012,
    -1309, 2380), (-1484, 4612, 35)), 2, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0058 : BasePool := (.node gPool1p1_pool1Part0056
    gPool1p1_pool1Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0059 : BasePool := (.node gPool1p1_pool1Part0055
    gPool1p1_pool1Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0060 : BasePool := (.node gPool1p1_pool1Part0052
    gPool1p1_pool1Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0061 : BasePool := (.node gPool1p1_pool1Part0045
    gPool1p1_pool1Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0062 : BasePool := (.node gPool1p1_pool1Part0030
    gPool1p1_pool1Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0063 : BasePool := (.leaf ⟨((-3155, -3560, 920), (-392,
    1531,
    4580), (-3656, 2908,
    -1285)), 2, 4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0064 : BasePool := (.leaf ⟨((-3931, 1808, -2180), (-880,
    2765,
    3880), (2692, 3544,
    -1915)), 2, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0065 : BasePool := (.node gPool1p1_pool1Part0063
    gPool1p1_pool1Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0066 : BasePool := (.leaf ⟨((-3635, 1144, -2992), (3080, 5,
    -3740), (-880, -4708,
    -731)), 2, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0067 : BasePool := (.leaf ⟨((2245, 340, 4280), (-3820,
    2363,
    1816), (-1960, -4216, 1363)),
    2, 6, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0068 : BasePool := (.node gPool1p1_pool1Part0066
    gPool1p1_pool1Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0069 : BasePool := (.node gPool1p1_pool1Part0065
    gPool1p1_pool1Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0070 : BasePool := (.leaf ⟨((4805, -340, 520), (620, 2363,
    -4184), (40, 4216,
    2387)), 2, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0071 : BasePool := (.leaf ⟨((-3035, -3776, 68), (2720,
    -2125,
    3400), (-2620, 2168, 3451)),
    2, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0072 : BasePool := (.node gPool1p1_pool1Part0070
    gPool1p1_pool1Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0073 : BasePool := (.leaf ⟨((-4195, -460, 2380), (2020,
    -3293,
    2924), (1340, 3524, 3043)),
    2, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0074 : BasePool := (.leaf ⟨((-3155, 2872, -2296), (-3160,
    -571, 3628), (1880, 3860, 2245)), 2, 6, 5,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0075 : BasePool := (.node gPool1p1_pool1Part0073
    gPool1p1_pool1Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0076 : BasePool := (.node gPool1p1_pool1Part0072
    gPool1p1_pool1Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0077 : BasePool := (.node gPool1p1_pool1Part0069
    gPool1p1_pool1Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0078 : BasePool := (.leaf ⟨((845, 1640, 4480), (2600,
    -3973,
    964), (4000, 2236,
    -1573)), 2, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0079 : BasePool := (.leaf ⟨((-3635, 1936, 2552), (-880,
    -4315,
    2020), (3080, 1052, 3589)),
    2, 6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0080 : BasePool := (.node gPool1p1_pool1Part0078
    gPool1p1_pool1Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0081 : BasePool := (.leaf ⟨((2725, -128, 4004), (4000,
    -179,
    -2728), (220, 4840, 5)), 2, 6,
    7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0082 : BasePool := (.leaf ⟨((-4475, 1816, -388), (-1720,
    -4435, -920), (-700, -712, 4741)), 2, 6, 7,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0083 : BasePool := (.node gPool1p1_pool1Part0081
    gPool1p1_pool1Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0084 : BasePool := (.node gPool1p1_pool1Part0080
    gPool1p1_pool1Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0085 : BasePool := (.leaf ⟨((3805, -404, 2972), (-2980, 35,
    3820), (-340, -4828, -221)), 2,
    6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0086 : BasePool := (.leaf ⟨((-3805, 1220, 2740), (-340,
    -4573,
    1564), (2980, 1036, 3677)), 2, 6, 9,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0087 : BasePool := (.node gPool1p1_pool1Part0085
    gPool1p1_pool1Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0088 : BasePool := (.leaf ⟨((-3245, 1720, -3160), (-3160,
    -3397, 1396), (-1720, 2996, 3397)), 2, 6,
    9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0089 : BasePool := (.leaf ⟨((-4805, -620, -40), (340,
    -2363,
    -4216), (520, -4184, 2387)), 2, 6, 10,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0090 : BasePool := (.node gPool1p1_pool1Part0088
    gPool1p1_pool1Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0091 : BasePool := (.node gPool1p1_pool1Part0087
    gPool1p1_pool1Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0092 : BasePool := (.node gPool1p1_pool1Part0084
    gPool1p1_pool1Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0093 : BasePool := (.node gPool1p1_pool1Part0077
    gPool1p1_pool1Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0094 : BasePool := (.leaf ⟨((-1955, -3740, -2380), (340,
    2467,
    -4156), (4420,
    -1844, -733)), 2, 6, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0095 : BasePool := (.leaf ⟨((4531, -640, -1592), (992,
    4645,
    956), (1400, -1220,
    4475)), 3, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0096 : BasePool := (.node gPool1p1_pool1Part0094
    gPool1p1_pool1Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0097 : BasePool := (.leaf ⟨((-2011, 2320, -3748), (-3248,
    -3565, -464), (-2980,
    2320, 3035)), 3, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0098 : BasePool := (.leaf ⟨((2765, 3880, -880), (-3544,
    1915,
    -2692), (-1808, 2180,
    3931)), 3, 2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0099 : BasePool := (.node gPool1p1_pool1Part0097
    gPool1p1_pool1Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0100 : BasePool := (.node gPool1p1_pool1Part0096
    gPool1p1_pool1Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0101 : BasePool := (.leaf ⟨((4685, 520, -1120), (584,
    -4805,
    212), (-1088,
    -340, -4709)), 3, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0102 : BasePool := (.leaf ⟨((493, -1360, 4624), (3440,
    3355,
    620), (-3376, 3220,
    1307)), 3, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0103 : BasePool := (.node gPool1p1_pool1Part0101
    gPool1p1_pool1Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0104 : BasePool := (.leaf ⟨((-1307, -2740, -3776), (4660,
    -955, -920), (-224,
    -3880, 2893)), 3, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0105 : BasePool := (.leaf ⟨((-4067, -1660, 2044), (980,
    -4445,
    -1660), (2444, -980,
    4067)), 3, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0106 : BasePool := (.node gPool1p1_pool1Part0104
    gPool1p1_pool1Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0107 : BasePool := (.node gPool1p1_pool1Part0103
    gPool1p1_pool1Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0108 : BasePool := (.node gPool1p1_pool1Part0100
    gPool1p1_pool1Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0109 : BasePool := (.leaf ⟨((-1811, -1120, -4352), (-4448,
    1115,
    1564), (640, 4580, -1445)), 3, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0110 : BasePool := (.leaf ⟨((-3685, -2720, 1580), (2944,
    -2125, 3208),
    (-1108, 3400, 3269)), 3, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0111 : BasePool := (.node gPool1p1_pool1Part0109
    gPool1p1_pool1Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0112 : BasePool := (.leaf ⟨((35, 2380, 4220), (-2716,
    -3485,
    1988),
    (4012, -2380, 1309)), 3, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0113 : BasePool := (.leaf ⟨((1243, 4580, 976), (-740, -805,
    4720), (4624,
    -1360, 493)), 3, 3, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0114 : BasePool := (.node gPool1p1_pool1Part0112
    gPool1p1_pool1Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0115 : BasePool := (.node gPool1p1_pool1Part0111
    gPool1p1_pool1Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0116 : BasePool := (.leaf ⟨((-4589, 80, 1552), (1552, 485,
    4564),
    (-80, 4820, -485)), 3, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0117 : BasePool := (.leaf ⟨((-1445, -4420, 1360), (-2116,
    -635, -4312), (4112,
    -1880, -1741)), 3, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0118 : BasePool := (.node gPool1p1_pool1Part0116
    gPool1p1_pool1Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0119 : BasePool := (.leaf ⟨((-1309, -3740, -2788), (-212,
    -2845, 3916),
    (-4660, 1180, 605)), 3, 3, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0120 : BasePool := (.leaf ⟨((-2597, -4060, 496), (3620,
    -2555,
    -1960), (1904,
    -680, 4403)), 3, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0121 : BasePool := (.node gPool1p1_pool1Part0119
    gPool1p1_pool1Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0122 : BasePool := (.node gPool1p1_pool1Part0118
    gPool1p1_pool1Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0123 : BasePool := (.node gPool1p1_pool1Part0115
    gPool1p1_pool1Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0124 : BasePool := (.node gPool1p1_pool1Part0108
    gPool1p1_pool1Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0125 : BasePool := (.node gPool1p1_pool1Part0093
    gPool1p1_pool1Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0126 : BasePool := (.node gPool1p1_pool1Part0062
    gPool1p1_pool1Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0127 : BasePool := (.leaf ⟨((3995,
    2380, -1360), (-844, 3355, 3392), (2608, -2560, 3181)), 3, 3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0128 : BasePool := (.leaf ⟨((-2629, -3020,
    -2728), (1228, -3685, 2896), (-3880, 880, 2765)), 3, 3, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0129 : BasePool := (.node gPool1p1_pool1Part0127
    gPool1p1_pool1Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0130 : BasePool := (.leaf ⟨((3749,
    -2300, -2032), (-3068, -2725, -2576), (80, 3280, -3565)), 3, 3, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0131 : BasePool := (.leaf ⟨((275, 4000,
    2720), (4832, -101, -340), (-224, 2732, -3995)), 3, 4, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0132 : BasePool := (.node gPool1p1_pool1Part0130
    gPool1p1_pool1Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0133 : BasePool := (.node gPool1p1_pool1Part0129
    gPool1p1_pool1Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0134 : BasePool := (.leaf ⟨((4037,
    -2516, 920), (-2284, -2363, 3560), (-1400, -3400, -3155)), 3, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0135 : BasePool := (.leaf ⟨((4261, 752,
    -2180), (-2000, -1075, -4280), (-1148, 4664, -635)), 3, 4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0136 : BasePool := (.node gPool1p1_pool1Part0134
    gPool1p1_pool1Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0137 : BasePool := (.leaf ⟨((2149,
    4268, -800), (2900, -2075, -3280), (-3232, 976, -3475)), 3, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0138 : BasePool := (.leaf ⟨((1757, 4324,
    -1300), (-3124, 157, -3700), (-3260, 2180, 2845)), 3, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0139 : BasePool := (.node gPool1p1_pool1Part0137
    gPool1p1_pool1Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0140 : BasePool := (.node gPool1p1_pool1Part0136
    gPool1p1_pool1Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0141 : BasePool := (.node gPool1p1_pool1Part0133
    gPool1p1_pool1Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0142 : BasePool := (.leaf ⟨((2725, 2300, 3280), (-3068,
    3749,
    -80), (-2576, -2032, 3565)), 3, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0143 : BasePool := (.leaf ⟨((-2747, 296, -3980), (-1496,
    4403,
    1360), (3700, 2000, -2405)), 3, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0144 : BasePool := (.node gPool1p1_pool1Part0142
    gPool1p1_pool1Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0145 : BasePool := (.leaf ⟨((1925, -1400, 4220), (4312,
    1709,
    -1400), (-1084, 4312, 1925)), 3, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0146 : BasePool := (.leaf ⟨((-4259, -2188, -740), (2300,
    -3875, -1780), (212, -1916, 4445)), 3, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0147 : BasePool := (.node gPool1p1_pool1Part0145
    gPool1p1_pool1Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0148 : BasePool := (.node gPool1p1_pool1Part0144
    gPool1p1_pool1Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0149 : BasePool := (.leaf ⟨((-4027, -2264, 1460), (1736,
    -173,
    4520), (-2060, 4280, 955)), 3, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0150 : BasePool := (.leaf ⟨((4709, -212, -1120), (-340,
    -4805,
    -520), (-1088, 584, -4685)), 3, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0151 : BasePool := (.node gPool1p1_pool1Part0149
    gPool1p1_pool1Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0152 : BasePool := (.leaf ⟨((-4195, 1564, -1852), (2380,
    1955,
    -3740), (-460, -4148, -2461)), 3, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0153 : BasePool := (.leaf ⟨((2875, -724, 3832), (-3220,
    2245,
    2840), (-2200, -4232, 851)), 3, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0154 : BasePool := (.node gPool1p1_pool1Part0152
    gPool1p1_pool1Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0155 : BasePool := (.node gPool1p1_pool1Part0151
    gPool1p1_pool1Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0156 : BasePool := (.node gPool1p1_pool1Part0148
    gPool1p1_pool1Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0157 : BasePool := (.node gPool1p1_pool1Part0141
    gPool1p1_pool1Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0158 : BasePool := (.leaf ⟨((-4795, -692, 56), (-140, 581,
    -4808), (680, -4760,
    -595)), 3, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0159 : BasePool := (.leaf ⟨((-4195, 2020, 1340), (460,
    3293,
    -3524), (-2380, -2924,
    -3043)), 3, 6, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0160 : BasePool := (.node gPool1p1_pool1Part0158
    gPool1p1_pool1Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0161 : BasePool := (.leaf ⟨((-4195, -1796, 1628), (2420,
    -2915, 3020), (-140,
    3428, 3421)), 3, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0162 : BasePool := (.leaf ⟨((3685, -2896, 1228), (880,
    2765,
    3880), (-3020, -2728,
    2629)), 3, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0163 : BasePool := (.node gPool1p1_pool1Part0161
    gPool1p1_pool1Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0164 : BasePool := (.node gPool1p1_pool1Part0160
    gPool1p1_pool1Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0165 : BasePool := (.leaf ⟨((-3995, 224, -2732), (2720,
    -275,
    -4000),
    (-340, -4832, 101)), 3, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0166 : BasePool := (.leaf ⟨((-1955, -4060, 1780), (-340,
    2077,
    4364), (-4420,
    1636, -1123)), 3, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0167 : BasePool := (.node gPool1p1_pool1Part0165
    gPool1p1_pool1Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0168 : BasePool := (.leaf ⟨((4165, -1036, 2248), (2380,
    2885,
    -3080),
    (-680, 3752, 2989)), 3, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0169 : BasePool := (.leaf ⟨((4845, 0, 0), (0, 4845, 0), (0,
    0,
    4845)), 0, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0170 : BasePool := (.node gPool1p1_pool1Part0168
    gPool1p1_pool1Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0171 : BasePool := (.node gPool1p1_pool1Part0167
    gPool1p1_pool1Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0172 : BasePool := (.node gPool1p1_pool1Part0164
    gPool1p1_pool1Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0173 : BasePool := (.leaf ⟨((-2565, 3420, 2280), (3420,
    285,
    3420), (2280, 3420,
    -2565)), 0, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0174 : BasePool := (.leaf ⟨((-2565, -2280, 3420), (-2280,
    -2565, -3420), (3420, -3420,
    285)), 0, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0175 : BasePool := (.node gPool1p1_pool1Part0173
    gPool1p1_pool1Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0176 : BasePool := (.leaf ⟨((-255, 4590, 1530), (4590,
    -255,
    1530), (1530, 1530,
    -4335)), 0, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0177 : BasePool := (.leaf ⟨((-4335, -1530, 1530), (-1530,
    -255, -4590), (1530, -4590,
    -255)), 0, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0178 : BasePool := (.node gPool1p1_pool1Part0176
    gPool1p1_pool1Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0179 : BasePool := (.node gPool1p1_pool1Part0175
    gPool1p1_pool1Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0180 : BasePool := (.leaf ⟨((-3553, 3230, 646), (-646,
    -1615,
    4522), (3230,
    3230, 1615)), 2, 2, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0181 : BasePool := (.leaf ⟨((-2945, 2090, -3230), (-3610,
    -95,
    3230), (1330, 4370,
    1615)), 3, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0182 : BasePool := (.node gPool1p1_pool1Part0180
    gPool1p1_pool1Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0183 : BasePool := (.leaf ⟨((-2945, 3230, -2090), (-1330,
    1615, 4370), (3610, 3230,
    -95)), 3, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0184 : BasePool := (.leaf ⟨((4465, -1330, 1330), (1330,
    4655,
    190), (-1330, 190, 4655)), 3,
    0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0185 : BasePool := (.node gPool1p1_pool1Part0183
    gPool1p1_pool1Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0186 : BasePool := (.node gPool1p1_pool1Part0182
    gPool1p1_pool1Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0187 : BasePool := (.node gPool1p1_pool1Part0179
    gPool1p1_pool1Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0188 : BasePool := (.node gPool1p1_pool1Part0172
    gPool1p1_pool1Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0189 : BasePool := (.node gPool1p1_pool1Part0157
    gPool1p1_pool1Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0190 : BasePool := (.leaf ⟨((1445, -4420, -1360), (-3740,
    -1955, 2380), (-2720, 340, -3995)), 1, 0, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0191 : BasePool := (.leaf ⟨((-3995, -2720, 340), (-1360,
    1445,
    -4420), (2380, -3740, -1955)), 1, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0192 : BasePool := (.node gPool1p1_pool1Part0190
    gPool1p1_pool1Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0193 : BasePool := (.leaf ⟨((3995, -2380, 1360), (340,
    -1955, -4420), (2720, 3740, -1445)), 2, 0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0194 : BasePool := (.leaf ⟨((-2907, 0, 3876), (-1824,
    -4275,
    -1368), (3420, -2280, 2565)), 0, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0195 : BasePool := (.node gPool1p1_pool1Part0193
    gPool1p1_pool1Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0196 : BasePool := (.node gPool1p1_pool1Part0192
    gPool1p1_pool1Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0197 : BasePool := (.leaf ⟨((-4275, 0, -2280), (1824,
    -2907, -3420), (-1368, -3876, 2565)), 0, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0198 : BasePool := (.leaf ⟨((4845, 0, 0), (0, 4389, 2052),
    (0,
    -2052, 4389)), 0, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0199 : BasePool := (.node gPool1p1_pool1Part0197
    gPool1p1_pool1Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0200 : BasePool := (.leaf ⟨((-3825, -1122, 2754), (-2550,
    -1071, -3978),
    (1530, -4590, 255)), 0, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0201 : BasePool := (.leaf ⟨((255, 3978, 2754), (-4590,
    1071,
    -1122), (-1530,
    -2550, 3825)), 0, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0202 : BasePool := (.node gPool1p1_pool1Part0200
    gPool1p1_pool1Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0203 : BasePool := (.node gPool1p1_pool1Part0199
    gPool1p1_pool1Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0204 : BasePool := (.node gPool1p1_pool1Part0196
    gPool1p1_pool1Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0205 : BasePool := (.leaf ⟨((-3825, 1530, -2550), (306,
    4335, 2142), (2958, 1530, -3519)), 0, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0206 : BasePool := (.leaf ⟨((-3825, 2550, -1530), (1122,
    -1071,
    -4590), (-2754, -3978, 255)), 0, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0207 : BasePool := (.node gPool1p1_pool1Part0205
    gPool1p1_pool1Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0208 : BasePool := (.leaf ⟨((4389, 0, 2052), (0, 4845, 0),
    (-2052, 0, 4389)), 0, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0209 : BasePool := (.leaf ⟨((-2655, 3330, 2310), (-990,
    2145,
    -4230), (-3930,
    -2790, -495)), 0, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0210 : BasePool := (.node gPool1p1_pool1Part0208
    gPool1p1_pool1Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0211 : BasePool := (.node gPool1p1_pool1Part0207
    gPool1p1_pool1Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0212 : BasePool := (.leaf ⟨((4095, 1170, -2310), (-1890,
    4305,
    -1170), (1770, 1890, 4095)), 0, 0, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0213 : BasePool := (.leaf ⟨((3375, -1470, 3150), (-1470,
    3375,
    3150),
    (-3150, -3150, 1905)), 0, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0214 : BasePool := (.node gPool1p1_pool1Part0212
    gPool1p1_pool1Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0215 : BasePool := (.leaf ⟨((2655, -150, -4050), (-2550,
    -3825,
    -1530), (-3150, 2970, -2175)), 0, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0216 : BasePool := (.leaf ⟨((-945, 3390, 3330), (1230,
    -3105,
    3510), (4590, 1530, -255)), 0, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0217 : BasePool := (.node gPool1p1_pool1Part0215
    gPool1p1_pool1Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0218 : BasePool := (.node gPool1p1_pool1Part0214
    gPool1p1_pool1Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0219 : BasePool := (.node gPool1p1_pool1Part0211
    gPool1p1_pool1Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0220 : BasePool := (.node gPool1p1_pool1Part0204
    gPool1p1_pool1Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0221 : BasePool := (.leaf ⟨((1935,
    -3930, 2070), (-4170, -2385, -630), (1530, -1530, -4335)), 0, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0222 : BasePool := (.leaf ⟨((-3105,
    1230, 3510), (3390, -945, 3330), (1530, 4590, -255)), 0, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0223 : BasePool := (.node gPool1p1_pool1Part0221
    gPool1p1_pool1Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0224 : BasePool := (.leaf ⟨((4095,
    2310, -1170), (-1770, 4095, 1890), (1890, -1170, 4305)), 0, 0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0225 : BasePool := (.leaf ⟨((495, -3930,
    -2790), (2310, 2655, -3330), (4230, -990, 2145)), 0, 0, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0226 : BasePool := (.node gPool1p1_pool1Part0224
    gPool1p1_pool1Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0227 : BasePool := (.node gPool1p1_pool1Part0223
    gPool1p1_pool1Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0228 : BasePool := (.leaf ⟨((-3825, 1530, 2550), (-2970,
    -2175, -3150), (150, -4050, 2655)), 0, 0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0229 : BasePool := (.leaf ⟨((4335, 630, 2070), (-1530,
    -2385,
    3930), (1530, -4170, -1935)), 0, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0230 : BasePool := (.node gPool1p1_pool1Part0228
    gPool1p1_pool1Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0231 : BasePool := (.leaf ⟨((-255, 1530, 4590), (3510,
    -3105,
    1230), (3330, 3390, -945)), 0, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0232 : BasePool := (.leaf ⟨((4545,
    1470, -810), (-690, -495, -4770), (-1530, 4590, -255)), 0, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0233 : BasePool := (.node gPool1p1_pool1Part0231
    gPool1p1_pool1Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0234 : BasePool := (.node gPool1p1_pool1Part0230
    gPool1p1_pool1Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0235 : BasePool := (.node gPool1p1_pool1Part0227
    gPool1p1_pool1Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0236 : BasePool := (.leaf ⟨((-3825, 2970, -150), (-1530,
    -2175, -4050), (-2550, -3150, 2655)), 0, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0237 : BasePool := (.leaf ⟨((1935, -4170, -1530), (3930,
    2385,
    -1530), (2070, -630, 4335)), 0, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0238 : BasePool := (.node gPool1p1_pool1Part0236
    gPool1p1_pool1Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0239 : BasePool := (.leaf ⟨((4305, 1170, 1890), (-1890,
    4095,
    1770), (-1170, -2310, 4095)), 0, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0240 : BasePool := (.leaf ⟨((4305, 1890, 1170), (-1170,
    4095,
    -2310), (-1890, 1770, 4095)), 0, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0241 : BasePool := (.node gPool1p1_pool1Part0239
    gPool1p1_pool1Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0242 : BasePool := (.node gPool1p1_pool1Part0238
    gPool1p1_pool1Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0243 : BasePool := (.leaf ⟨((255, -4770, -810), (4590, 495,
    -1470), (1530, -690, 4545)), 0, 0, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0244 : BasePool := (.leaf ⟨((-3553, -950, -3154), (3230,
    -95,
    -3610), (646, -4750, 703)), 3, 2, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0245 : BasePool := (.node gPool1p1_pool1Part0243
    gPool1p1_pool1Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0246 : BasePool := (.leaf ⟨((-95, -3230, -3610), (950,
    -3553,
    3154), (-4750, -646, 703)), 2, 6, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0247 : BasePool := (.leaf ⟨((-4655,
    950, -950), (1330, 3743, -2774), (190, -2926, -3857)), 3, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0248 : BasePool := (.node gPool1p1_pool1Part0246
    gPool1p1_pool1Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0249 : BasePool := (.node gPool1p1_pool1Part0245
    gPool1p1_pool1Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0250 : BasePool := (.node gPool1p1_pool1Part0242
    gPool1p1_pool1Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0251 : BasePool := (.node gPool1p1_pool1Part0235
    gPool1p1_pool1Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0252 : BasePool := (.node gPool1p1_pool1Part0220
    gPool1p1_pool1Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0253 : BasePool := (.node gPool1p1_pool1Part0189
    gPool1p1_pool1Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0254 : BasePool := (.node gPool1p1_pool1Part0126
    gPool1p1_pool1Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0255 : BasePool := (.leaf ⟨((3553, 3230, -646), (-950, 95,
    -4750), (-3154,
    3610, 703)), 4, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0256 : BasePool := (.leaf ⟨((-3439, -3230, 1102), (2698,
    -1615, 3686), (-2090, 3230,
    2945)), 4, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0257 : BasePool := (.node gPool1p1_pool1Part0255
    gPool1p1_pool1Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0258 : BasePool := (.leaf ⟨((-221, 1972, 4420), (4828,
    -221,
    340), (340, 4420,
    -1955)), 1, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0259 : BasePool := (.leaf ⟨((-4709, 1088, -340), (-1088,
    -3859, 2720), (340, 2720, 3995)),
    4, 1, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0260 : BasePool := (.node gPool1p1_pool1Part0258
    gPool1p1_pool1Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0261 : BasePool := (.node gPool1p1_pool1Part0257
    gPool1p1_pool1Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0262 : BasePool := (.leaf ⟨((-2945, -2090, 3230), (-1102,
    -3439, -3230), (3686,
    -2698, 1615)), 2, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0263 : BasePool := (.leaf ⟨((1615, -4370, -1330), (4522,
    1729,
    -190), (646, -1178,
    4655)), 2, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0264 : BasePool := (.node gPool1p1_pool1Part0262
    gPool1p1_pool1Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0265 : BasePool := (.leaf ⟨((4655, 190, -1330), (950,
    -3857,
    2774), (-950, -2926,
    -3743)), 3, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0266 : BasePool := (.leaf ⟨((95, -950, -4750), (-4370,
    2033,
    -494), (2090, 4294, -817)),
    3, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0267 : BasePool := (.node gPool1p1_pool1Part0265
    gPool1p1_pool1Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0268 : BasePool := (.node gPool1p1_pool1Part0264
    gPool1p1_pool1Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0269 : BasePool := (.node gPool1p1_pool1Part0261
    gPool1p1_pool1Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0270 : BasePool := (.leaf ⟨((2945, -3230, -2090), (-2090,
    -3553, 2546),
    (-3230, -646, -3553)), 4, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0271 : BasePool := (.leaf ⟨((-1615, 646, 4522), (1330,
    4655,
    -190), (-4370,
    1178, -1729)), 4, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0272 : BasePool := (.node gPool1p1_pool1Part0270
    gPool1p1_pool1Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0273 : BasePool := (.leaf ⟨((-2669, 3808, -1360), (3808,
    1819,
    -2380),
    (-1360, -2380, -3995)), 2, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0274 : BasePool := (.leaf ⟨((-3995, -2516, 1088), (-340,
    2363,
    4216),
    (-2720, 3400, -2125)), 2, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0275 : BasePool := (.node gPool1p1_pool1Part0273
    gPool1p1_pool1Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0276 : BasePool := (.node gPool1p1_pool1Part0272
    gPool1p1_pool1Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0277 : BasePool := (.leaf ⟨((595, 4216, 2312), (4760, -187,
    -884), (-680, 2380, -4165)), 2, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0278 : BasePool := (.leaf ⟨((3995, 2720, 340), (2720,
    -3859,
    -1088),
    (-340, 1088, -4709)), 2, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0279 : BasePool := (.node gPool1p1_pool1Part0277
    gPool1p1_pool1Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0280 : BasePool := (.leaf ⟨((3995, 340, -2720), (-2516,
    2363,
    -3400),
    (1088, 4216, 2125)), 4, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0281 : BasePool := (.leaf ⟨((1121, -1330, -4522), (-4522,
    -1615, -646),
    (-1330, 4370, -1615)), 1, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0282 : BasePool := (.node gPool1p1_pool1Part0280
    gPool1p1_pool1Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0283 : BasePool := (.node gPool1p1_pool1Part0279
    gPool1p1_pool1Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0284 : BasePool := (.node gPool1p1_pool1Part0276
    gPool1p1_pool1Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0285 : BasePool := (.node gPool1p1_pool1Part0269
    gPool1p1_pool1Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0286 : BasePool := (.leaf ⟨((-95, -2090,
    -4370), (-418, -4351, 2090), (-4826, 418, -95)), 1, 4, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0287 : BasePool := (.leaf ⟨((2945, 2090, -3230),
    (3230, -3553, 646), (-2090, -2546, -3553)), 2, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0288 : BasePool := (.node gPool1p1_pool1Part0286
    gPool1p1_pool1Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0289 : BasePool := (.leaf ⟨((-4465, -1862,
    -266), (-1330, 2641, 3838), (-1330, 3610, -2945)), 4, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0290 : BasePool := (.leaf ⟨((-4573, -1564,
    -340), (-340, 1955, -4420), (1564, -4148, -1955)), 1, 1, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0291 : BasePool := (.node gPool1p1_pool1Part0289
    gPool1p1_pool1Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0292 : BasePool := (.node gPool1p1_pool1Part0288
    gPool1p1_pool1Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0293 : BasePool := (.leaf ⟨((-2363, 4216, 340), (-3400,
    -2125,
    2720), (2516, 1088, 3995)), 1, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0294 : BasePool := (.leaf ⟨((-2669,
    -2720, 2992), (2720, 1445, 3740), (-2992, 3740, 731)), 1, 3, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0295 : BasePool := (.node gPool1p1_pool1Part0293
    gPool1p1_pool1Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0296 : BasePool := (.leaf ⟨((595,
    -680, -4760), (-2312, 4165, -884), (4216, 2380, 187)), 1, 3, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0297 : BasePool := (.leaf ⟨((3995, 2720,
    340), (1088, -2125, 4216), (2516, -3400, -2363)), 2, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0298 : BasePool := (.node gPool1p1_pool1Part0296
    gPool1p1_pool1Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0299 : BasePool := (.node gPool1p1_pool1Part0295
    gPool1p1_pool1Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0300 : BasePool := (.node gPool1p1_pool1Part0292
    gPool1p1_pool1Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0301 : BasePool := (.leaf ⟨((3995, 1360, 2380), (-1904,
    4403,
    680), (-1972, -1496, 4165)), 4, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0302 : BasePool := (.leaf ⟨((4403,
    -1496, 1360), (-680, -4165, -2380), (1904, 1972, -3995)), 4, 1, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0303 : BasePool := (.node gPool1p1_pool1Part0301
    gPool1p1_pool1Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0304 : BasePool := (.leaf ⟨((-95,
    3610, 3230), (4750, 703, -646), (-950, 3154, -3553)), 2, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0305 : BasePool := (.leaf ⟨((3743, 1330,
    -2774), (950, -4655, -950), (-2926, 190, -3857)), 4, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0306 : BasePool := (.node gPool1p1_pool1Part0304
    gPool1p1_pool1Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0307 : BasePool := (.node gPool1p1_pool1Part0303
    gPool1p1_pool1Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0308 : BasePool := (.leaf ⟨((-703, 3154, 3610), (-646,
    3553,
    -3230), (-4750, -950, -95)), 4, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0309 : BasePool := (.leaf ⟨((1955,
    -340, -4420), (-1564, -4573, -340), (-4148, 1564, -1955)), 1, 4, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0310 : BasePool := (.node gPool1p1_pool1Part0308
    gPool1p1_pool1Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0311 : BasePool := (.leaf ⟨((-2125, -136, 4352), (3400,
    -3077,
    1564), (2720, 3740, 1445)), 1, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0312 : BasePool := (.leaf ⟨((1955,
    -2380, -3740), (-3332, -3485, 476), (-2924, 2380, -3043)), 2, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0313 : BasePool := (.node gPool1p1_pool1Part0311
    gPool1p1_pool1Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0314 : BasePool := (.node gPool1p1_pool1Part0310
    gPool1p1_pool1Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0315 : BasePool := (.node gPool1p1_pool1Part0307
    gPool1p1_pool1Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0316 : BasePool := (.node gPool1p1_pool1Part0300
    gPool1p1_pool1Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0317 : BasePool := (.node gPool1p1_pool1Part0285
    gPool1p1_pool1Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0318 : BasePool := (.leaf ⟨((3995, -1360, 2380), (1360,
    -2669,
    -3808), (2380, 3808, -1819)),
    2, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0319 : BasePool := (.leaf ⟨((4403, 1904, 680), (-1360,
    3995,
    -2380), (-1496, 1972, 4165)), 1, 1, 0,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0320 : BasePool := (.node gPool1p1_pool1Part0318
    gPool1p1_pool1Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0321 : BasePool := (.leaf ⟨((731, -3740, -2992), (3740,
    -1445,
    2720), (-2992, -2720, 2669)), 3, 2,
    0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0322 : BasePool := (.leaf ⟨((3043, -2380, 2924), (-476,
    3485,
    3332), (-3740, -2380, 1955)), 4, 2, 0,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0323 : BasePool := (.node gPool1p1_pool1Part0321
    gPool1p1_pool1Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0324 : BasePool := (.node gPool1p1_pool1Part0320
    gPool1p1_pool1Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0325 : BasePool := (.leaf ⟨((901, -4420, -1768), (-4420,
    -1445, 1360), (-1768, 1360,
    -4301)), 4, 3, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0326 : BasePool := (.leaf ⟨((2175, -4050, -1530), (3150,
    2655,
    -2550), (2970, 150, 3825)),
    0, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0327 : BasePool := (.node gPool1p1_pool1Part0325
    gPool1p1_pool1Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0328 : BasePool := (.leaf ⟨((3857, -2926, -190), (2774,
    3743,
    -1330), (950, 950, 4655)), 1,
    4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0329 : BasePool := (.leaf ⟨((3857, 2774, 950), (2926,
    -3743,
    -950), (190, 1330, -4655)), 1, 4, 15,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0330 : BasePool := (.node gPool1p1_pool1Part0328
    gPool1p1_pool1Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0331 : BasePool := (.node gPool1p1_pool1Part0327
    gPool1p1_pool1Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0332 : BasePool := (.node gPool1p1_pool1Part0324
    gPool1p1_pool1Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0333 : BasePool := (.leaf ⟨((-1445, -2720, 3740), (2720,
    2669,
    2992), (-3740, 2992,
    731)), 2, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0334 : BasePool := (.leaf ⟨((3995, 1360, -2380), (-1360,
    -2669, -3808), (-2380, 3808,
    -1819)), 3, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0335 : BasePool := (.node gPool1p1_pool1Part0333
    gPool1p1_pool1Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0336 : BasePool := (.leaf ⟨((3105, -2070, -3090), (810,
    4305,
    -2070), (3630, 810,
    3105)), 0, 0, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0337 : BasePool := (.leaf ⟨((3553, -2090, 2546), (-3230,
    -2945, 2090), (646, -3230,
    -3553)), 2, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0338 : BasePool := (.node gPool1p1_pool1Part0336
    gPool1p1_pool1Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0339 : BasePool := (.node gPool1p1_pool1Part0335
    gPool1p1_pool1Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0340 : BasePool := (.leaf ⟨((2945, -3610, 1330), (-1330,
    -2527, -3914),
    (3610, 2014, -2527)), 2, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0341 : BasePool := (.leaf ⟨((-2527, 3914, -1330), (2014,
    2527,
    3610), (3610,
    1330, -2945)), 1, 1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0342 : BasePool := (.node gPool1p1_pool1Part0340
    gPool1p1_pool1Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0343 : BasePool := (.leaf ⟨((-2641, 1862, -3610), (1330,
    4465,
    1330), (3838,
    -266, -2945)), 1, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0344 : BasePool := (.leaf ⟨((-4351, -418, 2090), (-2090,
    -95,
    -4370), (418, -4826,
    -95)), 1, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0345 : BasePool := (.node gPool1p1_pool1Part0343
    gPool1p1_pool1Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0346 : BasePool := (.node gPool1p1_pool1Part0342
    gPool1p1_pool1Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0347 : BasePool := (.node gPool1p1_pool1Part0339
    gPool1p1_pool1Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0348 : BasePool := (.node gPool1p1_pool1Part0332
    gPool1p1_pool1Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0349 : BasePool := (.leaf ⟨((3995, 1088, -2516), (2720,
    -2125, 3400), (-340, -4216, -2363)), 2, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0350 : BasePool := (.leaf ⟨((-3077, -3400, 1564), (136,
    -2125,
    -4352), (3740, -2720, 1445)), 3, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0351 : BasePool := (.node gPool1p1_pool1Part0349
    gPool1p1_pool1Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0352 : BasePool := (.leaf ⟨((3995, -2720, -340), (-1088,
    -2125, 4216), (-2516, -3400, -2363)), 3, 2, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0353 : BasePool := (.leaf ⟨((-1955, 3332, -2924), (-2380,
    -3485, -2380), (-3740, 476, 3043)), 3, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0354 : BasePool := (.node gPool1p1_pool1Part0352
    gPool1p1_pool1Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0355 : BasePool := (.node gPool1p1_pool1Part0351
    gPool1p1_pool1Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0356 : BasePool := (.leaf ⟨((-3995, 2516,
    -1088), (340, 2363, 4216), (2720, 3400, -2125)), 3, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0357 : BasePool := (.leaf ⟨((1955, 2380, -3740),
    (3332, -3485, -476), (-2924, -2380, -3043)), 4, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0358 : BasePool := (.node gPool1p1_pool1Part0356
    gPool1p1_pool1Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0359 : BasePool := (.leaf ⟨((-605, -1460,
    -4580), (-4660, -955, 920), (-1180, 4520, -1285)), 1, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0360 : BasePool := (.leaf ⟨((-2765, -880, 3880),
    (-3920, -205, -2840), (680, -4760, -595)), 3, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0361 : BasePool := (.node gPool1p1_pool1Part0359
    gPool1p1_pool1Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0362 : BasePool := (.node gPool1p1_pool1Part0358
    gPool1p1_pool1Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0363 : BasePool := (.node gPool1p1_pool1Part0355
    gPool1p1_pool1Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0364 : BasePool := (.leaf ⟨((3355, -3220, -1360), (2380,
    3485,
    -2380), (2560, 980, 3995)), 4, 0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0365 : BasePool := (.leaf ⟨((-4445,
    -1660, 980), (740, 805, 4720), (-1780, 4480, -485)), 4, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0366 : BasePool := (.node gPool1p1_pool1Part0364
    gPool1p1_pool1Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0367 : BasePool := (.leaf ⟨((-205,
    4840, -80), (-3560, -205, -3280), (-3280, -80, 3565)), 4, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0368 : BasePool := (.leaf ⟨((-4645, 880,
    1060), (320, 4315, -2180), (-1340, -2020, -4195)), 4, 0, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0369 : BasePool := (.node gPool1p1_pool1Part0367
    gPool1p1_pool1Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0370 : BasePool := (.node gPool1p1_pool1Part0366
    gPool1p1_pool1Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0371 : BasePool := (.leaf ⟨((4795, -460, -520), (140, 4195,
    -2420), (680, 2380, 4165)), 4, 0, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0372 : BasePool := (.leaf ⟨((2125,
    -3400, 2720), (4280, 1075, -2000), (800, 3280, 3475)), 4, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0373 : BasePool := (.node gPool1p1_pool1Part0371
    gPool1p1_pool1Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0374 : BasePool := (.leaf ⟨((1955,
    -2180, -3860), (-4420, -635, -1880), (340, 4280, -2245)), 4, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0375 : BasePool := (.leaf ⟨((1445,
    -1360, -4420), (-4160, -2405, -620), (-2020, 3980, -1885)), 1, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0376 : BasePool := (.node gPool1p1_pool1Part0374
    gPool1p1_pool1Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0377 : BasePool := (.node gPool1p1_pool1Part0373
    gPool1p1_pool1Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0378 : BasePool := (.node gPool1p1_pool1Part0370
    gPool1p1_pool1Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0379 : BasePool := (.node gPool1p1_pool1Part0363
    gPool1p1_pool1Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0380 : BasePool := (.node gPool1p1_pool1Part0348
    gPool1p1_pool1Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0381 : BasePool := (.node gPool1p1_pool1Part0317
    gPool1p1_pool1Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0382 : BasePool := (.leaf ⟨((2395, -3920, 1540), (1120,
    -1115,
    -4580), (4060, 2620,
    355)), 1, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0383 : BasePool := (.leaf ⟨((-3805, 1460, -2620), (-340,
    3995,
    2720), (2980, 2320, -3035)),
    1, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0384 : BasePool := (.node gPool1p1_pool1Part0382
    gPool1p1_pool1Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0385 : BasePool := (.leaf ⟨((-4645, -1060, -880), (-1340,
    4195, 2020), (320, 2180, -4315)),
    1, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0386 : BasePool := (.leaf ⟨((2995, -3080, -2240), (3080,
    3635,
    -880), (2240, -880, 4205)), 1, 0,
    14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0387 : BasePool := (.node gPool1p1_pool1Part0385
    gPool1p1_pool1Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0388 : BasePool := (.node gPool1p1_pool1Part0384
    gPool1p1_pool1Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0389 : BasePool := (.leaf ⟨((3995, -2740, 80), (340, 355,
    -4820), (2720, 3980, 485)), 1,
    0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0390 : BasePool := (.leaf ⟨((3995, -2560, 980), (1360,
    3355,
    3220), (-2380, -2380, 3485)), 1, 0, 18,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0391 : BasePool := (.node gPool1p1_pool1Part0389
    gPool1p1_pool1Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0392 : BasePool := (.leaf ⟨((-2125, 4280, 800), (3400,
    1075,
    3280), (2720, 2000, -3475)), 1, 0, 18,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0393 : BasePool := (.leaf ⟨((845, -4480, -1640), (320,
    1715,
    -4520), (4760, 680, 595)), 2, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0394 : BasePool := (.node gPool1p1_pool1Part0392
    gPool1p1_pool1Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0395 : BasePool := (.node gPool1p1_pool1Part0391
    gPool1p1_pool1Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0396 : BasePool := (.node gPool1p1_pool1Part0388
    gPool1p1_pool1Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0397 : BasePool := (.leaf ⟨((1075, -200, -4720), (-1720,
    -4525, -200), (-4400, 1720,
    -1075)), 2, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0398 : BasePool := (.leaf ⟨((-2725, 2300, 3280), (-220,
    3875,
    -2900), (-4000, -1780,
    -2075)), 2, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0399 : BasePool := (.node gPool1p1_pool1Part0397
    gPool1p1_pool1Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0400 : BasePool := (.leaf ⟨((-595, 4760, -680), (2840,
    -205,
    -3920), (-3880,
    -880, -2765)), 2, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0401 : BasePool := (.leaf ⟨((2075, 1780, -4000), (2900,
    -3875,
    -220), (-3280,
    -2300, -2725)), 3, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0402 : BasePool := (.node gPool1p1_pool1Part0400
    gPool1p1_pool1Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0403 : BasePool := (.node gPool1p1_pool1Part0399
    gPool1p1_pool1Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0404 : BasePool := (.leaf ⟨((3565, -2320, 2320), (-2320,
    -4205,
    -640), (2320, -640, -4205)), 3, 0, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0405 : BasePool := (.leaf ⟨((2395, -1540, -3920), (-4060,
    355,
    -2620),
    (1120, 4580, -1115)), 3, 0, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0406 : BasePool := (.node gPool1p1_pool1Part0404
    gPool1p1_pool1Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0407 : BasePool := (.leaf ⟨((4475, -1220, 1400), (-700,
    2275,
    4220),
    (-1720, -4100, 1925)), 3, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0408 : BasePool := (.leaf ⟨((-2915, 620, 3820), (-3020,
    -3355,
    -1760),
    (2420, -3440, 2405)), 3, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0409 : BasePool := (.node gPool1p1_pool1Part0407
    gPool1p1_pool1Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0410 : BasePool := (.node gPool1p1_pool1Part0406
    gPool1p1_pool1Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0411 : BasePool := (.node gPool1p1_pool1Part0403
    gPool1p1_pool1Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0412 : BasePool := (.node gPool1p1_pool1Part0396
    gPool1p1_pool1Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0413 : BasePool := (.leaf ⟨((-4645, 1060,
    -880), (1340, 4195, -2020), (320, -2180, -4315)), 3, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0414 : BasePool := (.leaf ⟨((4165, 680, -2380),
    (1720, 2555, 3740), (1780, -4060, 1955)), 4, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0415 : BasePool := (.node gPool1p1_pool1Part0413
    gPool1p1_pool1Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0416 : BasePool := (.leaf ⟨((-2995, 3640, 1120),
    (-3640, -3155, 520), (1120, -520, 4685)), 4, 0, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0417 : BasePool := (.leaf ⟨((3155, 3160, -1880), (3560,
    -3245, 520), (-920, -1720, -4435)), 4, 0, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0418 : BasePool := (.node gPool1p1_pool1Part0416
    gPool1p1_pool1Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0419 : BasePool := (.node gPool1p1_pool1Part0415
    gPool1p1_pool1Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0420 : BasePool := (.leaf ⟨((3635, -3080, 880),
    (3080, 2995, -2240), (880, 2240, 4205)), 4, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0421 : BasePool := (.leaf ⟨((4645, 1360, 220), (-640,
    1445, 4580), (1220, -4420, 1565)), 1, 0, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0422 : BasePool := (.node gPool1p1_pool1Part0420
    gPool1p1_pool1Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0423 : BasePool := (.leaf ⟨((2555, 680, -4060), (-1720,
    -4165, -1780), (-3740, 2380, -1955)), 1, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0424 : BasePool := (.leaf ⟨((-2275, 4100, 1220), (-4220,
    -1925, -1400), (-700, -1720, 4475)), 1, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0425 : BasePool := (.node gPool1p1_pool1Part0423
    gPool1p1_pool1Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0426 : BasePool := (.node gPool1p1_pool1Part0422
    gPool1p1_pool1Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0427 : BasePool := (.node gPool1p1_pool1Part0419
    gPool1p1_pool1Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0428 : BasePool := (.leaf ⟨((2125,
    -2720, -3400), (-4000, 275, -2720), (1720, 4000, -2125)), 2, 0, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0429 : BasePool := (.leaf ⟨((-4795, 140,
    -680), (460, 4195, -2380), (520, -2420, -4165)), 2, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0430 : BasePool := (.node gPool1p1_pool1Part0428
    gPool1p1_pool1Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0431 : BasePool := (.leaf ⟨((2405, -1360,
    -3980), (4160, 1445, 2020), (620, -4420, 1885)), 2, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0432 : BasePool := (.leaf ⟨((-1925, 1720, 4100),
    (1400, 4475, -1220), (-4220, 700, -2275)), 2, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0433 : BasePool := (.node gPool1p1_pool1Part0431
    gPool1p1_pool1Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0434 : BasePool := (.node gPool1p1_pool1Part0430
    gPool1p1_pool1Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0435 : BasePool := (.leaf ⟨((4645, -320,
    1340), (-880, -4315, 2020), (1060, -2180, -4195)), 2, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0436 : BasePool := (.leaf ⟨((-1915, 4280, -1220),
    (3880, 955, -2740), (-2180, -2060, -3805)), 2, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0437 : BasePool := (.node gPool1p1_pool1Part0435
    gPool1p1_pool1Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0438 : BasePool := (.leaf ⟨((-3805, -2620,
    -1460), (2980, -3035, -2320), (340, -2720, 3995)), 2, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0439 : BasePool := (.leaf ⟨((-3805, 2060,
    -2180), (2740, 955, -3880), (-1220, -4280, -1915)), 2, 0, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0440 : BasePool := (.node gPool1p1_pool1Part0438
    gPool1p1_pool1Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0441 : BasePool := (.node gPool1p1_pool1Part0437
    gPool1p1_pool1Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0442 : BasePool := (.node gPool1p1_pool1Part0434
    gPool1p1_pool1Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0443 : BasePool := (.node gPool1p1_pool1Part0427
    gPool1p1_pool1Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0444 : BasePool := (.node gPool1p1_pool1Part0412
    gPool1p1_pool1Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0445 : BasePool := (.leaf ⟨((-1715, 680, 4480), (-4520,
    -595,
    -1640), (320, -4760, 845)), 3, 0, 2,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0446 : BasePool := (.leaf ⟨((-4475, -1720, 700), (-1400,
    1925,
    -4220), (1220, -4100, -2275)), 3, 0, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0447 : BasePool := (.node gPool1p1_pool1Part0445
    gPool1p1_pool1Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0448 : BasePool := (.leaf ⟨((-355, 1540, 4580), (-4060,
    2395,
    -1120), (-2620, -3920, 1115)), 3, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0449 : BasePool := (.leaf ⟨((-4525, 1720, 200), (200, 1075,
    -4720), (-1720, -4400, -1075)), 3, 0, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0450 : BasePool := (.node gPool1p1_pool1Part0448
    gPool1p1_pool1Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0451 : BasePool := (.node gPool1p1_pool1Part0447
    gPool1p1_pool1Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0452 : BasePool := (.leaf ⟨((-4165, 2380, -680), (-1780,
    -1955, 4060), (1720, 3740, 2555)), 4, 0,
    2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0453 : BasePool := (.leaf ⟨((3155, 3400, -1400), (1400,
    595,
    4600), (3400, -3400, -595)), 4, 0, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0454 : BasePool := (.node gPool1p1_pool1Part0452
    gPool1p1_pool1Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0455 : BasePool := (.leaf ⟨((605, -3740, -3020), (-4540,
    -1445, 880), (-1580, 2720, -3685)), 4, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0456 : BasePool := (.leaf ⟨((4195, -2020, 1340), (-2180,
    -4315, 320), (1060, -880, -4645)), 4, 0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0457 : BasePool := (.node gPool1p1_pool1Part0455
    gPool1p1_pool1Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0458 : BasePool := (.node gPool1p1_pool1Part0454
    gPool1p1_pool1Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0459 : BasePool := (.node gPool1p1_pool1Part0451
    gPool1p1_pool1Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0460 : BasePool := (.leaf ⟨((4165, -2380, 680), (2420,
    4195,
    -140), (-520, 460, 4795)), 4,
    0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0461 : BasePool := (.leaf ⟨((3565, -2320, -2320), (-2320,
    -4205, 640), (-2320, 640, -4205)), 4, 0, 8,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0462 : BasePool := (.node gPool1p1_pool1Part0460
    gPool1p1_pool1Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0463 : BasePool := (.leaf ⟨((-485, -4480, -1780), (4720,
    -805,
    740), (-980, -1660, 4445)), 4, 0, 12,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0464 : BasePool := (.leaf ⟨((-3995, -1360, -2380), (-2240,
    -805, 4220), (-1580, 4580, 35)), 4, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0465 : BasePool := (.node gPool1p1_pool1Part0463
    gPool1p1_pool1Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0466 : BasePool := (.node gPool1p1_pool1Part0462
    gPool1p1_pool1Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0467 : BasePool := (.leaf ⟨((3995, 2560, -980), (-1360,
    3355,
    3220), (2380, -2380, 3485)), 4, 0,
    18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0468 : BasePool := (.leaf ⟨((3995, -1460, 2320), (-340,
    3805,
    2980), (-2720, -2620, 3035)), 4, 0, 18,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0469 : BasePool := (.node gPool1p1_pool1Part0467
    gPool1p1_pool1Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0470 : BasePool := (.leaf ⟨((-3519, 2958, -1530), (3258,
    3519,
    -690), (690, -1530, -4545)), 0, 1, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0471 : BasePool := (.leaf ⟨((4671, 1278, -150), (822,
    -2529,
    4050), (990, -3930, -2655)), 0, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0472 : BasePool := (.node gPool1p1_pool1Part0470
    gPool1p1_pool1Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0473 : BasePool := (.node gPool1p1_pool1Part0469
    gPool1p1_pool1Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0474 : BasePool := (.node gPool1p1_pool1Part0466
    gPool1p1_pool1Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0475 : BasePool := (.node gPool1p1_pool1Part0459
    gPool1p1_pool1Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0476 : BasePool := (.leaf ⟨((3201, 1818, -3150), (3582,
    -849,
    3150), (630, -4410,
    -1905)), 0, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0477 : BasePool := (.leaf ⟨((927, -3714, -2970), (-810,
    -3105,
    3630), (-4686, -198,
    -1215)), 0, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0478 : BasePool := (.node gPool1p1_pool1Part0476
    gPool1p1_pool1Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0479 : BasePool := (.leaf ⟨((3519, -2958, 1530), (1242,
    3231,
    3390), (-3090,
    -2070, 3105)), 0, 1, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0480 : BasePool := (.leaf ⟨((1071, -4122, -2310), (1122,
    -2079, 4230), (-4590,
    -1470, 495)), 0, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0481 : BasePool := (.node gPool1p1_pool1Part0479
    gPool1p1_pool1Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0482 : BasePool := (.node gPool1p1_pool1Part0478
    gPool1p1_pool1Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0483 : BasePool := (.leaf ⟨((-1377, 3414, 3150), (4590,
    495,
    1470),
    (714, 3402, -3375)), 0, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0484 : BasePool := (.leaf ⟨((-1215, 3630, 2970), (198,
    3105,
    -3714), (-4686,
    -810, -927)), 0, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0485 : BasePool := (.node gPool1p1_pool1Part0483
    gPool1p1_pool1Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0486 : BasePool := (.leaf ⟨((-849, 4410, -1818), (-3150,
    -1905, -3150),
    (-3582, 630, 3201)), 0, 3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0487 : BasePool := (.leaf ⟨((3441, -2790, 1962), (-3330,
    -2145, 2790), (-738,
    -3330, -3441)), 0, 3, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0488 : BasePool := (.node gPool1p1_pool1Part0486
    gPool1p1_pool1Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0489 : BasePool := (.node gPool1p1_pool1Part0485
    gPool1p1_pool1Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0490 : BasePool := (.node gPool1p1_pool1Part0482
    gPool1p1_pool1Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0491 : BasePool := (.leaf ⟨((-1377, 4590, -714), (714,
    945, 4698), (4590, 1230, -945)), 0, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0492 : BasePool := (.leaf ⟨((3969, 2658, -810), (2358,
    -3969,
    -1470), (-1470, 810, -4545)), 0, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0493 : BasePool := (.node gPool1p1_pool1Part0491
    gPool1p1_pool1Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0494 : BasePool := (.leaf ⟨((-4335, 1530, -1530), (1746,
    4497,
    -450), (1278, -954, -4575)), 0, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0495 : BasePool := (.leaf ⟨((3969, 2358, -1470), (2658,
    -3969,
    810),
    (-810, -1470, -4545)), 0, 4, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0496 : BasePool := (.node gPool1p1_pool1Part0494
    gPool1p1_pool1Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0497 : BasePool := (.node gPool1p1_pool1Part0493
    gPool1p1_pool1Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0498 : BasePool := (.leaf ⟨((945, -4410, 1770), (-4146,
    -1647, -1890), (2322, -1146, -4095)), 0, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0499 : BasePool := (.leaf ⟨((-4305, 810, -2070), (-1890,
    1041, 4338), (1170, 4662, -609)), 0, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0500 : BasePool := (.node gPool1p1_pool1Part0498
    gPool1p1_pool1Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0501 : BasePool := (.leaf ⟨((3825, 2958, 306), (2970,
    -3825, -150), (150, 306, -4833)), 0, 6, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0502 : BasePool := (.leaf ⟨((-2655, 3150, 2550), (2550,
    -1071,
    3978), (3150, 3522, -1071)), 0, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0503 : BasePool := (.node gPool1p1_pool1Part0501
    gPool1p1_pool1Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0504 : BasePool := (.node gPool1p1_pool1Part0500
    gPool1p1_pool1Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0505 : BasePool := (.node gPool1p1_pool1Part0497
    gPool1p1_pool1Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0506 : BasePool := (.node gPool1p1_pool1Part0490
    gPool1p1_pool1Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0507 : BasePool := (.node gPool1p1_pool1Part0475
    gPool1p1_pool1Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0508 : BasePool := (.node gPool1p1_pool1Part0444
    gPool1p1_pool1Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0509 : BasePool := (.node gPool1p1_pool1Part0381
    gPool1p1_pool1Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p1_pool1Part0510 : BasePool := (.node gPool1p1_pool1Part0254
    gPool1p1_pool1Part0509)

/-- Generated certificate root. -/
noncomputable def pool1 : BasePool := gPool1p1_pool1Part0510

theorem pool1_ok : poolValid 17 19 dirs17 dirs19 pool1 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
