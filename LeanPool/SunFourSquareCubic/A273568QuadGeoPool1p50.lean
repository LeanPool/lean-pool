/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p50 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool50` for the quad geo pool1p50 case. -/
noncomputable abbrev gPool1p50_pool50_part_0000 : BasePool := (.leaf ⟨((-3995, -80, 2740), (-1360,
    -4147, -2104), (2380, -2504, 3397)), 1, 6, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0001 : BasePool := (.leaf ⟨((-2149, 1868, 3920), (-2380,
    -4165, 680), (3632, -1624, 2765)), 1, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0002 : BasePool := (.node gPool1p50_pool50_part_0000
    gPool1p50_pool50_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0003 : BasePool := (.leaf ⟨((-3995, -2720, 340), (2560,
    -3917, -1256), (980, -856, 4667)), 1, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0004 : BasePool := (.leaf ⟨((-4061, 2380, -1148), (1148,
    3485,
    3164), (2380, 2380, -3485)), 1, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0005 : BasePool := (.node gPool1p50_pool50_part_0003
    gPool1p50_pool50_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0006 : BasePool := (.node gPool1p50_pool50_part_0002
    gPool1p50_pool50_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0007 : BasePool := (.leaf ⟨((-3973, -2236, 1640), (964,
    1573, 4480), (-2600, 4000, -845)), 1, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0008 : BasePool := (.leaf ⟨((-955, -3532, 3176), (-1460,
    3301,
    3232), (-4520, -320, -1715)), 1, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0009 : BasePool := (.node gPool1p50_pool50_part_0007
    gPool1p50_pool50_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0010 : BasePool := (.leaf ⟨((-1955, 1780, 4060), (-1564,
    3875, -2452), (-4148, -2300, -989)), 1, 2, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0011 : BasePool := (.leaf ⟨((-3875, 1564, 2452), (-1780,
    1955, -4060), (-2300, -4148, -989)), 1, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0012 : BasePool := (.node gPool1p50_pool50_part_0010
    gPool1p50_pool50_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0013 : BasePool := (.node gPool1p50_pool50_part_0009
    gPool1p50_pool50_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0014 : BasePool := (.node gPool1p50_pool50_part_0006
    gPool1p50_pool50_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0015 : BasePool := (.leaf ⟨((-355,
    -196, -4828), (4820, -355, -340), (-340, -4828, 221)), 1, 5, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0016 : BasePool := (.leaf ⟨((-3995, 844,
    2608), (2380, 3355, 2560), (-1360, 3392, -3181)), 1, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0017 : BasePool := (.node gPool1p50_pool50_part_0015
    gPool1p50_pool50_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0018 : BasePool := (.leaf ⟨((-35, -4580,
    1580), (628, -1571, -4540), (4804, 172, 605)), 2, 1, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0019 : BasePool := (.leaf ⟨((2725, -2300, -3280),
    (-3332, 901, -3400), (2224, 4168, -1075)), 2, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0020 : BasePool := (.node gPool1p50_pool50_part_0018
    gPool1p50_pool50_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0021 : BasePool := (.node gPool1p50_pool50_part_0017
    gPool1p50_pool50_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0022 : BasePool := (.leaf ⟨((-2765,
    1624, 3632), (680, -4165, 2380), (3920, 1868, 2149)), 2, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0023 : BasePool := (.leaf ⟨((-3677, -1036,
    2980), (1564, -4573, 340), (2740, 1220, 3805)), 3, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0024 : BasePool := (.node gPool1p50_pool50_part_0022
    gPool1p50_pool50_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0025 : BasePool := (.leaf ⟨((389, -4100,
    2552), (-3652, -1925, -2536), (3160, -1720, -3245)), 3, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0026 : BasePool := (.leaf ⟨((-947, 3896,
    -2720), (2296, -2053, -3740), (-4160, -2020, -1445)), 3, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0027 : BasePool := (.node gPool1p50_pool50_part_0025
    gPool1p50_pool50_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0028 : BasePool := (.node gPool1p50_pool50_part_0024
    gPool1p50_pool50_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0029 : BasePool := (.node gPool1p50_pool50_part_0021
    gPool1p50_pool50_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0030 : BasePool := (.node gPool1p50_pool50_part_0014
    gPool1p50_pool50_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0031 : BasePool := (.leaf ⟨((-955, 4216, -2188), (-3880,
    595, 2840), (2740, 2312, 3259)), 3, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0032 : BasePool := (.leaf ⟨((1075, -4168, 2224), (3400,
    -901, -3332), (3280, 2300, 2725)), 3, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0033 : BasePool := (.node gPool1p50_pool50_part_0031
    gPool1p50_pool50_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0034 : BasePool := (.leaf ⟨((-635, -4420, -1880), (-2116,
    -1445, 4112), (-4312, 1360, -1741)), 3, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0035 : BasePool := (.leaf ⟨((-595, 3880, 2840), (-3400,
    -2363, 2516), (3400, -1684, 3013)), 3, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0036 : BasePool := (.node gPool1p50_pool50_part_0034
    gPool1p50_pool50_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0037 : BasePool := (.node gPool1p50_pool50_part_0033
    gPool1p50_pool50_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0038 : BasePool := (.leaf ⟨((2149, 1868, -3920), (2380,
    -4165, -680), (-3632, -1624, -2765)), 3, 4,
    15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0039 : BasePool := (.leaf ⟨((-35, -4844, -92), (-3620,
    -35,
    3220), (-3220, 92, -3619)), 1, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0040 : BasePool := (.node gPool1p50_pool50_part_0038
    gPool1p50_pool50_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0041 : BasePool := (.leaf ⟨((-955, 1460, 4520), (-2060,
    4027, -1736), (-4280, -2264, -173)), 1, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0042 : BasePool := (.leaf ⟨((-163, 4540, -1684), (-4660,
    -605, -1180), (-1316, 1580, 4387)), 3, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0043 : BasePool := (.node gPool1p50_pool50_part_0041
    gPool1p50_pool50_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0044 : BasePool := (.node gPool1p50_pool50_part_0040
    gPool1p50_pool50_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0045 : BasePool := (.node gPool1p50_pool50_part_0037
    gPool1p50_pool50_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0046 : BasePool := (.leaf ⟨((3973, -2236, -1640), (-964,
    1573, -4480), (2600, 4000, 845)),
    3, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0047 : BasePool := (.leaf ⟨((-3685, 2720, 1580), (-2944,
    -2125, -3208), (-1108, -3400, 3269)), 1,
    3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0048 : BasePool := (.node gPool1p50_pool50_part_0046
    gPool1p50_pool50_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0049 : BasePool := (.leaf ⟨((-595, 56, 4808), (-680,
    4795,
    -140), (-4760, -692, -581)), 1, 5,
    17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0050 : BasePool := (.leaf ⟨((3485, 1988, -2716), (2380,
    1309, 4012), (2380, -4220, -35)), 1, 5, 17,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0051 : BasePool := (.node gPool1p50_pool50_part_0049
    gPool1p50_pool50_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0052 : BasePool := (.node gPool1p50_pool50_part_0048
    gPool1p50_pool50_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0053 : BasePool := (.leaf ⟨((3155, 3656, 392), (920,
    -1285,
    4580), (3560, -2908, -1531)), 1,
    6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0054 : BasePool := (.leaf ⟨((-595, 2312, -4216), (-1640,
    -4091, -2012), (-4520, 1180, 1285)), 1, 6, 6,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0055 : BasePool := (.node gPool1p50_pool50_part_0053
    gPool1p50_pool50_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0056 : BasePool := (.leaf ⟨((-4205, 880, 2240), (-1264,
    -4645, -548), (2048, -1060, 4261)), 2, 3, 5,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0057 : BasePool := (.leaf ⟨((-485, -4364, 2048), (-1780,
    2075, 4000), (-4480, -352, -1811)), 2, 5, 15,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0058 : BasePool := (.node gPool1p50_pool50_part_0056
    gPool1p50_pool50_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0059 : BasePool := (.node gPool1p50_pool50_part_0055
    gPool1p50_pool50_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0060 : BasePool := (.node gPool1p50_pool50_part_0052
    gPool1p50_pool50_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0061 : BasePool := (.node gPool1p50_pool50_part_0045
    gPool1p50_pool50_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0062 : BasePool := (.node gPool1p50_pool50_part_0030
    gPool1p50_pool50_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0063 : BasePool := (.leaf ⟨((1445, -2236, 4048), (-4420,
    -1915,
    520), (1360, -3848, -2611)), 2, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0064 : BasePool := (.leaf ⟨((749, 2368, 4160), (4160,
    -2405,
    620),
    (2368, 3476, -2405)), 3, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0065 : BasePool := (.node gPool1p50_pool50_part_0063
    gPool1p50_pool50_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0066 : BasePool := (.leaf ⟨((-571, 3628, -3160), (3860,
    2245, 1880),
    (2872, -2296, -3155)), 3, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0067 : BasePool := (.leaf ⟨((4685, 520, -1120), (-1208,
    1019, -4580), (-256,
    4708, 1115)), 3, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0068 : BasePool := (.node gPool1p50_pool50_part_0066
    gPool1p50_pool50_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0069 : BasePool := (.node gPool1p50_pool50_part_0065
    gPool1p50_pool50_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0070 : BasePool := (.leaf ⟨((-3035, -2320, 2980), (3728,
    -1229,
    2840), (-604, 4072, 2555)), 3, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0071 : BasePool := (.leaf ⟨((2405, -2420, 3440), (-3700,
    667, 3056),
    (-2000, -4144, -1517)), 3, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0072 : BasePool := (.node gPool1p50_pool50_part_0070
    gPool1p50_pool50_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0073 : BasePool := (.leaf ⟨((205, 3920, -2840), (3280,
    -2203,
    -2804), (-3560, -1804, -2747)), 3, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0074 : BasePool := (.leaf ⟨((-4165, -680, 2380), (-392,
    4781,
    680), (-2444, 392, -4165)), 4, 4, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0075 : BasePool := (.node gPool1p50_pool50_part_0073
    gPool1p50_pool50_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0076 : BasePool := (.node gPool1p50_pool50_part_0072
    gPool1p50_pool50_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0077 : BasePool := (.node gPool1p50_pool50_part_0069
    gPool1p50_pool50_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0078 : BasePool := (.leaf ⟨((-2747, 1496,
    -3700), (-296, 4403, 2000), (3980, 1360, -2405)), 4, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0079 : BasePool := (.leaf ⟨((4573, -1564, -340),
    (-1036, -3677, 2980), (-1220, -2740, -3805)), 4, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0080 : BasePool := (.node gPool1p50_pool50_part_0078
    gPool1p50_pool50_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0081 : BasePool := (.leaf ⟨((-3077, -3364,
    1640), (1564, 773, 4520), (-3400, 3400, 595)), 4, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0082 : BasePool := (.leaf ⟨((2405, 3700, -2000),
    (3980, -2747, -296), (-1360, -1496, -4403)), 4, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0083 : BasePool := (.node gPool1p50_pool50_part_0081
    gPool1p50_pool50_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0084 : BasePool := (.node gPool1p50_pool50_part_0080
    gPool1p50_pool50_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0085 : BasePool := (.leaf ⟨((3355,
    3476, 368), (3220, -2875, -2200), (-1360, 1768, -4301)), 4, 5, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0086 : BasePool := (.leaf ⟨((2875, 1256,
    3692), (-1720, 4525, -200), (-3500, -1192, 3131)), 4, 6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0087 : BasePool := (.node gPool1p50_pool50_part_0085
    gPool1p50_pool50_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0088 : BasePool := (.leaf ⟨((-3375,
    -3402, -714), (1470, -495, -4590), (3150, -3414, 1377)), 0, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0089 : BasePool := (.leaf ⟨((3155, -520,
    -3640), (2600, 3707, 1724), (2600, -3076, 2693)), 1, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0090 : BasePool := (.node gPool1p50_pool50_part_0088
    gPool1p50_pool50_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0091 : BasePool := (.node gPool1p50_pool50_part_0087
    gPool1p50_pool50_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0092 : BasePool := (.node gPool1p50_pool50_part_0084
    gPool1p50_pool50_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0093 : BasePool := (.node gPool1p50_pool50_part_0077
    gPool1p50_pool50_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0094 : BasePool := (.leaf ⟨((-1915, 3224, -3068), (520,
    -3155, -3640), (-4420, -1768, 901)), 2, 5, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0095 : BasePool := (.leaf ⟨((-1507, 3020, 3476), (4580,
    605,
    1460), (476, 3740, -3043)), 1, 3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0096 : BasePool := (.node gPool1p50_pool50_part_0094
    gPool1p50_pool50_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0097 : BasePool := (.leaf ⟨((4645, -956, -992), (1220,
    4475,
    1400), (640, -1592, 4531)), 1, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0098 : BasePool := (.leaf ⟨((37, -3260, 3584), (4420,
    -1445,
    -1360), (1984, 3280, 2963)), 2, 3, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0099 : BasePool := (.node gPool1p50_pool50_part_0097
    gPool1p50_pool50_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0100 : BasePool := (.node gPool1p50_pool50_part_0096
    gPool1p50_pool50_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0101 : BasePool := (.leaf ⟨((4061, -2548, 700), (700,
    2275,
    4220), (-2548, -3436, 2275)), 2, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0102 : BasePool := (.leaf ⟨((3293, -3524, -460), (2924,
    3043, -2380), (2020, 1340, 4195)), 3, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0103 : BasePool := (.node gPool1p50_pool50_part_0101
    gPool1p50_pool50_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0104 : BasePool := (.leaf ⟨((355, 4588, 1516), (-4060,
    -541,
    2588), (2620, -1460, 3805)), 1, 6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0105 : BasePool := (.leaf ⟨((-3421, 140, 3428), (-1628,
    4195, -1796), (-3020, -2420, -2915)), 1, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0106 : BasePool := (.node gPool1p50_pool50_part_0104
    gPool1p50_pool50_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0107 : BasePool := (.node gPool1p50_pool50_part_0103
    gPool1p50_pool50_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0108 : BasePool := (.node gPool1p50_pool50_part_0100
    gPool1p50_pool50_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0109 : BasePool := (.leaf ⟨((-355, -2620, -4060), (3980,
    -2467, 1244), (-2740, -3244, 2333)), 1, 5,
    13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0110 : BasePool := (.leaf ⟨((-4195, 1796, 1628), (-2420,
    -2915, -3020), (-140, -3428, 3421)), 1, 5, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0111 : BasePool := (.node gPool1p50_pool50_part_0109
    gPool1p50_pool50_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0112 : BasePool := (.leaf ⟨((485, 2516, 4112), (980,
    3995,
    -2560), (-4720, 1088, -109)), 1, 6, 2,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0113 : BasePool := (.leaf ⟨((-3077, 3364, 1640), (-1564,
    773, -4520), (-3400, -3400, 595)), 2, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0114 : BasePool := (.node gPool1p50_pool50_part_0112
    gPool1p50_pool50_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0115 : BasePool := (.node gPool1p50_pool50_part_0111
    gPool1p50_pool50_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0116 : BasePool := (.leaf ⟨((1955, -2380, -3740), (-1564,
    -4195, 1852), (-4148, 460, -2461)), 2, 3,
    18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0117 : BasePool := (.leaf ⟨((3245, -520, -3560), (-3560,
    -1157, -3076), (-520, 4676, -1157)), 2, 5, 7,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0118 : BasePool := (.node gPool1p50_pool50_part_0116
    gPool1p50_pool50_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0119 : BasePool := (.leaf ⟨((2245, 1960, -3820), (-4280,
    1363, -1816), (340, 4216, 2363)), 2, 5, 8,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0120 : BasePool := (.leaf ⟨((-1915, 4412, -584), (-1220,
    91,
    4688), (4280, 2000, 1075)), 2, 5, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0121 : BasePool := (.node gPool1p50_pool50_part_0119
    gPool1p50_pool50_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0122 : BasePool := (.node gPool1p50_pool50_part_0118
    gPool1p50_pool50_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0123 : BasePool := (.node gPool1p50_pool50_part_0115
    gPool1p50_pool50_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0124 : BasePool := (.node gPool1p50_pool50_part_0108
    gPool1p50_pool50_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0125 : BasePool := (.node gPool1p50_pool50_part_0093
    gPool1p50_pool50_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0126 : BasePool := (.node gPool1p50_pool50_part_0062
    gPool1p50_pool50_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0127 : BasePool := (.leaf ⟨((2405, -3700, -2000), (-3980,
    -2747, 296),
    (-1360, 1496, -4403)), 2, 6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0128 : BasePool := (.leaf ⟨((349, 3500, -3332), (-4732,
    925,
    476), (980,
    3220, 3485)), 3, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0129 : BasePool := (.node gPool1p50_pool50_part_0127
    gPool1p50_pool50_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0130 : BasePool := (.leaf ⟨((2461, -460, -4148), (-1852,
    4195, -1564), (3740,
    2380, 1955)), 3, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0131 : BasePool := (.leaf ⟨((3293, -740, 3476), (1780,
    4445,
    -740), (-3076, 1780,
    3293)), 3, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0132 : BasePool := (.node gPool1p50_pool50_part_0130
    gPool1p50_pool50_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0133 : BasePool := (.node gPool1p50_pool50_part_0129
    gPool1p50_pool50_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0134 : BasePool := (.leaf ⟨((-1915, 4072, 1796), (4280,
    2221, -472),
    (-1220, 1400, -4475)), 3, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0135 : BasePool := (.leaf ⟨((-3245, 2552, 2536), (3160,
    389,
    3652), (1720,
    4100, -1925)), 3, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0136 : BasePool := (.node gPool1p50_pool50_part_0134
    gPool1p50_pool50_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0137 : BasePool := (.leaf ⟨((-635, -2116, 4312), (4420,
    1445, 1360),
    (-1880, 4112, 1741)), 3, 5, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0138 : BasePool := (.leaf ⟨((955, -4492, -1544), (4660,
    581,
    1192), (-920,
    -1720, 4435)), 3, 6, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0139 : BasePool := (.node gPool1p50_pool50_part_0137
    gPool1p50_pool50_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0140 : BasePool := (.node gPool1p50_pool50_part_0136
    gPool1p50_pool50_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0141 : BasePool := (.node gPool1p50_pool50_part_0133
    gPool1p50_pool50_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0142 : BasePool := (.leaf ⟨((-1819, 3808, 2380), (2240,
    2995,
    -3080), (-3892, -56, -2885)), 4, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0143 : BasePool := (.leaf ⟨((-355, 4060, 2620), (-4588,
    541,
    -1460),
    (-1516, -2588, 3805)), 4, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0144 : BasePool := (.node gPool1p50_pool50_part_0142
    gPool1p50_pool50_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0145 : BasePool := (.leaf ⟨((-493, 976, 4720), (4624,
    -1243,
    740),
    (1360, 4580, -805)), 4, 1, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0146 : BasePool := (.leaf ⟨((1075, -3280, -3400), (4624,
    1445, 68), (968,
    -3260, 3451)), 4, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0147 : BasePool := (.node gPool1p50_pool50_part_0145
    gPool1p50_pool50_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0148 : BasePool := (.node gPool1p50_pool50_part_0144
    gPool1p50_pool50_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0149 : BasePool := (.leaf ⟨((4205, 880, -2240), (-1264,
    4645, -548),
    (2048, 1060, 4261)), 4, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0150 : BasePool := (.leaf ⟨((-1285, 2908, -3656), (-4580,
    -1531, 392), (-920,
    3560, 3155)), 4, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0151 : BasePool := (.node gPool1p50_pool50_part_0149
    gPool1p50_pool50_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0152 : BasePool := (.leaf ⟨((-3035, -604, 3728), (2980,
    2555, 2840), (-2320,
    4072, -1229)), 4, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0153 : BasePool := (.leaf ⟨((-1445, 3740, 2720), (-4580,
    -763, -1384), (-640,
    -2984, 3763)), 4, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0154 : BasePool := (.node gPool1p50_pool50_part_0152
    gPool1p50_pool50_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0155 : BasePool := (.node gPool1p50_pool50_part_0151
    gPool1p50_pool50_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0156 : BasePool := (.node gPool1p50_pool50_part_0148
    gPool1p50_pool50_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0157 : BasePool := (.node gPool1p50_pool50_part_0141
    gPool1p50_pool50_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0158 : BasePool := (.leaf ⟨((-2555, 2980, 2840),
    (3740, 3077, 136), (-1720, 2264, -3923)), 2, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0159 : BasePool := (.leaf ⟨((3917, 2720, -856), (-2560,
    3995, 980), (1256, -340, 4667)), 1, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0160 : BasePool := (.node gPool1p50_pool50_part_0158
    gPool1p50_pool50_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0161 : BasePool := (.leaf ⟨((-805, 740, -4720), (4580,
    -1243, -976), (-1360, -4624, -493)), 1, 6, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0162 : BasePool := (.leaf ⟨((-275, -224, -4832), (2720,
    3995,
    -340), (4000, -2732, -101)), 1, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0163 : BasePool := (.node gPool1p50_pool50_part_0161
    gPool1p50_pool50_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0164 : BasePool := (.node gPool1p50_pool50_part_0160
    gPool1p50_pool50_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0165 : BasePool := (.leaf ⟨((2245, -3220, -2840),
    (3860, 2917, -256), (1880, -2144, 3917)), 3, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0166 : BasePool := (.leaf ⟨((4645, -640, 1220), (992,
    4531, -1400), (-956, 1592, 4475)), 4, 1, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0167 : BasePool := (.node gPool1p50_pool50_part_0165
    gPool1p50_pool50_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0168 : BasePool := (.leaf ⟨((2363, -620, -4184), (340,
    4805, -520), (4216, -40, 2387)), 4, 3, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0169 : BasePool := (.leaf ⟨((2875, -3500, 1720), (-3692,
    -3131,
    -200), (1256, -1192, -4525)), 1, 1, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0170 : BasePool := (.node gPool1p50_pool50_part_0168
    gPool1p50_pool50_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0171 : BasePool := (.node gPool1p50_pool50_part_0167
    gPool1p50_pool50_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0172 : BasePool := (.node gPool1p50_pool50_part_0164
    gPool1p50_pool50_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0173 : BasePool := (.leaf ⟨((-1531, 392,
    4580), (3560, 3155, 920), (-2908, 3656, -1285)), 1, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0174 : BasePool := (.leaf ⟨((-955, 2060, 4280),
    (-1460, 4027, -2264), (-4520, -1736, -173)), 1, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0175 : BasePool := (.node gPool1p50_pool50_part_0173
    gPool1p50_pool50_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0176 : BasePool := (.leaf ⟨((-4645, 1220,
    -640), (220, -1565, -4580), (-1360, -4420, 1445)), 1, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0177 : BasePool := (.leaf ⟨((-1983, 3906,
    -2070), (-4410, -1905, 630), (-306, 2142, 4335)), 0, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0178 : BasePool := (.node gPool1p50_pool50_part_0176
    gPool1p50_pool50_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0179 : BasePool := (.node gPool1p50_pool50_part_0175
    gPool1p50_pool50_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0180 : BasePool := (.leaf ⟨((4253, -796, 2180), (-1804,
    -3997, 2060), (1460, -2620, -3805)), 1, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0181 : BasePool := (.leaf ⟨((-3973, 2600, -964), (1640,
    845,
    -4480), (-2236, -4000, -1573)), 1, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0182 : BasePool := (.node gPool1p50_pool50_part_0180
    gPool1p50_pool50_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0183 : BasePool := (.leaf ⟨((2125, 3400, -2720), (3208,
    -3269, -1580), (-2944, -1108, -3685)), 1, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0184 : BasePool := (.leaf ⟨((-4195, 2180, -1060), (-140,
    -2333, -4244), (-2420, -3644, 2083)), 1, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0185 : BasePool := (.node gPool1p50_pool50_part_0183
    gPool1p50_pool50_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0186 : BasePool := (.node gPool1p50_pool50_part_0182
    gPool1p50_pool50_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0187 : BasePool := (.node gPool1p50_pool50_part_0179
    gPool1p50_pool50_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0188 : BasePool := (.node gPool1p50_pool50_part_0172
    gPool1p50_pool50_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0189 : BasePool := (.node gPool1p50_pool50_part_0157
    gPool1p50_pool50_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0190 : BasePool := (.leaf ⟨((-35, 628, 4804), (4580,
    1571,
    -172), (-1580,
    4540, -605)), 1, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0191 : BasePool := (.leaf ⟨((-3035, 604, -3728), (-2980,
    2555, 2840), (2320, 4072,
    -1229)), 1, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0192 : BasePool := (.node gPool1p50_pool50_part_0190
    gPool1p50_pool50_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0193 : BasePool := (.leaf ⟨((-901, -4540, 1432), (-68,
    -1445, -4624), (4760, -880,
    205)), 2, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0194 : BasePool := (.leaf ⟨((3995, -2380, 1360), (-2740,
    -3397, 2104), (-80, -2504,
    -4147)), 2, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0195 : BasePool := (.node gPool1p50_pool50_part_0193
    gPool1p50_pool50_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0196 : BasePool := (.node gPool1p50_pool50_part_0192
    gPool1p50_pool50_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0197 : BasePool := (.leaf ⟨((-955, -920, -4660), (-3880,
    2893, 224),
    (2740, 3776, -1307)), 3, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0198 : BasePool := (.leaf ⟨((1885, -4396, 772), (-4420,
    -1955, -340), (620,
    -572, -4771)), 3, 5, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0199 : BasePool := (.node gPool1p50_pool50_part_0197
    gPool1p50_pool50_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0200 : BasePool := (.leaf ⟨((-3923, 2840, -136), (-1720,
    -2555, -3740),
    (-2264, -2980, 3077)), 4, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0201 : BasePool := (.leaf ⟨((2917, -256, 3860), (2144,
    -3917, -1880), (3220,
    2840, -2245)), 4, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0202 : BasePool := (.node gPool1p50_pool50_part_0200
    gPool1p50_pool50_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0203 : BasePool := (.node gPool1p50_pool50_part_0199
    gPool1p50_pool50_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0204 : BasePool := (.node gPool1p50_pool50_part_0196
    gPool1p50_pool50_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0205 : BasePool := (.leaf ⟨((2995, 2240, 3080), (-3808,
    1819,
    2380), (-56, -3892, 2885)), 4, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0206 : BasePool := (.leaf ⟨((-1615, -4294, -1558), (3230,
    95, -3610),
    (3230, -2242, 2831)), 1, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0207 : BasePool := (.node gPool1p50_pool50_part_0205
    gPool1p50_pool50_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0208 : BasePool := (.leaf ⟨((-955, -136, 4748), (-4280,
    2125, -800),
    (-2060, -4352, -539)), 1, 6, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0209 : BasePool := (.leaf ⟨((-1377, -3150, -3414), (-714,
    -3375, 3402),
    (-4590, 1470, 495)), 0, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0210 : BasePool := (.node gPool1p50_pool50_part_0208
    gPool1p50_pool50_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0211 : BasePool := (.node gPool1p50_pool50_part_0207
    gPool1p50_pool50_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0212 : BasePool := (.leaf ⟨((-3917, 856, -2720), (1256,
    4667,
    -340), (2560, -980, -3995)), 1, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0213 : BasePool := (.leaf ⟨((2765, 3632, 1624), (-3920,
    2149, 1868),
    (680, -2380, 4165)), 2, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0214 : BasePool := (.node gPool1p50_pool50_part_0212
    gPool1p50_pool50_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0215 : BasePool := (.leaf ⟨((3421, 1628, 3020), (-140,
    -4195, 2420),
    (3428, -1796, -2915)), 4, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0216 : BasePool := (.leaf ⟨((-845, 2600, -4000), (-4760,
    -187, 884), (320,
    4084, 2587)), 4, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0217 : BasePool := (.node gPool1p50_pool50_part_0215
    gPool1p50_pool50_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0218 : BasePool := (.node gPool1p50_pool50_part_0214
    gPool1p50_pool50_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0219 : BasePool := (.node gPool1p50_pool50_part_0211
    gPool1p50_pool50_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0220 : BasePool := (.node gPool1p50_pool50_part_0204
    gPool1p50_pool50_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0221 : BasePool := (.leaf ⟨((2893, 3776, 920), (224,
    -1307, 4660), (3880, -2740, -955)), 4, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0222 : BasePool := (.leaf ⟨((-1309, 3988, 2420), (3740,
    -605,
    3020), (2788, 2684, -2915)), 3, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0223 : BasePool := (.node gPool1p50_pool50_part_0221
    gPool1p50_pool50_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0224 : BasePool := (.leaf ⟨((3035, 3748, 464), (2980,
    -2011,
    -3248), (-2320, 2320, -3565)), 3, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0225 : BasePool := (.leaf ⟨((-901, 2300, 4168), (3332,
    -2725, 2224),
    (3400, 3280, -1075)), 2, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0226 : BasePool := (.node gPool1p50_pool50_part_0224
    gPool1p50_pool50_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0227 : BasePool := (.node gPool1p50_pool50_part_0223
    gPool1p50_pool50_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0228 : BasePool := (.leaf ⟨((1253, 4496, 1300), (-2704,
    -403, 4000), (3820, -1760, 2405)), 2, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0229 : BasePool := (.leaf ⟨((389, 3652, 3160), (4100,
    -1925,
    1720), (2552, 2536, -3245)), 4, 1, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0230 : BasePool := (.node gPool1p50_pool50_part_0228
    gPool1p50_pool50_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0231 : BasePool := (.leaf ⟨((-355, -1540, 4580), (-340,
    -4573,
    -1564), (4820, -436, 227)), 1, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0232 : BasePool := (.leaf ⟨((-1565, -4268, -1676), (-220,
    -1699, 4532),
    (-4580, 1540, 355)), 1, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0233 : BasePool := (.node gPool1p50_pool50_part_0231
    gPool1p50_pool50_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0234 : BasePool := (.node gPool1p50_pool50_part_0230
    gPool1p50_pool50_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0235 : BasePool := (.node gPool1p50_pool50_part_0227
    gPool1p50_pool50_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0236 : BasePool := (.leaf ⟨((3451, 3400, 68), (2168,
    -2125, -3776), (-2620, 2720, -3035)), 2, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0237 : BasePool := (.leaf ⟨((-3475, -3280, -800), (-976,
    2075, -4268), (3232, -2900, -2149)), 2, 2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0238 : BasePool := (.node gPool1p50_pool50_part_0236
    gPool1p50_pool50_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0239 : BasePool := (.leaf ⟨((-3923, -2840, -136),
    (1720, -2555, 3740), (-2264, 2980, 3077)), 2, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0240 : BasePool := (.leaf ⟨((4165, 2380, 680), (1868,
    -2149, -3920), (-1624, 3632, -2765)), 2, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0241 : BasePool := (.node gPool1p50_pool50_part_0239
    gPool1p50_pool50_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0242 : BasePool := (.node gPool1p50_pool50_part_0238
    gPool1p50_pool50_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0243 : BasePool := (.leaf ⟨((-1741, -112,
    -4520), (-3280, 3365, 1180), (3112, 3484, -1285)), 2, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0244 : BasePool := (.leaf ⟨((-947, 2720, -3896),
    (-4160, 1445, 2020), (2296, 3740, 2053)), 3, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0245 : BasePool := (.node gPool1p50_pool50_part_0243
    gPool1p50_pool50_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0246 : BasePool := (.leaf ⟨((-763, 484, 4760),
    (-1316, 4613, -680), (-4600, -1400, -595)), 3, 4, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0247 : BasePool := (.leaf ⟨((4645, -1060, 880), (548,
    4261, 2240), (-1264, -2048, 4205)), 3, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0248 : BasePool := (.node gPool1p50_pool50_part_0246
    gPool1p50_pool50_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0249 : BasePool := (.node gPool1p50_pool50_part_0245
    gPool1p50_pool50_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0250 : BasePool := (.node gPool1p50_pool50_part_0242
    gPool1p50_pool50_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0251 : BasePool := (.node gPool1p50_pool50_part_0235
    gPool1p50_pool50_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0252 : BasePool := (.node gPool1p50_pool50_part_0220
    gPool1p50_pool50_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0253 : BasePool := (.node gPool1p50_pool50_part_0189
    gPool1p50_pool50_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0254 : BasePool := (.node gPool1p50_pool50_part_0126
    gPool1p50_pool50_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0255 : BasePool := (.leaf ⟨((1019, -1208, -4580), (520,
    4685, -1120), (4708, -256, 1115)), 4, 1,
    12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0256 : BasePool := (.leaf ⟨((-1915, -4280, -1220), (584,
    1075, -4688), (4412, -2000, 91)), 4, 2, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0257 : BasePool := (.node gPool1p50_pool50_part_0255
    gPool1p50_pool50_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0258 : BasePool := (.leaf ⟨((-2797, 640, 3904), (640,
    -4645,
    1220), (3904, 1220, 2597)), 4, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0259 : BasePool := (.leaf ⟨((541, 1460, -4588), (-2588,
    -3805, -1516), (-4060, 2620, 355)), 4, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0260 : BasePool := (.node gPool1p50_pool50_part_0258
    gPool1p50_pool50_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0261 : BasePool := (.node gPool1p50_pool50_part_0257
    gPool1p50_pool50_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0262 : BasePool := (.leaf ⟨((-485, 3980, 2720), (2828,
    -1979, 3400), (3904, 1928, -2125)), 4, 4, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0263 : BasePool := (.leaf ⟨((-1075, 3400, 3280), (-968,
    -3451, 3260), (4624, 68, 1445)), 4, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0264 : BasePool := (.node gPool1p50_pool50_part_0262
    gPool1p50_pool50_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0265 : BasePool := (.leaf ⟨((-355, 340, -4820), (1540,
    -4573, -436), (-4580, -1564, 227)), 4, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0266 : BasePool := (.leaf ⟨((485, 1264, -4652), (-4720,
    1075, -200), (980, 4552, 1339)), 4, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0267 : BasePool := (.node gPool1p50_pool50_part_0265
    gPool1p50_pool50_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0268 : BasePool := (.node gPool1p50_pool50_part_0264
    gPool1p50_pool50_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0269 : BasePool := (.node gPool1p50_pool50_part_0261
    gPool1p50_pool50_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0270 : BasePool := (.leaf ⟨((2125, 3400, -2720), (4232,
    -901, 2180), (1024, -3332, -3365)), 1, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0271 : BasePool := (.leaf ⟨((-1979, 3400, 2828), (1928,
    -2125, 3904), (3980, 2720, -485)), 2, 2, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0272 : BasePool := (.node gPool1p50_pool50_part_0270
    gPool1p50_pool50_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0273 : BasePool := (.leaf ⟨((-3421, 1628, -3020), (140,
    -4195, -2420), (-3428, -1796, 2915)), 2, 4, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0274 : BasePool := (.leaf ⟨((4205, -2240, 880), (640,
    -667,
    -4756), (2320, 4244, -283)), 4, 5, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0275 : BasePool := (.node gPool1p50_pool50_part_0273
    gPool1p50_pool50_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0276 : BasePool := (.node gPool1p50_pool50_part_0272
    gPool1p50_pool50_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0277 : BasePool := (.leaf ⟨((901, -68, -4760), (-1340,
    4645,
    -320), (4568, 1376, 845)), 1, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0278 : BasePool := (.leaf ⟨((-3677, 1036, -2980), (-1564,
    -4573, 340), (-2740, 1220, 3805)), 2, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0279 : BasePool := (.node gPool1p50_pool50_part_0277
    gPool1p50_pool50_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0280 : BasePool := (.leaf ⟨((-2125, 3400, 2720), (1928,
    -1979, 3980), (3904, 2828, -485)), 3, 4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0281 : BasePool := (.leaf ⟨((-3035, 2980, 2320), (-3748,
    -2011, -2320), (-464, -3248, 3565)), 1, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0282 : BasePool := (.node gPool1p50_pool50_part_0280
    gPool1p50_pool50_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0283 : BasePool := (.node gPool1p50_pool50_part_0279
    gPool1p50_pool50_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0284 : BasePool := (.node gPool1p50_pool50_part_0276
    gPool1p50_pool50_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0285 : BasePool := (.node gPool1p50_pool50_part_0269
    gPool1p50_pool50_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0286 : BasePool := (.leaf ⟨((-2385, 4170, 630), (3930,
    1935,
    2070), (1530, 1530,
    -4335)), 0, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0287 : BasePool := (.leaf ⟨((-4091, -2588, -200), (-740,
    805, 4720), (-2488, 4016,
    -1075)), 1, 1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0288 : BasePool := (.node gPool1p50_pool50_part_0286
    gPool1p50_pool50_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0289 : BasePool := (.leaf ⟨((2995, -2240, -3080), (3808,
    1819, 2380), (56, -3892,
    2885)), 1, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0290 : BasePool := (.leaf ⟨((-2611, -1360, 3848), (-4048,
    1445, -2236), (-520, -4420,
    -1915)), 1, 3, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0291 : BasePool := (.node gPool1p50_pool50_part_0289
    gPool1p50_pool50_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0292 : BasePool := (.node gPool1p50_pool50_part_0288
    gPool1p50_pool50_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0293 : BasePool := (.leaf ⟨((-731, 880, 4708), (-2992,
    3635,
    -1144),
    (-3740, -3080, -5)), 1, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0294 : BasePool := (.leaf ⟨((-4195, -1564, -1852),
    (-2380,
    1955, 3740),
    (-460, 4148, -2461)), 1, 5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0295 : BasePool := (.node gPool1p50_pool50_part_0293
    gPool1p50_pool50_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0296 : BasePool := (.leaf ⟨((-2555, 868, 4024), (-4060,
    251,
    -2632),
    (-680, -4760, 595)), 1, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0297 : BasePool := (.leaf ⟨((2275, -4100, 1220), (-3092,
    -2531, -2740), (2956,
    508, -3805)), 2, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0298 : BasePool := (.node gPool1p50_pool50_part_0296
    gPool1p50_pool50_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0299 : BasePool := (.node gPool1p50_pool50_part_0295
    gPool1p50_pool50_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0300 : BasePool := (.node gPool1p50_pool50_part_0292
    gPool1p50_pool50_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0301 : BasePool := (.leaf ⟨((-3635, 880, 3080), (-1936,
    -4315, -1052), (2552, -2020, 3589)), 2, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0302 : BasePool := (.leaf ⟨((-2363, 3820, -1816), (-340,
    -2245,
    -4280), (-4216, -1960, 1363)), 2, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0303 : BasePool := (.node gPool1p50_pool50_part_0301
    gPool1p50_pool50_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0304 : BasePool := (.leaf ⟨((-3131, 3692, -200), (3500,
    2875, -1720), (-1192, -1256, -4525)), 3, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0305 : BasePool := (.leaf ⟨((-3475, 3280, 800), (976,
    2075,
    -4268), (-3232, -2900, -2149)), 3, 3, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0306 : BasePool := (.node gPool1p50_pool50_part_0304
    gPool1p50_pool50_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0307 : BasePool := (.node gPool1p50_pool50_part_0303
    gPool1p50_pool50_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0308 : BasePool := (.leaf ⟨((3565, -2032, -2576),
    (-80, 3749, -3068), (3280, 2300, 2725)), 3, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0309 : BasePool := (.leaf ⟨((1477, -364, -4600), (-4564,
    -827, -1400), (-680, 4760, -595)), 4, 1, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0310 : BasePool := (.node gPool1p50_pool50_part_0308
    gPool1p50_pool50_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0311 : BasePool := (.leaf ⟨((1309, 212, -4660), (3740,
    2845, 1180), (2788, -3916, 605)), 4, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0312 : BasePool := (.leaf ⟨((3451, 968, 3260), (-3400,
    1075,
    3280), (-68, -4624, 1445)), 4, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0313 : BasePool := (.node gPool1p50_pool50_part_0311
    gPool1p50_pool50_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0314 : BasePool := (.node gPool1p50_pool50_part_0310
    gPool1p50_pool50_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0315 : BasePool := (.node gPool1p50_pool50_part_0307
    gPool1p50_pool50_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0316 : BasePool := (.node gPool1p50_pool50_part_0300
    gPool1p50_pool50_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0317 : BasePool := (.node gPool1p50_pool50_part_0285
    gPool1p50_pool50_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0318 : BasePool := (.leaf ⟨((3101, -3500, -1268), (868,
    -925, 4676), (-3620, -3220, 35)), 4, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0319 : BasePool := (.leaf ⟨((4195,
    -460, -2380), (2020, 3293, 2924), (1340, -3524, 3043)), 4, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0320 : BasePool := (.node gPool1p50_pool50_part_0318
    gPool1p50_pool50_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0321 : BasePool := (.leaf ⟨((-4805,
    584, 212), (520, 4685, -1120), (-340, -1088, -4709)), 4, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0322 : BasePool := (.leaf ⟨((-4805, 212,
    584), (-340, -4709, -1088), (520, -1120, 4685)), 4, 6, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0323 : BasePool := (.node gPool1p50_pool50_part_0321
    gPool1p50_pool50_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0324 : BasePool := (.node gPool1p50_pool50_part_0320
    gPool1p50_pool50_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0325 : BasePool := (.leaf ⟨((805,
    -2032, -4324), (1360, 4301, -1768), (4580, -920, 1285)), 4, 6, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0326 : BasePool := (.leaf ⟨((2245, -1880,
    -3860), (2296, -3155, 2872), (-3628, -3160, -571)), 1, 3, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0327 : BasePool := (.node gPool1p50_pool50_part_0325
    gPool1p50_pool50_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0328 : BasePool := (.leaf ⟨((3035,
    3776, 68), (2720, -2125, -3400), (-2620, 2168, -3451)), 1, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0329 : BasePool := (.leaf ⟨((-35, 4804,
    628), (-1580, -605, 4540), (4580, -172, 1571)), 1, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0330 : BasePool := (.node gPool1p50_pool50_part_0328
    gPool1p50_pool50_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0331 : BasePool := (.node gPool1p50_pool50_part_0327
    gPool1p50_pool50_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0332 : BasePool := (.node gPool1p50_pool50_part_0324
    gPool1p50_pool50_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0333 : BasePool := (.leaf ⟨((2309, -4060, 1288), (-2212,
    -2395, -3584), (3640, 1120, -2995)), 2, 3, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0334 : BasePool := (.leaf ⟨((-2989, -3752, 680), (-3080,
    2885, 2380), (-2248, 1036, -4165)), 3, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0335 : BasePool := (.node gPool1p50_pool50_part_0333
    gPool1p50_pool50_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0336 : BasePool := (.leaf ⟨((3917, 256, 2840), (2144,
    2917,
    -3220), (-1880, 3860, 2245)), 3, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0337 : BasePool := (.leaf ⟨((-205, -80, -4840), (-880,
    -4763, 116), (-4760, 884, 187)), 3, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0338 : BasePool := (.node gPool1p50_pool50_part_0336
    gPool1p50_pool50_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0339 : BasePool := (.node gPool1p50_pool50_part_0335
    gPool1p50_pool50_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0340 : BasePool := (.leaf ⟨((1445, -3428, 3104), (3740,
    2779, 1328), (-2720, 2000, 3475)), 3, 6, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0341 : BasePool := (.leaf ⟨((-1885, 2020, -3980), (-3148,
    2461, 2740), (3164, 3652, 355)), 4, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0342 : BasePool := (.node gPool1p50_pool50_part_0340
    gPool1p50_pool50_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0343 : BasePool := (.leaf ⟨((-845, 320, -4760), (4480,
    1715,
    -680), (1640, -4520, -595)), 3, 0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0344 : BasePool := (.leaf ⟨((-3323,
    -3160, 1564), (-1400, 3155, 3400), (-3236, 1880, -3077)), 3, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0345 : BasePool := (.node gPool1p50_pool50_part_0343
    gPool1p50_pool50_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0346 : BasePool := (.node gPool1p50_pool50_part_0342
    gPool1p50_pool50_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0347 : BasePool := (.node gPool1p50_pool50_part_0339
    gPool1p50_pool50_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0348 : BasePool := (.node gPool1p50_pool50_part_0332
    gPool1p50_pool50_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0349 : BasePool := (.leaf ⟨((-4315, 1936, 1052), (-880,
    -3635, 3080), (2020, 2552, 3589)), 3, 6, 8,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0350 : BasePool := (.leaf ⟨((-1615, -4522, -646), (-1330,
    1121, -4522), (4370, -1330, -1615)), 1, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0351 : BasePool := (.node gPool1p50_pool50_part_0349
    gPool1p50_pool50_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0352 : BasePool := (.leaf ⟨((4685, -1120, -520), (1088,
    4709, -340), (584, 212, 4805)), 1, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0353 : BasePool := (.leaf ⟨((1285, 1768, 4324), (920,
    4301,
    -2032), (-4580, 1360, 805)), 1, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0354 : BasePool := (.node gPool1p50_pool50_part_0352
    gPool1p50_pool50_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0355 : BasePool := (.node gPool1p50_pool50_part_0351
    gPool1p50_pool50_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0356 : BasePool := (.leaf ⟨((-1307, 4624, 620), (3376,
    493,
    3440), (3220, 1360, -3355)), 2, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0357 : BasePool := (.leaf ⟨((-2395, 4060, 1120), (4060,
    1883, 1856), (1120, 1856, -4333)), 4, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0358 : BasePool := (.node gPool1p50_pool50_part_0356
    gPool1p50_pool50_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0359 : BasePool := (.leaf ⟨((-1243, -4624, 740), (976,
    493,
    4720), (-4580, 1360, 805)), 1, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0360 : BasePool := (.leaf ⟨((2765, 3920, 680), (-2576,
    2395,
    -3332), (-3032, 1540, 3451)), 1, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0361 : BasePool := (.node gPool1p50_pool50_part_0359
    gPool1p50_pool50_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0362 : BasePool := (.node gPool1p50_pool50_part_0358
    gPool1p50_pool50_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0363 : BasePool := (.node gPool1p50_pool50_part_0355
    gPool1p50_pool50_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0364 : BasePool := (.leaf ⟨((4335, 630, -2070), (2142,
    -1905, 3906), (-306, -4410, -1983)), 0, 2,
    18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0365 : BasePool := (.leaf ⟨((255, -4770, 810), (-3978,
    255,
    2754), (-2754, -810, -3903)), 0, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0366 : BasePool := (.node gPool1p50_pool50_part_0364
    gPool1p50_pool50_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0367 : BasePool := (.leaf ⟨((-947, 4160, -2296), (-2720,
    1445, 3740), (3896, 2020, 2053)), 4, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0368 : BasePool := (.leaf ⟨((1285, -1768, -4324), (-920,
    4301, -2032), (4580, 1360, 805)), 4, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0369 : BasePool := (.node gPool1p50_pool50_part_0367
    gPool1p50_pool50_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0370 : BasePool := (.node gPool1p50_pool50_part_0366
    gPool1p50_pool50_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0371 : BasePool := (.leaf ⟨((355, 3980, -2740), (-3164,
    -1885, -3148), (-3652, 2020, 2461)), 4, 3, 13,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0372 : BasePool := (.leaf ⟨((-1503, 690, -4554), (-4554,
    495, 1578), (690, 4770, 495)), 0, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0373 : BasePool := (.node gPool1p50_pool50_part_0371
    gPool1p50_pool50_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0374 : BasePool := (.leaf ⟨((-955, 2060, -4280), (-4748,
    -539, 800), (-136, 4352, 2125)), 2, 1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0375 : BasePool := (.leaf ⟨((-2275, -1972, -3796),
    (-4100,
    -221, 2572), (-1220, 4420, -1565)), 1, 5, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0376 : BasePool := (.node gPool1p50_pool50_part_0374
    gPool1p50_pool50_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0377 : BasePool := (.node gPool1p50_pool50_part_0373
    gPool1p50_pool50_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0378 : BasePool := (.node gPool1p50_pool50_part_0370
    gPool1p50_pool50_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0379 : BasePool := (.node gPool1p50_pool50_part_0363
    gPool1p50_pool50_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0380 : BasePool := (.node gPool1p50_pool50_part_0348
    gPool1p50_pool50_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0381 : BasePool := (.node gPool1p50_pool50_part_0317
    gPool1p50_pool50_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0382 : BasePool := (.leaf ⟨((3013, 3400, -1684), (2840,
    -595, 3880), (2516, -3400, -2363)), 2, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0383 : BasePool := (.leaf ⟨((-3485, -3332, 476), (-3220,
    3101,
    -1868), (980, -1660, -4445)), 2, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0384 : BasePool := (.node gPool1p50_pool50_part_0382
    gPool1p50_pool50_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0385 : BasePool := (.leaf ⟨((-1307, -3776, 2740), (-224,
    2893, 3880), (-4660, 920, -955)), 1, 1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0386 : BasePool := (.leaf ⟨((187, 4616, -1460), (4216,
    563,
    2320), (2380, -1360, -3995)), 3, 1, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0387 : BasePool := (.node gPool1p50_pool50_part_0385
    gPool1p50_pool50_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0388 : BasePool := (.node gPool1p50_pool50_part_0384
    gPool1p50_pool50_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0389 : BasePool := (.leaf ⟨((-731, -4708, -880),
    (3740, -5, -3080), (2992, -1144, 3635)), 4, 1, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0390 : BasePool := (.leaf ⟨((-4165, 2420, -520), (884,
    2405, 4112), (2312, 3440, -2509)), 1, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0391 : BasePool := (.node gPool1p50_pool50_part_0389
    gPool1p50_pool50_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0392 : BasePool := (.leaf ⟨((-4795, 140, 680), (140,
    -4453, 1904), (680, 1904, 4403)), 1, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0393 : BasePool := (.leaf ⟨((3685, 2944, 1108), (2720,
    -2125,
    -3400), (-1580, 3208, -3269)), 1, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0394 : BasePool := (.node gPool1p50_pool50_part_0392
    gPool1p50_pool50_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0395 : BasePool := (.node gPool1p50_pool50_part_0391
    gPool1p50_pool50_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0396 : BasePool := (.node gPool1p50_pool50_part_0388
    gPool1p50_pool50_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0397 : BasePool := (.leaf ⟨((2885, 3752,
    -1036), (-3080, 2989, 2248), (2380, -680, 4165)), 1, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0398 : BasePool := (.leaf ⟨((-571, -3628, 3160),
    (-3860, 2245, 1880), (-2872, -2296, -3155)), 2, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0399 : BasePool := (.node gPool1p50_pool50_part_0397
    gPool1p50_pool50_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0400 : BasePool := (.leaf ⟨((349, -3500,
    3332), (4732, 925, 476), (-980, 3220, 3485)), 2, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0401 : BasePool := (.leaf ⟨((-4795, -520, 460), (-296,
    4435, 1928), (-628, 1880, -4421)), 2, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0402 : BasePool := (.node gPool1p50_pool50_part_0400
    gPool1p50_pool50_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0403 : BasePool := (.node gPool1p50_pool50_part_0399
    gPool1p50_pool50_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0404 : BasePool := (.leaf ⟨((4781, 392, -680),
    (680, -4165, 2380), (-392, -2444, -4165)), 2, 4, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0405 : BasePool := (.leaf ⟨((3451, -68, -3400), (2620,
    -3035, 2720), (-2168, -3776, -2125)), 2, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0406 : BasePool := (.node gPool1p50_pool50_part_0404
    gPool1p50_pool50_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0407 : BasePool := (.leaf ⟨((-3131, -3692, 200),
    (-3500, 2875, -1720), (1192, -1256, -4525)), 2, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0408 : BasePool := (.leaf ⟨((1955, 3332, -2924),
    (-3860, 2851, 668), (2180, 2060, 3805)), 2, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0409 : BasePool := (.node gPool1p50_pool50_part_0407
    gPool1p50_pool50_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0410 : BasePool := (.node gPool1p50_pool50_part_0406
    gPool1p50_pool50_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0411 : BasePool := (.node gPool1p50_pool50_part_0403
    gPool1p50_pool50_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0412 : BasePool := (.node gPool1p50_pool50_part_0396
    gPool1p50_pool50_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0413 : BasePool := (.leaf ⟨((-2125, -4280, 800), (-4216,
    2245, 812), (-1088, -340, -4709)), 3, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0414 : BasePool := (.leaf ⟨((-2725, 3280, 2300), (2224,
    -1075, 4168), (3332, 3400, -901)), 3, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0415 : BasePool := (.node gPool1p50_pool50_part_0413
    gPool1p50_pool50_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0416 : BasePool := (.leaf ⟨((4205, -1904, 1472), (2320,
    3995, -1460), (-640, 1972, 4379)), 3, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0417 : BasePool := (.leaf ⟨((2405,
    3700, 2000), (3980, -2747, 296), (1360, 1496, -4403)), 3, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0418 : BasePool := (.node gPool1p50_pool50_part_0416
    gPool1p50_pool50_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0419 : BasePool := (.node gPool1p50_pool50_part_0415
    gPool1p50_pool50_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0420 : BasePool := (.leaf ⟨((-2995, -3080, -2240), (-56,
    2885, -3892), (3808, -2380, -1819)), 4, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0421 : BasePool := (.leaf ⟨((925, 3500, -3220), (868,
    3101,
    3620), (4676, -1268, -35)), 4, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0422 : BasePool := (.node gPool1p50_pool50_part_0420
    gPool1p50_pool50_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0423 : BasePool := (.leaf ⟨((-4709, 812, 800), (340,
    -2245,
    4280), (1088, 4216, 2125)), 4, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0424 : BasePool := (.leaf ⟨((4435,
    296, 1928), (-520, 4795, 460), (-1880, -628, 4421)), 4, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0425 : BasePool := (.node gPool1p50_pool50_part_0423
    gPool1p50_pool50_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0426 : BasePool := (.node gPool1p50_pool50_part_0422
    gPool1p50_pool50_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0427 : BasePool := (.node gPool1p50_pool50_part_0419
    gPool1p50_pool50_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0428 : BasePool := (.leaf ⟨((-3155, 392, 3656), (-3560,
    -1531, -2908), (920, -4580, 1285)), 4, 5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0429 : BasePool := (.leaf ⟨((-3355, -404, 3472), (-620,
    4805, -40), (-3440, -472, -3379)), 4, 6, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0430 : BasePool := (.node gPool1p50_pool50_part_0428
    gPool1p50_pool50_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0431 : BasePool := (.leaf ⟨((3805, 2740, -1220), (508,
    -2531, -4100), (-2956, 3092, -2275)), 1, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0432 : BasePool := (.leaf ⟨((3995, 340, -2720), (-1708,
    4069, -2000), (2144, 2608, 3475)), 4, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0433 : BasePool := (.node gPool1p50_pool50_part_0431
    gPool1p50_pool50_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0434 : BasePool := (.node gPool1p50_pool50_part_0430
    gPool1p50_pool50_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0435 : BasePool := (.leaf ⟨((2725, 3280, -2300), (-2224,
    -1075, -4168), (-3332, 3400, 901)), 1, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0436 : BasePool := (.leaf ⟨((-4699, 32, -1180), (800,
    -3475,
    -3280), (-868, -3376, 3365)), 1, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0437 : BasePool := (.node gPool1p50_pool50_part_0435
    gPool1p50_pool50_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0438 : BasePool := (.leaf ⟨((-101, -4832, -340), (-4000,
    275, -2720), (2732, 224, -3995)), 2, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0439 : BasePool := (.leaf ⟨((-563, -520, 4784), (-520,
    4795,
    460), (-4784, -460, -613)), 4, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0440 : BasePool := (.node gPool1p50_pool50_part_0438
    gPool1p50_pool50_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0441 : BasePool := (.node gPool1p50_pool50_part_0437
    gPool1p50_pool50_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0442 : BasePool := (.node gPool1p50_pool50_part_0434
    gPool1p50_pool50_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0443 : BasePool := (.node gPool1p50_pool50_part_0427
    gPool1p50_pool50_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0444 : BasePool := (.node gPool1p50_pool50_part_0412
    gPool1p50_pool50_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0445 : BasePool := (.leaf ⟨((-4315, 1564, 1552), (-2020,
    -1445, -4160), (-880, -4352,
    1939)), 4, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0446 : BasePool := (.leaf ⟨((2149, -2900, -3232), (4268,
    2075, 976), (800, -3280, 3475)),
    2, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0447 : BasePool := (.node gPool1p50_pool50_part_0445
    gPool1p50_pool50_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0448 : BasePool := (.leaf ⟨((-2747, -296, -3980), (1496,
    4403, -1360), (3700, -2000,
    -2405)), 1, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0449 : BasePool := (.leaf ⟨((-1243, -976, -4580), (-4624,
    -493, 1360), (-740, 4720,
    -805)), 2, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0450 : BasePool := (.node gPool1p50_pool50_part_0448
    gPool1p50_pool50_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0451 : BasePool := (.node gPool1p50_pool50_part_0447
    gPool1p50_pool50_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0452 : BasePool := (.leaf ⟨((3365, -3280, -1180), (-112,
    -1741, 4520),
    (-3484, -3112, -1285)), 1, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0453 : BasePool := (.leaf ⟨((4205, 2240, -880), (-640,
    -667,
    -4756),
    (-2320, 4244, -283)), 1, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0454 : BasePool := (.node gPool1p50_pool50_part_0452
    gPool1p50_pool50_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0455 : BasePool := (.leaf ⟨((-845, -4000, 2600), (320,
    2587,
    4084),
    (-4760, 884, -187)), 4, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0456 : BasePool := (.leaf ⟨((2725, -2300, 3280), (3068,
    3749, 80), (-2576,
    2032, 3565)), 1, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0457 : BasePool := (.node gPool1p50_pool50_part_0455
    gPool1p50_pool50_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0458 : BasePool := (.node gPool1p50_pool50_part_0454
    gPool1p50_pool50_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0459 : BasePool := (.node gPool1p50_pool50_part_0451
    gPool1p50_pool50_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0460 : BasePool := (.leaf ⟨((-2011, -2320, -3748), (3248,
    -3565, 464), (-2980, -2320, 3035)), 1, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0461 : BasePool := (.leaf ⟨((-595, 2312, -4216), (2840,
    -3259,
    -2188), (-3880, -2740, -955)), 1, 6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0462 : BasePool := (.node gPool1p50_pool50_part_0460
    gPool1p50_pool50_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0463 : BasePool := (.leaf ⟨((-4805, -212, -584), (340,
    -4709,
    -1088), (-520, -1120, 4685)), 1, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0464 : BasePool := (.leaf ⟨((3995, 1904, -1972), (80,
    -3565,
    -3280),
    (-2740, 2672, -2971)), 1, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0465 : BasePool := (.node gPool1p50_pool50_part_0463
    gPool1p50_pool50_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0466 : BasePool := (.node gPool1p50_pool50_part_0462
    gPool1p50_pool50_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0467 : BasePool := (.leaf ⟨((-4091, -2488, -740), (-200,
    -1075, 4720), (-2588, 4016, 805)), 3, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0468 : BasePool := (.leaf ⟨((1627, -4540, -464), (4420,
    1445,
    1360), (-1136, -880, 4627)), 3, 2, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0469 : BasePool := (.node gPool1p50_pool50_part_0467
    gPool1p50_pool50_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0470 : BasePool := (.leaf ⟨((4261, -1060, -2048), (-548,
    -4645, 1264), (-2240, -880, -4205)), 3, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0471 : BasePool := (.leaf ⟨((733, -4420, 1844), (2380,
    1955,
    3740), (-4156, 340, 2467)), 4, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0472 : BasePool := (.node gPool1p50_pool50_part_0470
    gPool1p50_pool50_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0473 : BasePool := (.node gPool1p50_pool50_part_0469
    gPool1p50_pool50_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0474 : BasePool := (.node gPool1p50_pool50_part_0466
    gPool1p50_pool50_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0475 : BasePool := (.node gPool1p50_pool50_part_0459
    gPool1p50_pool50_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0476 : BasePool := (.leaf ⟨((3635,
    -3080, 880), (1144, 5, -4708), (2992, 3740, 731)), 4, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0477 : BasePool := (.leaf ⟨((-4195, 1564, 1852),
    (2380, 1955, 3740), (460, 4148, -2461)), 4, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0478 : BasePool := (.node gPool1p50_pool50_part_0476
    gPool1p50_pool50_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0479 : BasePool := (.leaf ⟨((-605, 2684, -3988),
    (3020, -2915, -2420), (-3740, -2788, -1309)), 4, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0480 : BasePool := (.leaf ⟨((2725, -2224, 3332),
    (3280, -1075, -3400), (2300, 4168, 901)), 4, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0481 : BasePool := (.node gPool1p50_pool50_part_0479
    gPool1p50_pool50_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0482 : BasePool := (.node gPool1p50_pool50_part_0478
    gPool1p50_pool50_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0483 : BasePool := (.leaf ⟨((1819, 2380,
    -3808), (2380, -3995, -1360), (-3808, -1360, -2669)), 2, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0484 : BasePool := (.leaf ⟨((-3565, 80, 3280),
    (2032, -3749, 2300), (2576, 3068, 2725)), 2, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0485 : BasePool := (.node gPool1p50_pool50_part_0483
    gPool1p50_pool50_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0486 : BasePool := (.leaf ⟨((3035, -3748, -464),
    (-2980, -2011, -3248), (2320, 2320, -3565)), 2, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0487 : BasePool := (.leaf ⟨((3245, -3160, 1720),
    (1720, 3397, 2996), (-3160, -1396, 3397)), 2, 5, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0488 : BasePool := (.node gPool1p50_pool50_part_0486
    gPool1p50_pool50_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0489 : BasePool := (.node gPool1p50_pool50_part_0485
    gPool1p50_pool50_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0490 : BasePool := (.node gPool1p50_pool50_part_0482
    gPool1p50_pool50_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0491 : BasePool := (.leaf ⟨((-4795, 680, -140), (680,
    4403,
    -1904), (-140, -1904, -4453)), 2, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0492 : BasePool := (.leaf ⟨((1445,
    -2116, -4112), (-4420, 635, -1880), (1360, 4312, -1741)), 2, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0493 : BasePool := (.node gPool1p50_pool50_part_0491
    gPool1p50_pool50_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0494 : BasePool := (.leaf ⟨((-3451, -2168, -2620),
    (-3400,
    2125, 2720), (-68, 3776, -3035)), 3, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0495 : BasePool := (.leaf ⟨((-2747, 3980, -296), (3700,
    2405, -2000), (-1496, -1360, -4403)), 3, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0496 : BasePool := (.node gPool1p50_pool50_part_0494
    gPool1p50_pool50_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0497 : BasePool := (.node gPool1p50_pool50_part_0493
    gPool1p50_pool50_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0498 : BasePool := (.leaf ⟨((1925, -4220, 1400), (-1084,
    -1925, -4312), (4312, 1400, -1709)), 3, 2, 13,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0499 : BasePool := (.leaf ⟨((-925, 4732, 476), (3500,
    349,
    3332), (3220, 980, -3485)), 3, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0500 : BasePool := (.node gPool1p50_pool50_part_0498
    gPool1p50_pool50_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0501 : BasePool := (.leaf ⟨((-3365, 1916, -2912), (2180,
    4315, 320), (2720, -1088, -3859)), 3, 5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0502 : BasePool := (.leaf ⟨((4435, 1928, -296), (-1880,
    4421, 628), (520, -460, 4795)), 3, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0503 : BasePool := (.node gPool1p50_pool50_part_0501
    gPool1p50_pool50_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0504 : BasePool := (.node gPool1p50_pool50_part_0500
    gPool1p50_pool50_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0505 : BasePool := (.node gPool1p50_pool50_part_0497
    gPool1p50_pool50_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0506 : BasePool := (.node gPool1p50_pool50_part_0490
    gPool1p50_pool50_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0507 : BasePool := (.node gPool1p50_pool50_part_0475
    gPool1p50_pool50_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0508 : BasePool := (.node gPool1p50_pool50_part_0444
    gPool1p50_pool50_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0509 : BasePool := (.node gPool1p50_pool50_part_0381
    gPool1p50_pool50_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p50_pool50_part_0510 : BasePool := (.node gPool1p50_pool50_part_0254
    gPool1p50_pool50_part_0509)

/-- Generated certificate root. -/
noncomputable def pool50 : BasePool := gPool1p50_pool50_part_0510

theorem pool50_ok : poolValid 17 19 dirs17 dirs19 pool50 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
