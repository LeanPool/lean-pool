/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p37 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool37` for the quad geo pool1p37 case. -/
noncomputable abbrev gPool1p37_pool37_part_0000 : BasePool := (.leaf ⟨((845, -4480, -1640), (-3616,
    485, -3188), (3112, 1780, -3259)), 2, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0001 : BasePool := (.leaf ⟨((-2531, 2740, 3092), (-508,
    -3805,
    2956), (4100, 1220, 2275)), 2, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0002 : BasePool := (.node gPool1p37_pool37_part_0000
    gPool1p37_pool37_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0003 : BasePool := (.leaf ⟨((-4627, -880, -1136), (1360,
    -1445,
    -4420), (464, -4540, 1627)), 2, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0004 : BasePool := (.leaf ⟨((-4429, 1760, -872), (-128,
    -2405,
    -4204), (-1960, -3820, 2245)), 2, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0005 : BasePool := (.node gPool1p37_pool37_part_0003
    gPool1p37_pool37_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0006 : BasePool := (.node gPool1p37_pool37_part_0002
    gPool1p37_pool37_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0007 : BasePool := (.leaf ⟨((4475, 1220, -1400),
    (-956, 4645, 992), (1592, -640, 4531)), 2, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0008 : BasePool := (.leaf ⟨((4573, 1540, -436), (340,
    355,
    4820), (1564, -4580, 227)), 2, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0009 : BasePool := (.node gPool1p37_pool37_part_0007
    gPool1p37_pool37_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0010 : BasePool := (.leaf ⟨((-157, 3740, 3076), (3860,
    1955,
    -2180), (-2924, 2380, -3043)), 2, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0011 : BasePool := (.leaf ⟨((-3643, -340, -3176), (1580,
    3995,
    -2240), (2776, -2720, -2893)), 2, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0012 : BasePool := (.node gPool1p37_pool37_part_0010
    gPool1p37_pool37_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0013 : BasePool := (.node gPool1p37_pool37_part_0009
    gPool1p37_pool37_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0014 : BasePool := (.node gPool1p37_pool37_part_0006
    gPool1p37_pool37_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0015 : BasePool := (.leaf ⟨((3013, -2840,
    2516), (3400, 595, -3400), (1684, 3880, 2363)), 2, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0016 : BasePool := (.leaf ⟨((3805, -1220, -2740),
    (-2956, -2275, -3092), (-508, 4100, -2531)), 2, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0017 : BasePool := (.node gPool1p37_pool37_part_0015
    gPool1p37_pool37_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0018 : BasePool := (.leaf ⟨((4379, 1460,
    -1472), (-1972, 3995, -1904), (640, 2320, 4205)), 2, 3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0019 : BasePool := (.leaf ⟨((3661, -1400, -2848),
    (-2248, 1925, -3836), (2240, 4220, 805)), 2, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0020 : BasePool := (.node gPool1p37_pool37_part_0018
    gPool1p37_pool37_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0021 : BasePool := (.node gPool1p37_pool37_part_0017
    gPool1p37_pool37_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0022 : BasePool := (.leaf ⟨((3365, -1024,
    -3332), (-2720, 2125, -3400), (2180, 4232, 901)), 2, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0023 : BasePool := (.leaf ⟨((-4315, -508, -2144),
    (-2180, 1669, 3992), (320, 4520, -1715)), 2, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0024 : BasePool := (.node gPool1p37_pool37_part_0022
    gPool1p37_pool37_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0025 : BasePool := (.leaf ⟨((845, -4480, -1640),
    (-4000, -1573, 2236), (-2600, 964, -3973)), 2, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0026 : BasePool := (.leaf ⟨((-4475, 388, -1816), (-700,
    -4741, 712), (-1720, 920, 4435)), 2, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0027 : BasePool := (.node gPool1p37_pool37_part_0025
    gPool1p37_pool37_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0028 : BasePool := (.node gPool1p37_pool37_part_0024
    gPool1p37_pool37_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0029 : BasePool := (.node gPool1p37_pool37_part_0021
    gPool1p37_pool37_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0030 : BasePool := (.node gPool1p37_pool37_part_0014
    gPool1p37_pool37_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0031 : BasePool := (.leaf ⟨((-4805, 40, 620), (-520,
    2387,
    -4184), (-340, -4216, -2363)), 2, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0032 : BasePool := (.leaf ⟨((3995,
    2516, -1088), (1580, -3685, -2720), (-2240, 1888, -3859)), 2, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0033 : BasePool := (.node gPool1p37_pool37_part_0031
    gPool1p37_pool37_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0034 : BasePool := (.leaf ⟨((3245, 3272, -1496), (-3560,
    2629, -1972), (-520, 2420, 4165)), 2, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0035 : BasePool := (.leaf ⟨((-3155, -1400, -3400), (-920,
    -4037, 2516), (-3560, 2284, 2363)), 2, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0036 : BasePool := (.node gPool1p37_pool37_part_0034
    gPool1p37_pool37_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0037 : BasePool := (.node gPool1p37_pool37_part_0033
    gPool1p37_pool37_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0038 : BasePool := (.leaf ⟨((-3365, 3376, -868), (-3280,
    -3475, -800), (-1180, 32, 4699)), 2, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0039 : BasePool := (.leaf ⟨((2995, -3584, -1288), (1120,
    2395, -4060), (3640, 2212, 2309)), 2, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0040 : BasePool := (.node gPool1p37_pool37_part_0038
    gPool1p37_pool37_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0041 : BasePool := (.leaf ⟨((2875, -3692, 1256), (3500,
    3131, 1192), (-1720, 200, 4525)), 2, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0042 : BasePool := (.leaf ⟨((3995, 1360, -2380), (-752,
    4589, 1360), (2636, -752, 3995)), 3, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0043 : BasePool := (.node gPool1p37_pool37_part_0041
    gPool1p37_pool37_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0044 : BasePool := (.node gPool1p37_pool37_part_0040
    gPool1p37_pool37_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0045 : BasePool := (.node gPool1p37_pool37_part_0037
    gPool1p37_pool37_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0046 : BasePool := (.leaf ⟨((275, 4000, 2720), (1568,
    -2651,
    3740), (4576, 668, -1445)), 3, 1, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0047 : BasePool := (.leaf ⟨((-901, -68, 4760), (-4540,
    -1445, -880), (1432, -4624, 205)), 3, 1, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0048 : BasePool := (.node gPool1p37_pool37_part_0046
    gPool1p37_pool37_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0049 : BasePool := (.leaf ⟨((3355, -1360, 3220), (368,
    -4301, -2200), (3476, 1768, -2875)), 3, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0050 : BasePool := (.leaf ⟨((-2483, -1144, 4000), (56,
    -4667, -1300), (4160, -620, 2405)), 3, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0051 : BasePool := (.node gPool1p37_pool37_part_0049
    gPool1p37_pool37_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0052 : BasePool := (.node gPool1p37_pool37_part_0048
    gPool1p37_pool37_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0053 : BasePool := (.leaf ⟨((-2531, 3092, 2740), (4100,
    2275, 1220), (-508, 2956, -3805)), 3, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0054 : BasePool := (.leaf ⟨((-4627, -1136, -880), (464,
    1627, -4540), (1360, -4420, -1445)), 3, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0055 : BasePool := (.node gPool1p37_pool37_part_0053
    gPool1p37_pool37_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0056 : BasePool := (.leaf ⟨((5, 4840, -220), (2728, 179,
    4000), (4004, -128, -2725)), 3, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0057 : BasePool := (.leaf ⟨((-4475, 1400, -1220), (-1592,
    -4531, 640), (-956, 992, 4645)), 3, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0058 : BasePool := (.node gPool1p37_pool37_part_0056
    gPool1p37_pool37_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0059 : BasePool := (.node gPool1p37_pool37_part_0055
    gPool1p37_pool37_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0060 : BasePool := (.node gPool1p37_pool37_part_0052
    gPool1p37_pool37_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0061 : BasePool := (.node gPool1p37_pool37_part_0045
    gPool1p37_pool37_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0062 : BasePool := (.node gPool1p37_pool37_part_0030
    gPool1p37_pool37_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0063 : BasePool := (.leaf ⟨((-1459, 4288, -1720), (4000,
    2075, 1780), (2312, -884,
    -4165)), 3, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0064 : BasePool := (.leaf ⟨((-2851, -2060, 3332), (668,
    3805, 2924), (-3860, 2180,
    -1955)), 3, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0065 : BasePool := (.node gPool1p37_pool37_part_0063
    gPool1p37_pool37_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0066 : BasePool := (.leaf ⟨((3805, -2980, 340), (404,
    -35,
    -4828), (2972, 3820,
    221)), 3, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0067 : BasePool := (.leaf ⟨((1915, -4420, 520), (-2236,
    -1445, -4048), (3848, 1360, -2611)),
    3, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0068 : BasePool := (.node gPool1p37_pool37_part_0066
    gPool1p37_pool37_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0069 : BasePool := (.node gPool1p37_pool37_part_0065
    gPool1p37_pool37_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0070 : BasePool := (.leaf ⟨((1915, -3880, -2180), (-3544,
    -2765, 1808), (-2692, 880,
    -3931)), 3, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0071 : BasePool := (.leaf ⟨((-3451, -680, 3332), (3032,
    -2765, 2576), (1540, 3920, 2395)),
    3, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0072 : BasePool := (.node gPool1p37_pool37_part_0070
    gPool1p37_pool37_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0073 : BasePool := (.leaf ⟨((4741, 920, 388), (-712,
    4435,
    -1816), (-700, 1720, 4475)), 3,
    2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0074 : BasePool := (.leaf ⟨((3155, -1880, -3160), (-2296,
    2245, -3628), (2872, 3860, 571)), 3, 2, 14,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0075 : BasePool := (.node gPool1p37_pool37_part_0073
    gPool1p37_pool37_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0076 : BasePool := (.node gPool1p37_pool37_part_0072
    gPool1p37_pool37_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0077 : BasePool := (.node gPool1p37_pool37_part_0069
    gPool1p37_pool37_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0078 : BasePool := (.leaf ⟨((3995, -2720, -340), (224,
    -275,
    4832), (-2732, -4000,
    -101)), 3, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0079 : BasePool := (.leaf ⟨((-3451, 1660, -2968), (-3332,
    -805, 3424), (680, 4480, 1715)),
    3, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0080 : BasePool := (.node gPool1p37_pool37_part_0078
    gPool1p37_pool37_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0081 : BasePool := (.leaf ⟨((3995, 2320, 1460), (-1904,
    4205, -1472), (-1972, 640, 4379)),
    3, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0082 : BasePool := (.leaf ⟨((3643, 3176, 340), (2776,
    -2893,
    -2720), (-1580, 2240, -3995)), 3, 4,
    1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0083 : BasePool := (.node gPool1p37_pool37_part_0081
    gPool1p37_pool37_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0084 : BasePool := (.node gPool1p37_pool37_part_0080
    gPool1p37_pool37_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0085 : BasePool := (.leaf ⟨((157, -3076, -3740), (-2924,
    -3043, 2380), (-3860, 2180,
    -1955)), 3, 4, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0086 : BasePool := (.leaf ⟨((-4379, 1472, -1460), (-640,
    -4205, -2320), (-1972, -1904,
    3995)), 3, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0087 : BasePool := (.node gPool1p37_pool37_part_0085
    gPool1p37_pool37_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0088 : BasePool := (.leaf ⟨((3661, -2848, -1400), (2240,
    805, 4220), (-2248, -3836,
    1925)), 3, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0089 : BasePool := (.leaf ⟨((-1115, 3644, 2992), (2620,
    3035, -2720), (-3920, 992, -2669)),
    3, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0090 : BasePool := (.node gPool1p37_pool37_part_0088
    gPool1p37_pool37_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0091 : BasePool := (.node gPool1p37_pool37_part_0087
    gPool1p37_pool37_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0092 : BasePool := (.node gPool1p37_pool37_part_0084
    gPool1p37_pool37_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0093 : BasePool := (.node gPool1p37_pool37_part_0077
    gPool1p37_pool37_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0094 : BasePool := (.leaf ⟨((-3995, 1088, -2516), (-2240,
    -3859,
    1888), (-1580, 2720, 3685)), 3, 5, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0095 : BasePool := (.leaf ⟨((1925, -3836, -2248), (4220,
    805, 2240),
    (-1400, -2848, 3661)), 3, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0096 : BasePool := (.node gPool1p37_pool37_part_0094
    gPool1p37_pool37_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0097 : BasePool := (.leaf ⟨((-1075, -752, 4664), (2000,
    4261, 1148),
    (-4280, 2180, -635)), 3, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0098 : BasePool := (.leaf ⟨((-3365, -868, 3376), (-1180,
    4699, 32), (-3280,
    -800, -3475)), 3, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0099 : BasePool := (.node gPool1p37_pool37_part_0097
    gPool1p37_pool37_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0100 : BasePool := (.node gPool1p37_pool37_part_0096
    gPool1p37_pool37_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0101 : BasePool := (.leaf ⟨((-3365, 3332, 1024), (2180,
    901,
    4232),
    (2720, 3400, -2125)), 3, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0102 : BasePool := (.leaf ⟨((4315, 2144, 508), (-320,
    1715,
    -4520), (-2180,
    3992, 1669)), 3, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0103 : BasePool := (.node gPool1p37_pool37_part_0101
    gPool1p37_pool37_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0104 : BasePool := (.leaf ⟨((4795, -628, -296), (460,
    4421,
    -1928), (520,
    1880, 4435)), 3, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0105 : BasePool := (.leaf ⟨((4835, -308, 44), (220, 3869,
    2908), (-220, -2900,
    3875)), 3, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0106 : BasePool := (.node gPool1p37_pool37_part_0104
    gPool1p37_pool37_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0107 : BasePool := (.node gPool1p37_pool37_part_0103
    gPool1p37_pool37_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0108 : BasePool := (.node gPool1p37_pool37_part_0100
    gPool1p37_pool37_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0109 : BasePool := (.leaf ⟨((-3995, -2740, -80), (-2380,
    3397,
    2504), (-1360, 2104, -4147)), 3, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0110 : BasePool := (.leaf ⟨((2747, -2804, -2840), (-1804,
    2203,
    -3920), (3560, 3280, 205)), 4, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0111 : BasePool := (.node gPool1p37_pool37_part_0109
    gPool1p37_pool37_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0112 : BasePool := (.leaf ⟨((3997, -1804, 2060), (-796,
    -4253,
    -2180), (2620, 1460, -3805)), 4, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0113 : BasePool := (.leaf ⟨((-4771, 340, 772), (-572,
    1955,
    -4396),
    (-620, -4420, -1885)), 4, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0114 : BasePool := (.node gPool1p37_pool37_part_0112
    gPool1p37_pool37_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0115 : BasePool := (.node gPool1p37_pool37_part_0111
    gPool1p37_pool37_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0116 : BasePool := (.leaf ⟨((3101, 1660, -3332), (-1868,
    4445, 476), (3220, 980, 3485)), 4, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0117 : BasePool := (.leaf ⟨((-4667, 980, -856), (340,
    3995,
    2720),
    (1256, 2560, -3917)), 4, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0118 : BasePool := (.node gPool1p37_pool37_part_0116
    gPool1p37_pool37_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0119 : BasePool := (.leaf ⟨((-1075, 4720, -200), (-1264,
    -485,
    -4652), (-4552, -980, 1339)), 4, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0120 : BasePool := (.leaf ⟨((3997, 2060, -1804), (2620,
    -3805, 1460),
    (-796, -2180, -4253)), 4, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0121 : BasePool := (.node gPool1p37_pool37_part_0119
    gPool1p37_pool37_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0122 : BasePool := (.node gPool1p37_pool37_part_0118
    gPool1p37_pool37_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0123 : BasePool := (.node gPool1p37_pool37_part_0115
    gPool1p37_pool37_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0124 : BasePool := (.node gPool1p37_pool37_part_0108
    gPool1p37_pool37_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0125 : BasePool := (.node gPool1p37_pool37_part_0093
    gPool1p37_pool37_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0126 : BasePool := (.node gPool1p37_pool37_part_0062
    gPool1p37_pool37_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0127 : BasePool := (.leaf ⟨((-4435, -920, 1720), (-1544,
    -955, -4492), (1192, -4660, 581)), 4, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0128 : BasePool := (.leaf ⟨((-2387, -520, 4184), (40,
    4805,
    620), (-4216, 340, -2363)), 4, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0129 : BasePool := (.node gPool1p37_pool37_part_0127
    gPool1p37_pool37_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0130 : BasePool := (.leaf ⟨((3301, 320, -3532), (3232,
    1715,
    3176), (1460, -4520, 955)), 4, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0131 : BasePool := (.leaf ⟨((4795,
    680, 140), (-56, -595, 4808), (692, -4760, -581)), 4, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0132 : BasePool := (.node gPool1p37_pool37_part_0130
    gPool1p37_pool37_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0133 : BasePool := (.node gPool1p37_pool37_part_0129
    gPool1p37_pool37_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0134 : BasePool := (.leaf ⟨((3269, 3400, 1108), (-3208,
    2125, 2944), (1580, -2720, 3685)), 4, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0135 : BasePool := (.leaf ⟨((-187,
    -4760, -884), (2600, -845, 4000), (-4084, -320, 2587)), 4, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0136 : BasePool := (.node gPool1p37_pool37_part_0134
    gPool1p37_pool37_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0137 : BasePool := (.leaf ⟨((-1339,
    -980, 4552), (-4652, 485, -1264), (-200, -4720, -1075)), 4, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0138 : BasePool := (.leaf ⟨((-4259, 740,
    -2188), (212, -4445, -1916), (-2300, -1780, 3875)), 4, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0139 : BasePool := (.node gPool1p37_pool37_part_0137
    gPool1p37_pool37_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0140 : BasePool := (.node gPool1p37_pool37_part_0136
    gPool1p37_pool37_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0141 : BasePool := (.node gPool1p37_pool37_part_0133
    gPool1p37_pool37_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0142 : BasePool := (.leaf ⟨((2851, -3820, -868), (3868,
    2915, -124), (620, -620, 4765)), 4, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0143 : BasePool := (.leaf ⟨((3077, -1880, -3236), (3400,
    3155, 1400), (1564, -3160, 3323)), 4, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0144 : BasePool := (.node gPool1p37_pool37_part_0142
    gPool1p37_pool37_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0145 : BasePool := (.leaf ⟨((3269, 1108, 3400), (-1580,
    -3685, 2720), (3208, -2944, -2125)), 4, 4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0146 : BasePool := (.leaf ⟨((-187, -884, -4760), (4084,
    -2587, 320), (-2600, -4000, 845)), 4, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0147 : BasePool := (.node gPool1p37_pool37_part_0145
    gPool1p37_pool37_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0148 : BasePool := (.node gPool1p37_pool37_part_0144
    gPool1p37_pool37_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0149 : BasePool := (.leaf ⟨((-1619, 1592, 4280), (3880,
    -1915, 2180), (2408, 4156, -635)), 4, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0150 : BasePool := (.leaf ⟨((4685, 520, 1120), (-1208,
    1019,
    4580), (256, -4708, 1115)), 4, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0151 : BasePool := (.node gPool1p37_pool37_part_0149
    gPool1p37_pool37_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0152 : BasePool := (.leaf ⟨((-1339, 4552, -980), (200,
    1075,
    4720), (4652, 1264, -485)), 4, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0153 : BasePool := (.leaf ⟨((-4259,
    -2188, 740), (2300, -3875, 1780), (-212, 1916, 4445)), 4, 4, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0154 : BasePool := (.node gPool1p37_pool37_part_0152
    gPool1p37_pool37_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0155 : BasePool := (.node gPool1p37_pool37_part_0151
    gPool1p37_pool37_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0156 : BasePool := (.node gPool1p37_pool37_part_0148
    gPool1p37_pool37_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0157 : BasePool := (.node gPool1p37_pool37_part_0141
    gPool1p37_pool37_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0158 : BasePool := (.leaf ⟨((-2851, 868, 3820), (-620,
    -4765, 620), (3868, -124, 2915)), 4, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0159 : BasePool := (.leaf ⟨((1715, -320, -4520), (-3232,
    3301, -1460), (3176, 3532, 955)), 4, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0160 : BasePool := (.node gPool1p37_pool37_part_0158
    gPool1p37_pool37_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0161 : BasePool := (.leaf ⟨((-595, 3400, 3400), (-2840,
    -3013, 2516), (3880, -1684, 2363)), 4, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0162 : BasePool := (.leaf ⟨((3565, 2576, -2032), (-3280,
    2725, -2300), (-80, 3068, 3749)), 4, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0163 : BasePool := (.node gPool1p37_pool37_part_0161
    gPool1p37_pool37_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0164 : BasePool := (.node gPool1p37_pool37_part_0160
    gPool1p37_pool37_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0165 : BasePool := (.leaf ⟨((2915, -1796, -3428), (2420,
    4195, -140), (3020, -1628, 3421)), 4, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0166 : BasePool := (.leaf ⟨((3995, 1972, -1904), (1460,
    -4379, -1472), (-2320, 640, -4205)), 4, 5, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0167 : BasePool := (.node gPool1p37_pool37_part_0165
    gPool1p37_pool37_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0168 : BasePool := (.leaf ⟨((3685, -2896, -1228), (880,
    2765, -3880), (3020, 2728, 2629)), 4, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0169 : BasePool := (.leaf ⟨((-845,
    1376, 4568), (320, 4645, -1340), (-4760, 68, -901)), 4, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0170 : BasePool := (.node gPool1p37_pool37_part_0168
    gPool1p37_pool37_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0171 : BasePool := (.node gPool1p37_pool37_part_0167
    gPool1p37_pool37_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0172 : BasePool := (.node gPool1p37_pool37_part_0164
    gPool1p37_pool37_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0173 : BasePool := (.leaf ⟨((-2845, 3700, 1300), (3740,
    3043, -476), (-1180, 724, -4643)), 4, 5, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0174 : BasePool := (.leaf ⟨((4795, -628, 296), (460,
    4421,
    1928), (-520, -1880, 4435)), 4, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0175 : BasePool := (.node gPool1p37_pool37_part_0173
    gPool1p37_pool37_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0176 : BasePool := (.leaf ⟨((-3805, -2060, -2180), (2620,
    -3997, -796), (-1460, -1804, 4253)), 4, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0177 : BasePool := (.leaf ⟨((-2555, 1892, 3656), (-3740,
    731, -2992), (-1720, -4400, 1075)), 4, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0178 : BasePool := (.node gPool1p37_pool37_part_0176
    gPool1p37_pool37_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0179 : BasePool := (.node gPool1p37_pool37_part_0175
    gPool1p37_pool37_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0180 : BasePool := (.leaf ⟨((3565, -2032, 2576), (-80,
    3749,
    3068), (-3280, -2300, 2725)), 4, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0181 : BasePool := (.leaf ⟨((-2915, 3428, 1796), (3020,
    3421, -1628), (-2420, 140, -4195)), 4, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0182 : BasePool := (.node gPool1p37_pool37_part_0180
    gPool1p37_pool37_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0183 : BasePool := (.leaf ⟨((-3995, 1904, -1972), (2320,
    4205, -640), (1460, -1472, -4379)), 4, 6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0184 : BasePool := (.leaf ⟨((-2555, 3656, 1892), (-1720,
    1075, -4400), (-3740, -2992, 731)), 4, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0185 : BasePool := (.node gPool1p37_pool37_part_0183
    gPool1p37_pool37_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0186 : BasePool := (.node gPool1p37_pool37_part_0182
    gPool1p37_pool37_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0187 : BasePool := (.node gPool1p37_pool37_part_0179
    gPool1p37_pool37_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0188 : BasePool := (.node gPool1p37_pool37_part_0172
    gPool1p37_pool37_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0189 : BasePool := (.node gPool1p37_pool37_part_0157
    gPool1p37_pool37_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0190 : BasePool := (.leaf ⟨((3685, -1228, -2896), (3020,
    2629, 2728), (880, -3880,
    2765)), 4, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0191 : BasePool := (.leaf ⟨((-845, 4568, 1376), (-4760,
    -901, 68), (320, -1340, 4645)), 4,
    6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0192 : BasePool := (.node gPool1p37_pool37_part_0190
    gPool1p37_pool37_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0193 : BasePool := (.leaf ⟨((4165, 392, 2444), (680,
    -4781,
    -392), (2380, 680, -4165)), 4, 6,
    17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0194 : BasePool := (.leaf ⟨((1615, -3230, -3230), (4522,
    1615, 646), (646, -3230, 3553)), 1, 2, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0195 : BasePool := (.node gPool1p37_pool37_part_0193
    gPool1p37_pool37_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0196 : BasePool := (.node gPool1p37_pool37_part_0192
    gPool1p37_pool37_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0197 : BasePool := (.leaf ⟨((1615, 4370, 1330), (3230,
    -95,
    -3610), (-3230, 2090, -2945)), 3, 0,
    18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0198 : BasePool := (.leaf ⟨((-3995, 2720, 340), (1360,
    1445,
    4420), (2380, 3740, -1955)), 3, 0, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0199 : BasePool := (.node gPool1p37_pool37_part_0197
    gPool1p37_pool37_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0200 : BasePool := (.leaf ⟨((-3825, 2550, -1530), (-2958,
    -3519, 1530), (-306, 2142, 4335)), 0, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0201 : BasePool := (.leaf ⟨((-255, 4590, 1530), (3330,
    -945,
    3390), (3510, 1230, -3105)), 0, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0202 : BasePool := (.node gPool1p37_pool37_part_0200
    gPool1p37_pool37_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0203 : BasePool := (.node gPool1p37_pool37_part_0199
    gPool1p37_pool37_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0204 : BasePool := (.node gPool1p37_pool37_part_0196
    gPool1p37_pool37_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0205 : BasePool := (.leaf ⟨((-595, 3400, 3400), (4760,
    901,
    -68), (-680, 3332, -3451)), 4, 6, 0,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0206 : BasePool := (.leaf ⟨((-1935, -3726, -2418),
    (-3930,
    207, 2826), (-2070, 3090, -3105)), 0, 5, 13,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0207 : BasePool := (.node gPool1p37_pool37_part_0205
    gPool1p37_pool37_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0208 : BasePool := (.leaf ⟨((255, -4590, 1530), (4770,
    495,
    690), (-810, 1470, 4545)), 0, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0209 : BasePool := (.leaf ⟨((1955, -3740, -2380), (-3740,
    5,
    -3080), (2380, 3080, -2885)), 3, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0210 : BasePool := (.node gPool1p37_pool37_part_0208
    gPool1p37_pool37_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0211 : BasePool := (.node gPool1p37_pool37_part_0207
    gPool1p37_pool37_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0212 : BasePool := (.leaf ⟨((3519, 1530, -2958), (-3090,
    3105, -2070), (1242, 3390, 3231)), 0, 2,
    15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0213 : BasePool := (.leaf ⟨((-495, 4590, 1470), (2310,
    -1071, 4122), (4230, 1122, -2079)), 0, 5, 2,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0214 : BasePool := (.node gPool1p37_pool37_part_0212
    gPool1p37_pool37_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0215 : BasePool := (.leaf ⟨((-495, -4554, 1578), (690,
    1503,
    4554), (-4770, 690, 495)), 0, 5, 13,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0216 : BasePool := (.leaf ⟨((495, 2310, 4230), (4590,
    1071,
    -1122), (-1470, 4122, -2079)), 0, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0217 : BasePool := (.node gPool1p37_pool37_part_0215
    gPool1p37_pool37_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0218 : BasePool := (.node gPool1p37_pool37_part_0214
    gPool1p37_pool37_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0219 : BasePool := (.node gPool1p37_pool37_part_0211
    gPool1p37_pool37_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0220 : BasePool := (.node gPool1p37_pool37_part_0204
    gPool1p37_pool37_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0221 : BasePool := (.leaf ⟨((495, -1470, -4590), (-4230,
    2079, -1122), (2310, 4122,
    -1071)), 0, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0222 : BasePool := (.leaf ⟨((-2145, 3978, 1746), (-3330,
    -255, -3510), (-2790, -2754,
    2847)), 0, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0223 : BasePool := (.node gPool1p37_pool37_part_0221
    gPool1p37_pool37_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0224 : BasePool := (.leaf ⟨((-4305, -198, 2214), (-1170,
    4305, -1890), (-1890,
    -2214, -3873)), 0, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0225 : BasePool := (.leaf ⟨((925, 868, -4676), (-3500,
    -3101, -1268), (-3220, 3620,
    35)), 1, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0226 : BasePool := (.node gPool1p37_pool37_part_0224
    gPool1p37_pool37_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0227 : BasePool := (.node gPool1p37_pool37_part_0223
    gPool1p37_pool37_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0228 : BasePool := (.leaf ⟨((-595, -4024, -2632), (-680,
    -2555, 4060), (-4760,
    868, -251)), 1, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0229 : BasePool := (.leaf ⟨((-4573, -1564, 340), (-1036,
    3677, 2980), (-1220, 2740,
    -3805)), 2, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0230 : BasePool := (.node gPool1p37_pool37_part_0228
    gPool1p37_pool37_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0231 : BasePool := (.leaf ⟨((-3077, 1564, -3400), (-3236,
    -3323, 1400), (-1880,
    3160, 3155)), 2, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0232 : BasePool := (.leaf ⟨((3475, -2144, -2608), (2720,
    3995, 340), (2000, -1708,
    4069)), 2, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0233 : BasePool := (.node gPool1p37_pool37_part_0231
    gPool1p37_pool37_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0234 : BasePool := (.node gPool1p37_pool37_part_0230
    gPool1p37_pool37_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0235 : BasePool := (.node gPool1p37_pool37_part_0227
    gPool1p37_pool37_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0236 : BasePool := (.leaf ⟨((-3077, -3400, 1564), (1880,
    -3155,
    -3160), (3236, -1400, 3323)), 3, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0237 : BasePool := (.leaf ⟨((-3475, 2608, 2144), (2000,
    4069, -1708),
    (-2720, -340, -3995)), 3, 5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0238 : BasePool := (.node gPool1p37_pool37_part_0236
    gPool1p37_pool37_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0239 : BasePool := (.leaf ⟨((2245, 872, -4204), (-1960,
    4429,
    -128), (3820, 1760, 2405)), 4, 5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0240 : BasePool := (.leaf ⟨((1715, -2144, -3992), (320,
    4315, -2180),
    (4520, 508, 1669)), 4, 5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0241 : BasePool := (.node gPool1p37_pool37_part_0239
    gPool1p37_pool37_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0242 : BasePool := (.node gPool1p37_pool37_part_0238
    gPool1p37_pool37_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0243 : BasePool := (.leaf ⟨((-3995, 1580, 2240), (340,
    -3643,
    3176), (2720, 2776, 2893)), 4, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0244 : BasePool := (.leaf ⟨((3995, -2240, -1580), (2720,
    2893, 2776),
    (-340, -3176, 3643)), 4, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0245 : BasePool := (.node gPool1p37_pool37_part_0243
    gPool1p37_pool37_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0246 : BasePool := (.leaf ⟨((-3995, 1360, -2380), (-2720,
    -1445,
    3740), (340, 4420, 1955)), 2, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0247 : BasePool := (.leaf ⟨((1935, 2070, -3930), (1530,
    -4335, -1530),
    (-4170, -630, -2385)), 0, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0248 : BasePool := (.node gPool1p37_pool37_part_0246
    gPool1p37_pool37_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0249 : BasePool := (.node gPool1p37_pool37_part_0245
    gPool1p37_pool37_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0250 : BasePool := (.node gPool1p37_pool37_part_0242
    gPool1p37_pool37_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0251 : BasePool := (.node gPool1p37_pool37_part_0235
    gPool1p37_pool37_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0252 : BasePool := (.node gPool1p37_pool37_part_0220
    gPool1p37_pool37_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0253 : BasePool := (.node gPool1p37_pool37_part_0189
    gPool1p37_pool37_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0254 : BasePool := (.node gPool1p37_pool37_part_0126
    gPool1p37_pool37_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0255 : BasePool := (.leaf ⟨((-3825, 2958, -306), (1530,
    2385, 3930), (2550, 3006, -2817)), 0, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0256 : BasePool := (.leaf ⟨((-4165, -520, -2420), (-2312,
    2509, 3440), (884, 4112, -2405)), 2, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0257 : BasePool := (.node gPool1p37_pool37_part_0255
    gPool1p37_pool37_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0258 : BasePool := (.leaf ⟨((3995, -2240, -1580), (-1088,
    -3859, 2720), (-2516, -1888, -3685)), 4, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0259 : BasePool := (.leaf ⟨((901, -3640, 3068), (-1768,
    -3155, -3224), (4420, -520, -1915)), 4, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0260 : BasePool := (.node gPool1p37_pool37_part_0258
    gPool1p37_pool37_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0261 : BasePool := (.node gPool1p37_pool37_part_0257
    gPool1p37_pool37_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0262 : BasePool := (.leaf ⟨((3995, -1580, -2240), (-2516,
    -3685, -1888), (-1088, 2720, -3859)), 4,
    2, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0263 : BasePool := (.leaf ⟨((-157, -3860, 2924), (-3740,
    1955, 2380), (-3076, -2180, -3043)), 3, 2,
    1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0264 : BasePool := (.node gPool1p37_pool37_part_0262
    gPool1p37_pool37_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0265 : BasePool := (.leaf ⟨((157, -2924, 3860), (-3076,
    -3043, -2180), (3740, -2380, -1955)), 2,
    1, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0266 : BasePool := (.leaf ⟨((-4335, 1530, 1530), (-2142,
    -3519, -2550), (306, -2958, 3825)), 0, 4, 0,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0267 : BasePool := (.node gPool1p37_pool37_part_0265
    gPool1p37_pool37_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0268 : BasePool := (.node gPool1p37_pool37_part_0264
    gPool1p37_pool37_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0269 : BasePool := (.node gPool1p37_pool37_part_0261
    gPool1p37_pool37_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0270 : BasePool := (.leaf ⟨((-3519, -2550, -2142), (2958,
    -3825, -306), (-1530,
    -1530, 4335)), 0, 2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0271 : BasePool := (.leaf ⟨((2945, 3610, -1330), (-3838,
    2641, -1330), (-266, 1862,
    4465)), 3, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0272 : BasePool := (.node gPool1p37_pool37_part_0270
    gPool1p37_pool37_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0273 : BasePool := (.leaf ⟨((1615, 4370, -1330), (-4522,
    1729, 190), (646, 1178,
    4655)), 4, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0274 : BasePool := (.leaf ⟨((2915, 2420, -3020), (3820,
    -2405, 1760), (-620, -3440,
    -3355)), 2, 0, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0275 : BasePool := (.node gPool1p37_pool37_part_0273
    gPool1p37_pool37_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0276 : BasePool := (.node gPool1p37_pool37_part_0272
    gPool1p37_pool37_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0277 : BasePool := (.leaf ⟨((2415, 2970, 2970), (-594,
    3633,
    -3150),
    (-4158, 1206, 2175)), 0, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0278 : BasePool := (.leaf ⟨((-3951, -690, -2718), (-2790,
    495, 3930), (-282,
    4770, -801)), 0, 2, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0279 : BasePool := (.node gPool1p37_pool37_part_0277
    gPool1p37_pool37_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0280 : BasePool := (.leaf ⟨((-495, 4770, -690), (1578,
    -495,
    -4554), (-4554,
    -690, -1503)), 0, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0281 : BasePool := (.leaf ⟨((2385, -3930, -1530), (-3006,
    -2817, 2550), (-2958, -306,
    -3825)), 0, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0282 : BasePool := (.node gPool1p37_pool37_part_0280
    gPool1p37_pool37_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0283 : BasePool := (.node gPool1p37_pool37_part_0279
    gPool1p37_pool37_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0284 : BasePool := (.node gPool1p37_pool37_part_0276
    gPool1p37_pool37_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0285 : BasePool := (.node gPool1p37_pool37_part_0269
    gPool1p37_pool37_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0286 : BasePool := (.leaf ⟨((-4205, -640, 2320), (-640,
    -4205, -2320), (2320, -2320, 3565)), 3, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0287 : BasePool := (.leaf ⟨((-2125, -800, 4280), (-2720,
    -3475, -2000), (3400, -3280, 1075)), 3, 0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0288 : BasePool := (.node gPool1p37_pool37_part_0286
    gPool1p37_pool37_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0289 : BasePool := (.leaf ⟨((-2405, -1300, -4000),
    (3700, -2845, -1300), (-2000, -3700, 2405)), 4, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0290 : BasePool := (.leaf ⟨((4475, -1220, -1400),
    (-700, 2275, -4220), (1720, 4100, 1925)), 4, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0291 : BasePool := (.node gPool1p37_pool37_part_0289
    gPool1p37_pool37_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0292 : BasePool := (.node gPool1p37_pool37_part_0288
    gPool1p37_pool37_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0293 : BasePool := (.leaf ⟨((-2405,
    -4000, -1300), (2000, -2405, 3700), (-3700, 1300, 2845)), 4, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0294 : BasePool := (.leaf ⟨((4475, -1400,
    -1220), (-1720, -1925, -4100), (700, 4220, -2275)), 4, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0295 : BasePool := (.node gPool1p37_pool37_part_0293
    gPool1p37_pool37_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0296 : BasePool := (.leaf ⟨((1551,
    -4518, 810), (-18, 849, 4770), (-4590, -1530, 255)), 0, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0297 : BasePool := (.leaf ⟨((-2915, -3020,
    -2420), (-2684, -605, 3988), (-2788, 3740, -1309)), 1, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0298 : BasePool := (.node gPool1p37_pool37_part_0296
    gPool1p37_pool37_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0299 : BasePool := (.node gPool1p37_pool37_part_0295
    gPool1p37_pool37_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0300 : BasePool := (.node gPool1p37_pool37_part_0292
    gPool1p37_pool37_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0301 : BasePool := (.leaf ⟨((-2875, -3220, -2200), (-724,
    -2245, 4232), (-3832, 2840, 851)), 1, 3, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0302 : BasePool := (.leaf ⟨((-2875, -2200, -3220), (3832,
    -851, -2840), (724, -4232, 2245)), 1, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0303 : BasePool := (.node gPool1p37_pool37_part_0301
    gPool1p37_pool37_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0304 : BasePool := (.leaf ⟨((3685, -3020, -880), (-1228,
    -2629, 3880), (-2896, -2728, -2765)), 2, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0305 : BasePool := (.leaf ⟨((-1883, 1660, -4144), (-4220,
    805, 2240), (1456, 4480, 1133)), 2, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0306 : BasePool := (.node gPool1p37_pool37_part_0304
    gPool1p37_pool37_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0307 : BasePool := (.node gPool1p37_pool37_part_0303
    gPool1p37_pool37_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0308 : BasePool := (.leaf ⟨((1955, -4420, 340), (-2924,
    -1565, -3532), (3332, 1220, -3299)), 2, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0309 : BasePool := (.leaf ⟨((-1883, -4144, 1660), (1456,
    1133, 4480), (-4220, 2240, 805)), 3, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0310 : BasePool := (.node gPool1p37_pool37_part_0308
    gPool1p37_pool37_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0311 : BasePool := (.leaf ⟨((-3685, 880, 3020), (-2896,
    -2765, -2728), (1228, -3880, 2629)), 3, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0312 : BasePool := (.leaf ⟨((-4403, -1960, 496), (-680,
    2555, 4060), (-1904, 3620, -2597)), 3, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0313 : BasePool := (.node gPool1p37_pool37_part_0311
    gPool1p37_pool37_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0314 : BasePool := (.node gPool1p37_pool37_part_0310
    gPool1p37_pool37_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0315 : BasePool := (.node gPool1p37_pool37_part_0307
    gPool1p37_pool37_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0316 : BasePool := (.node gPool1p37_pool37_part_0300
    gPool1p37_pool37_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0317 : BasePool := (.node gPool1p37_pool37_part_0285
    gPool1p37_pool37_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0318 : BasePool := (.leaf ⟨((2405, -3440, 2420), (4112,
    2509, -520), (-884, 2312,
    4165)), 3, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0319 : BasePool := (.leaf ⟨((2461, -3148, 2740), (2020,
    -1885, -3980), (3652, 3164, 355)),
    3, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0320 : BasePool := (.node gPool1p37_pool37_part_0318
    gPool1p37_pool37_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0321 : BasePool := (.leaf ⟨((-2915, 2420, 3020), (-1796,
    -4195, 1628), (3428, -140, 3421)),
    4, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0322 : BasePool := (.leaf ⟨((-2075, -3280, 2900), (-3824,
    -205, -2968), (2132, -3560, -2501)), 4,
    3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0323 : BasePool := (.node gPool1p37_pool37_part_0321
    gPool1p37_pool37_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0324 : BasePool := (.node gPool1p37_pool37_part_0320
    gPool1p37_pool37_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0325 : BasePool := (.leaf ⟨((-2915, 3020, 2420), (-3428,
    -3421, 140), (1796, -1628,
    4195)), 4, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0326 : BasePool := (.leaf ⟨((4737, -234, -990), (-990,
    -2145, -4230), (-234, 4338, -2145)),
    0, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0327 : BasePool := (.node gPool1p37_pool37_part_0325
    gPool1p37_pool37_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0328 : BasePool := (.leaf ⟨((-4069, 1708, -2000), (340,
    3995, 2720), (2608, 2144, -3475)),
    4, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0329 : BasePool := (.leaf ⟨((2021, -3500, -2672), (-172,
    2875, -3896), (4400, 1720, 1075)), 4, 2,
    13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0330 : BasePool := (.node gPool1p37_pool37_part_0328
    gPool1p37_pool37_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0331 : BasePool := (.node gPool1p37_pool37_part_0327
    gPool1p37_pool37_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0332 : BasePool := (.node gPool1p37_pool37_part_0324
    gPool1p37_pool37_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0333 : BasePool := (.leaf ⟨((4069, 2000, -1708), (-2608,
    3475, -2144), (340,
    2720, 3995)), 4, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0334 : BasePool := (.leaf ⟨((3805, -2620, 1460), (-2980,
    -3035, 2320), (-340, -2720,
    -3995)), 4, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0335 : BasePool := (.node gPool1p37_pool37_part_0333
    gPool1p37_pool37_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0336 : BasePool := (.leaf ⟨((2097, 990, 4254), (3846,
    -2655,
    -1278), (2070, 3930,
    -1935)), 0, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0337 : BasePool := (.leaf ⟨((2415, 2970, -2970), (4158,
    -2175, 1206), (-594, -3150,
    -3633)), 0, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0338 : BasePool := (.node gPool1p37_pool37_part_0336
    gPool1p37_pool37_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0339 : BasePool := (.node gPool1p37_pool37_part_0335
    gPool1p37_pool37_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0340 : BasePool := (.leaf ⟨((3805, 340, -2980), (-1460,
    -3995, -2320),
    (-2620, 2720, -3035)), 2, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0341 : BasePool := (.leaf ⟨((3155, -520, 3640), (-520,
    4685,
    1120), (-3640,
    -1120, 2995)), 2, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0342 : BasePool := (.node gPool1p37_pool37_part_0340
    gPool1p37_pool37_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0343 : BasePool := (.leaf ⟨((-4525, 200, 1720), (-1720,
    -1075, -4400),
    (200, -4720, 1075)), 2, 0, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0344 : BasePool := (.leaf ⟨((3995, 2560, 980), (-1360,
    3355,
    -3220), (-2380,
    2380, 3485)), 3, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0345 : BasePool := (.node gPool1p37_pool37_part_0343
    gPool1p37_pool37_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0346 : BasePool := (.node gPool1p37_pool37_part_0342
    gPool1p37_pool37_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0347 : BasePool := (.node gPool1p37_pool37_part_0339
    gPool1p37_pool37_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0348 : BasePool := (.node gPool1p37_pool37_part_0332
    gPool1p37_pool37_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0349 : BasePool := (.leaf ⟨((3355, 620, 3440), (3020,
    -2915, -2420), (1760, 3820, -2405)), 4, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0350 : BasePool := (.leaf ⟨((-1647, 150, -4554), (-2754,
    3825, 1122), (3630, 2970, -1215)), 0, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0351 : BasePool := (.node gPool1p37_pool37_part_0349
    gPool1p37_pool37_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0352 : BasePool := (.leaf ⟨((-2847, 1746, -3510), (2790,
    -2145, -3330), (-2754, -3978, 255)), 0, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0353 : BasePool := (.leaf ⟨((-1915, -4420, 520), (-3068,
    901,
    -3640), (3224, -1768, -3155)), 2, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0354 : BasePool := (.node gPool1p37_pool37_part_0352
    gPool1p37_pool37_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0355 : BasePool := (.node gPool1p37_pool37_part_0351
    gPool1p37_pool37_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0356 : BasePool := (.leaf ⟨((4147, 1360, -2104),
    (80, 3995, 2740), (2504, -2380, 3397)), 2, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0357 : BasePool := (.leaf ⟨((1133, 4480, -1456), (2240,
    805,
    4220), (4144, -1660, -1883)), 3, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0358 : BasePool := (.node gPool1p37_pool37_part_0356
    gPool1p37_pool37_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0359 : BasePool := (.leaf ⟨((3131, 1192, 3500), (-200,
    -4525,
    1720), (3692, -1256, -2875)), 3, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0360 : BasePool := (.leaf ⟨((595, 4760, -680), (-4216,
    187,
    -2380),
    (-2312, 884, 4165)), 3, 1, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0361 : BasePool := (.node gPool1p37_pool37_part_0359
    gPool1p37_pool37_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0362 : BasePool := (.node gPool1p37_pool37_part_0358
    gPool1p37_pool37_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0363 : BasePool := (.node gPool1p37_pool37_part_0355
    gPool1p37_pool37_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0364 : BasePool := (.leaf ⟨((-2531, 1340, -3908),
    (1108, -4195, -2156), (-3980, -2020, 1885)), 3, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0365 : BasePool := (.leaf ⟨((-3619, 3220, -92), (92,
    -35, -4844), (-3220, -3620, -35)), 4, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0366 : BasePool := (.node gPool1p37_pool37_part_0364
    gPool1p37_pool37_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0367 : BasePool := (.leaf ⟨((255, 3330, -3510), (-4590,
    -945, -1230), (-1530, 3390, 3105)), 0, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0368 : BasePool := (.leaf ⟨((35, -3820, 2980), (3220,
    2245,
    2840), (-3620, 1960, 2555)), 2, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0369 : BasePool := (.node gPool1p37_pool37_part_0367
    gPool1p37_pool37_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0370 : BasePool := (.node gPool1p37_pool37_part_0366
    gPool1p37_pool37_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0371 : BasePool := (.leaf ⟨((-639, -3390, -3402),
    (-4410, -945, 1770), (-1902, 3330, -2961)), 0, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0372 : BasePool := (.leaf ⟨((-3619, -92, 3220),
    (-3220, -35, -3620), (92, -4844, -35)), 4, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0373 : BasePool := (.node gPool1p37_pool37_part_0371
    gPool1p37_pool37_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0374 : BasePool := (.leaf ⟨((4389, 2052, 0), (-2052,
    4389, 0), (0, 0, 4845)), 0, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0375 : BasePool := (.leaf ⟨((2945, 266, -3838), (-1330,
    -4465, -1330),
    (-3610, 1862, -2641)), 1, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0376 : BasePool := (.node gPool1p37_pool37_part_0374
    gPool1p37_pool37_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0377 : BasePool := (.node gPool1p37_pool37_part_0373
    gPool1p37_pool37_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0378 : BasePool := (.node gPool1p37_pool37_part_0370
    gPool1p37_pool37_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0379 : BasePool := (.node gPool1p37_pool37_part_0363
    gPool1p37_pool37_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0380 : BasePool := (.node gPool1p37_pool37_part_0348
    gPool1p37_pool37_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0381 : BasePool := (.node gPool1p37_pool37_part_0317
    gPool1p37_pool37_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0382 : BasePool := (.leaf ⟨((-4095, 450, -2550), (1770,
    3969, -2142), (1890, -2742, -3519)), 0, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0383 : BasePool := (.leaf ⟨((4195, 460, 2380), (140,
    -4795,
    680), (2420, -520, -4165)), 1, 0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0384 : BasePool := (.node gPool1p37_pool37_part_0382
    gPool1p37_pool37_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0385 : BasePool := (.leaf ⟨((-3685, 1580, 2720), (3020,
    605,
    3740), (880, 4540, -1445)), 1, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0386 : BasePool := (.leaf ⟨((2555,
    -2980, -2840), (3620, 35, 3220), (-1960, -3820, 2245)), 2, 0, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0387 : BasePool := (.node gPool1p37_pool37_part_0385
    gPool1p37_pool37_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0388 : BasePool := (.node gPool1p37_pool37_part_0384
    gPool1p37_pool37_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0389 : BasePool := (.leaf ⟨((2145, 4230, -990), (4338,
    -2145, 234), (-234, -990, -4737)), 0, 2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0390 : BasePool := (.leaf ⟨((-4305,
    -2070, 810), (-1170, 609, -4662), (1890, -4338, -1041)), 0, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0391 : BasePool := (.node gPool1p37_pool37_part_0389
    gPool1p37_pool37_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0392 : BasePool := (.leaf ⟨((-901, -4168, 2300), (3400,
    1075, 3280), (-3332, 2224, 2725)), 1, 1, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0393 : BasePool := (.leaf ⟨((1243, 4624, 740), (-976,
    -493,
    4720), (4580, -1360, 805)), 2, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0394 : BasePool := (.node gPool1p37_pool37_part_0392
    gPool1p37_pool37_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0395 : BasePool := (.node gPool1p37_pool37_part_0391
    gPool1p37_pool37_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0396 : BasePool := (.node gPool1p37_pool37_part_0388
    gPool1p37_pool37_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0397 : BasePool := (.leaf ⟨((805, -4220, 2240), (3836,
    1925,
    2248), (-2848, 1400, 3661)), 2, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0398 : BasePool := (.leaf ⟨((1309, -3740, -2788), (-3988,
    605, -2684), (2420, 3020, -2915)), 2, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0399 : BasePool := (.node gPool1p37_pool37_part_0397
    gPool1p37_pool37_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0400 : BasePool := (.leaf ⟨((-955, 4748, 136), (-2060,
    -539,
    4352), (4280, 800, 2125)), 2, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0401 : BasePool := (.leaf ⟨((-3355, 3392, 844), (2560,
    3181,
    -2608), (-2380, -1360, -3995)), 2, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0402 : BasePool := (.node gPool1p37_pool37_part_0400
    gPool1p37_pool37_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0403 : BasePool := (.node gPool1p37_pool37_part_0399
    gPool1p37_pool37_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0404 : BasePool := (.leaf ⟨((-3565, 3248, -464), (-2320,
    -2011, 3748), (2320, 2980, 3035)), 2, 6,
    16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0405 : BasePool := (.leaf ⟨((-3451, -680, 3332), (-2968,
    -1715, -3424), (1660, -4480, 805)), 3, 2, 10,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0406 : BasePool := (.node gPool1p37_pool37_part_0404
    gPool1p37_pool37_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0407 : BasePool := (.leaf ⟨((-4699, 868, -800), (1180,
    3365,
    -3280), (-32, -3376, -3475)), 4, 1, 6,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0408 : BasePool := (.leaf ⟨((1133, 4144, -2240), (-1456,
    -1883, -4220), (-4480, 1660, 805)), 4, 1, 6,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0409 : BasePool := (.node gPool1p37_pool37_part_0407
    gPool1p37_pool37_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0410 : BasePool := (.node gPool1p37_pool37_part_0406
    gPool1p37_pool37_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0411 : BasePool := (.node gPool1p37_pool37_part_0403
    gPool1p37_pool37_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0412 : BasePool := (.node gPool1p37_pool37_part_0396
    gPool1p37_pool37_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0413 : BasePool := (.leaf ⟨((-1307, -3376, -3220),
    (-4624,
    493, 1360),
    (-620, 3440, -3355)), 4, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0414 : BasePool := (.leaf ⟨((-2995, 1120, 3640), (-3584,
    -2395, -2212),
    (1288, -4060, 2309)), 4, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0415 : BasePool := (.node gPool1p37_pool37_part_0413
    gPool1p37_pool37_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0416 : BasePool := (.leaf ⟨((-1075, -3896, -2672),
    (-1720,
    2875,
    -3500), (4400, 172, -2021)), 4, 6, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0417 : BasePool := (.leaf ⟨((255, 3978, -2754), (-4590,
    1071, 1122),
    (1530, 2550, 3825)), 0, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0418 : BasePool := (.node gPool1p37_pool37_part_0416
    gPool1p37_pool37_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0419 : BasePool := (.node gPool1p37_pool37_part_0415
    gPool1p37_pool37_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0420 : BasePool := (.leaf ⟨((-3553, 950, -3154), (-3230,
    -95,
    3610), (646, 4750, 703)), 1, 2, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0421 : BasePool := (.leaf ⟨((-3825, 2970, -150), (-1122,
    -1215, 4554),
    (2754, 3630, 1647)), 0, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0422 : BasePool := (.node gPool1p37_pool37_part_0420
    gPool1p37_pool37_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0423 : BasePool := (.leaf ⟨((355, 2740, 3980), (-4060,
    2333,
    -1244),
    (-2620, -3244, 2467)), 2, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0424 : BasePool := (.leaf ⟨((5, 220, 4840), (-4004,
    -2725,
    128), (2728,
    -4000, 179)), 4, 2, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0425 : BasePool := (.node gPool1p37_pool37_part_0423
    gPool1p37_pool37_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0426 : BasePool := (.node gPool1p37_pool37_part_0422
    gPool1p37_pool37_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0427 : BasePool := (.node gPool1p37_pool37_part_0419
    gPool1p37_pool37_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0428 : BasePool := (.leaf ⟨((4333, -1856, -1120), (-1856,
    -1883, -4060), (1120, 4060, -2395)), 2, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0429 : BasePool := (.leaf ⟨((4335, -2070, -630), (1530,
    1935,
    4170), (-1530, -3930, 2385)), 0, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0430 : BasePool := (.node gPool1p37_pool37_part_0428
    gPool1p37_pool37_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0431 : BasePool := (.leaf ⟨((-4435, -920, -1720), (1880,
    -3155, -3160), (-520, -3560, 3245)), 3, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0432 : BasePool := (.leaf ⟨((4335, 306, -2142), (630,
    -4767,
    594), (-2070, -810, -4305)), 0, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0433 : BasePool := (.node gPool1p37_pool37_part_0431
    gPool1p37_pool37_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0434 : BasePool := (.node gPool1p37_pool37_part_0430
    gPool1p37_pool37_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0435 : BasePool := (.leaf ⟨((-495, 3402, -3414),
    (1470, 3375, 3150), (4590, -714, -1377)), 0, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0436 : BasePool := (.leaf ⟨((4645, -1340, -320), (1340,
    4133, 2144), (-320, -2144, 4333)), 1, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0437 : BasePool := (.node gPool1p37_pool37_part_0435
    gPool1p37_pool37_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0438 : BasePool := (.leaf ⟨((-1955, -2924, -3332),
    (-4420, 1565, 1220), (340, 3532, -3299)), 1, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0439 : BasePool := (.leaf ⟨((-3451, 3332, -680), (-1660,
    -805, 4480), (2968, 3424, 1715)), 2, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0440 : BasePool := (.node gPool1p37_pool37_part_0438
    gPool1p37_pool37_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0441 : BasePool := (.node gPool1p37_pool37_part_0437
    gPool1p37_pool37_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0442 : BasePool := (.node gPool1p37_pool37_part_0434
    gPool1p37_pool37_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0443 : BasePool := (.node gPool1p37_pool37_part_0427
    gPool1p37_pool37_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0444 : BasePool := (.node gPool1p37_pool37_part_0412
    gPool1p37_pool37_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0445 : BasePool := (.leaf ⟨((805, 2240, -4220), (-2848,
    3661, 1400), (3836, 2248, 1925)), 3, 1, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0446 : BasePool := (.leaf ⟨((1309,
    -2788, -3740), (2420, -2915, 3020), (-3988, -2684, 605)), 3, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0447 : BasePool := (.node gPool1p37_pool37_part_0445
    gPool1p37_pool37_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0448 : BasePool := (.leaf ⟨((-1243, -740, -4624), (-4580,
    -805, 1360), (-976, 4720, -493)), 3, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0449 : BasePool := (.leaf ⟨((1571, -4580, -172), (-628,
    -35,
    -4804), (4540, 1580, -605)), 3, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0450 : BasePool := (.node gPool1p37_pool37_part_0448
    gPool1p37_pool37_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0451 : BasePool := (.node gPool1p37_pool37_part_0447
    gPool1p37_pool37_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0452 : BasePool := (.leaf ⟨((-955, 136, 4748), (4280,
    2125,
    800), (-2060, 4352, -539)), 3, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0453 : BasePool := (.leaf ⟨((-3355, 844, 3392), (-2380,
    -3995, -1360), (2560, -2608, 3181)), 3, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0454 : BasePool := (.node gPool1p37_pool37_part_0452
    gPool1p37_pool37_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0455 : BasePool := (.leaf ⟨((-3565, -464, 3248), (2320,
    3035, 2980), (-2320, 3748, -2011)), 3, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0456 : BasePool := (.leaf ⟨((-2995, 3640, 1120), (1288,
    2309, -4060), (-3584, -2212, -2395)), 4, 1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0457 : BasePool := (.node gPool1p37_pool37_part_0455
    gPool1p37_pool37_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0458 : BasePool := (.node gPool1p37_pool37_part_0454
    gPool1p37_pool37_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0459 : BasePool := (.node gPool1p37_pool37_part_0451
    gPool1p37_pool37_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0460 : BasePool := (.leaf ⟨((-227, -436, 4820), (1564,
    -4573, -340), (4580, 1540, 355)), 4, 1, 14,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0461 : BasePool := (.leaf ⟨((-1307, -3220, -3376), (-620,
    -3355, 3440), (-4624, 1360, 493)), 4, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0462 : BasePool := (.node gPool1p37_pool37_part_0460
    gPool1p37_pool37_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0463 : BasePool := (.leaf ⟨((35, -4220, -2380), (-4012,
    1309, -2380), (2716, 1988, -3485)), 3, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0464 : BasePool := (.leaf ⟨((4333, -1120, -1856), (-1120,
    2395, -4060), (1856, 4060, 1883)), 3, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0465 : BasePool := (.node gPool1p37_pool37_part_0463
    gPool1p37_pool37_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0466 : BasePool := (.node gPool1p37_pool37_part_0462
    gPool1p37_pool37_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0467 : BasePool := (.leaf ⟨((3995, -2516, -1088), (-340,
    -2363, 4216), (-2720, -3400, -2125)), 4,
    5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0468 : BasePool := (.leaf ⟨((-3363, -684, 3420), (-3420,
    -285, -3420), (684, -4788, -285)), 0, 1, 9,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0469 : BasePool := (.node gPool1p37_pool37_part_0467
    gPool1p37_pool37_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0470 : BasePool := (.leaf ⟨((-2033, -950, -4294), (4370,
    95,
    -2090), (494, -4750, 817)), 2, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0471 : BasePool := (.leaf ⟨((-4465, 266, 1862), (1330,
    -2945, 3610), (1330, 3838, 2641)), 1, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0472 : BasePool := (.node gPool1p37_pool37_part_0470
    gPool1p37_pool37_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0473 : BasePool := (.node gPool1p37_pool37_part_0469
    gPool1p37_pool37_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0474 : BasePool := (.node gPool1p37_pool37_part_0466
    gPool1p37_pool37_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0475 : BasePool := (.node gPool1p37_pool37_part_0459
    gPool1p37_pool37_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0476 : BasePool := (.leaf ⟨((4545, -810, -1470), (-1530,
    -255, -4590), (690, 4770,
    -495)), 0, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0477 : BasePool := (.leaf ⟨((595, 680, 4760), (3400,
    -3451,
    68), (3400, 3332, -901)), 4,
    6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0478 : BasePool := (.node gPool1p37_pool37_part_0476
    gPool1p37_pool37_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0479 : BasePool := (.leaf ⟨((-4573, 340, 1564), (1564,
    1955,
    4148), (-340, 4420, -1955)), 4,
    3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0480 : BasePool := (.leaf ⟨((-1309, -2380, -4012),
    (-3740,
    -1955, 2380), (-2788, 3740, -1309)), 1, 2,
    0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0481 : BasePool := (.node gPool1p37_pool37_part_0479
    gPool1p37_pool37_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0482 : BasePool := (.node gPool1p37_pool37_part_0478
    gPool1p37_pool37_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0483 : BasePool := (.leaf ⟨((-2405, -620, -4160), (3980,
    -1885, -2020), (-1360, -4420,
    1445)), 1, 0, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0484 : BasePool := (.leaf ⟨((595, 680, 4760), (-4520,
    1715,
    320), (-1640, -4480, 845)), 4,
    0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0485 : BasePool := (.node gPool1p37_pool37_part_0483
    gPool1p37_pool37_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0486 : BasePool := (.leaf ⟨((4435, -920, 1720), (-1880,
    -3155, 3160), (520, -3560, -3245)),
    1, 0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0487 : BasePool := (.leaf ⟨((-2405, -4160, 620), (-1360,
    1445, 4420), (-3980, 2020, -1885)), 2, 0,
    10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0488 : BasePool := (.node gPool1p37_pool37_part_0486
    gPool1p37_pool37_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0489 : BasePool := (.node gPool1p37_pool37_part_0485
    gPool1p37_pool37_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0490 : BasePool := (.node gPool1p37_pool37_part_0482
    gPool1p37_pool37_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0491 : BasePool := (.leaf ⟨((-1377, -4386, -1530), (2790,
    495, -3930), (3714,
    -1998, 2385)), 0, 1, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0492 : BasePool := (.leaf ⟨((3951, -282, -2790), (2718,
    -801, 3930), (-690, -4770,
    -495)), 0, 1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0493 : BasePool := (.node gPool1p37_pool37_part_0491
    gPool1p37_pool37_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0494 : BasePool := (.leaf ⟨((4195, -2420, 140), (2380,
    4165,
    680), (-460, -520,
    4795)), 2, 0, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0495 : BasePool := (.leaf ⟨((4195, -2180, -1060), (-2020,
    -4315, 880), (-1340, -320,
    -4645)), 2, 0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0496 : BasePool := (.node gPool1p37_pool37_part_0494
    gPool1p37_pool37_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0497 : BasePool := (.node gPool1p37_pool37_part_0493
    gPool1p37_pool37_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0498 : BasePool := (.leaf ⟨((-3995, -340, -2720), (-2740,
    355, 3980),
    (-80, 4820, -485)), 3, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0499 : BasePool := (.leaf ⟨((-495, 3930, 2790), (-1998,
    2385, -3714), (-4386,
    -1530, 1377)), 0, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0500 : BasePool := (.node gPool1p37_pool37_part_0498
    gPool1p37_pool37_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0501 : BasePool := (.leaf ⟨((639, -1902, 4410), (3402,
    -2961, -1770), (3390,
    3330, 945)), 0, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0502 : BasePool := (.leaf ⟨((-4305, 594, 2142), (-810,
    -4767, -306), (2070, -630,
    4335)), 0, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0503 : BasePool := (.node gPool1p37_pool37_part_0501
    gPool1p37_pool37_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0504 : BasePool := (.node gPool1p37_pool37_part_0500
    gPool1p37_pool37_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0505 : BasePool := (.node gPool1p37_pool37_part_0497
    gPool1p37_pool37_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0506 : BasePool := (.node gPool1p37_pool37_part_0490
    gPool1p37_pool37_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0507 : BasePool := (.node gPool1p37_pool37_part_0475
    gPool1p37_pool37_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0508 : BasePool := (.node gPool1p37_pool37_part_0444
    gPool1p37_pool37_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0509 : BasePool := (.node gPool1p37_pool37_part_0381
    gPool1p37_pool37_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37_part_0510 : BasePool := (.node gPool1p37_pool37_part_0254
    gPool1p37_pool37_part_0509)

/-- Generated certificate root. -/
noncomputable def pool37 : BasePool := gPool1p37_pool37_part_0510

theorem pool37_ok : poolValid 17 19 dirs17 dirs19 pool37 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
