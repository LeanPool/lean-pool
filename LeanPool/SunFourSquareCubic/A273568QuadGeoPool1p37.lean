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
noncomputable abbrev gPool1p37_pool37Part0000 : BasePool := (.leaf ⟨((845, -4480, -1640), (-3616,
    485, -3188), (3112, 1780, -3259)), 2, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0001 : BasePool := (.leaf ⟨((-2531, 2740, 3092), (-508,
    -3805,
    2956), (4100, 1220, 2275)), 2, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0002 : BasePool := (.node gPool1p37_pool37Part0000
    gPool1p37_pool37Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0003 : BasePool := (.leaf ⟨((-4627, -880, -1136), (1360,
    -1445,
    -4420), (464, -4540, 1627)), 2, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0004 : BasePool := (.leaf ⟨((-4429, 1760, -872), (-128,
    -2405,
    -4204), (-1960, -3820, 2245)), 2, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0005 : BasePool := (.node gPool1p37_pool37Part0003
    gPool1p37_pool37Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0006 : BasePool := (.node gPool1p37_pool37Part0002
    gPool1p37_pool37Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0007 : BasePool := (.leaf ⟨((4475, 1220, -1400),
    (-956, 4645, 992), (1592, -640, 4531)), 2, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0008 : BasePool := (.leaf ⟨((4573, 1540, -436), (340,
    355,
    4820), (1564, -4580, 227)), 2, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0009 : BasePool := (.node gPool1p37_pool37Part0007
    gPool1p37_pool37Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0010 : BasePool := (.leaf ⟨((-157, 3740, 3076), (3860,
    1955,
    -2180), (-2924, 2380, -3043)), 2, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0011 : BasePool := (.leaf ⟨((-3643, -340, -3176), (1580,
    3995,
    -2240), (2776, -2720, -2893)), 2, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0012 : BasePool := (.node gPool1p37_pool37Part0010
    gPool1p37_pool37Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0013 : BasePool := (.node gPool1p37_pool37Part0009
    gPool1p37_pool37Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0014 : BasePool := (.node gPool1p37_pool37Part0006
    gPool1p37_pool37Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0015 : BasePool := (.leaf ⟨((3013, -2840,
    2516), (3400, 595, -3400), (1684, 3880, 2363)), 2, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0016 : BasePool := (.leaf ⟨((3805, -1220, -2740),
    (-2956, -2275, -3092), (-508, 4100, -2531)), 2, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0017 : BasePool := (.node gPool1p37_pool37Part0015
    gPool1p37_pool37Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0018 : BasePool := (.leaf ⟨((4379, 1460,
    -1472), (-1972, 3995, -1904), (640, 2320, 4205)), 2, 3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0019 : BasePool := (.leaf ⟨((3661, -1400, -2848),
    (-2248, 1925, -3836), (2240, 4220, 805)), 2, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0020 : BasePool := (.node gPool1p37_pool37Part0018
    gPool1p37_pool37Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0021 : BasePool := (.node gPool1p37_pool37Part0017
    gPool1p37_pool37Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0022 : BasePool := (.leaf ⟨((3365, -1024,
    -3332), (-2720, 2125, -3400), (2180, 4232, 901)), 2, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0023 : BasePool := (.leaf ⟨((-4315, -508, -2144),
    (-2180, 1669, 3992), (320, 4520, -1715)), 2, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0024 : BasePool := (.node gPool1p37_pool37Part0022
    gPool1p37_pool37Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0025 : BasePool := (.leaf ⟨((845, -4480, -1640),
    (-4000, -1573, 2236), (-2600, 964, -3973)), 2, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0026 : BasePool := (.leaf ⟨((-4475, 388, -1816), (-700,
    -4741, 712), (-1720, 920, 4435)), 2, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0027 : BasePool := (.node gPool1p37_pool37Part0025
    gPool1p37_pool37Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0028 : BasePool := (.node gPool1p37_pool37Part0024
    gPool1p37_pool37Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0029 : BasePool := (.node gPool1p37_pool37Part0021
    gPool1p37_pool37Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0030 : BasePool := (.node gPool1p37_pool37Part0014
    gPool1p37_pool37Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0031 : BasePool := (.leaf ⟨((-4805, 40, 620), (-520,
    2387,
    -4184), (-340, -4216, -2363)), 2, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0032 : BasePool := (.leaf ⟨((3995,
    2516, -1088), (1580, -3685, -2720), (-2240, 1888, -3859)), 2, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0033 : BasePool := (.node gPool1p37_pool37Part0031
    gPool1p37_pool37Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0034 : BasePool := (.leaf ⟨((3245, 3272, -1496), (-3560,
    2629, -1972), (-520, 2420, 4165)), 2, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0035 : BasePool := (.leaf ⟨((-3155, -1400, -3400), (-920,
    -4037, 2516), (-3560, 2284, 2363)), 2, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0036 : BasePool := (.node gPool1p37_pool37Part0034
    gPool1p37_pool37Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0037 : BasePool := (.node gPool1p37_pool37Part0033
    gPool1p37_pool37Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0038 : BasePool := (.leaf ⟨((-3365, 3376, -868), (-3280,
    -3475, -800), (-1180, 32, 4699)), 2, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0039 : BasePool := (.leaf ⟨((2995, -3584, -1288), (1120,
    2395, -4060), (3640, 2212, 2309)), 2, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0040 : BasePool := (.node gPool1p37_pool37Part0038
    gPool1p37_pool37Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0041 : BasePool := (.leaf ⟨((2875, -3692, 1256), (3500,
    3131, 1192), (-1720, 200, 4525)), 2, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0042 : BasePool := (.leaf ⟨((3995, 1360, -2380), (-752,
    4589, 1360), (2636, -752, 3995)), 3, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0043 : BasePool := (.node gPool1p37_pool37Part0041
    gPool1p37_pool37Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0044 : BasePool := (.node gPool1p37_pool37Part0040
    gPool1p37_pool37Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0045 : BasePool := (.node gPool1p37_pool37Part0037
    gPool1p37_pool37Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0046 : BasePool := (.leaf ⟨((275, 4000, 2720), (1568,
    -2651,
    3740), (4576, 668, -1445)), 3, 1, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0047 : BasePool := (.leaf ⟨((-901, -68, 4760), (-4540,
    -1445, -880), (1432, -4624, 205)), 3, 1, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0048 : BasePool := (.node gPool1p37_pool37Part0046
    gPool1p37_pool37Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0049 : BasePool := (.leaf ⟨((3355, -1360, 3220), (368,
    -4301, -2200), (3476, 1768, -2875)), 3, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0050 : BasePool := (.leaf ⟨((-2483, -1144, 4000), (56,
    -4667, -1300), (4160, -620, 2405)), 3, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0051 : BasePool := (.node gPool1p37_pool37Part0049
    gPool1p37_pool37Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0052 : BasePool := (.node gPool1p37_pool37Part0048
    gPool1p37_pool37Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0053 : BasePool := (.leaf ⟨((-2531, 3092, 2740), (4100,
    2275, 1220), (-508, 2956, -3805)), 3, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0054 : BasePool := (.leaf ⟨((-4627, -1136, -880), (464,
    1627, -4540), (1360, -4420, -1445)), 3, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0055 : BasePool := (.node gPool1p37_pool37Part0053
    gPool1p37_pool37Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0056 : BasePool := (.leaf ⟨((5, 4840, -220), (2728, 179,
    4000), (4004, -128, -2725)), 3, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0057 : BasePool := (.leaf ⟨((-4475, 1400, -1220), (-1592,
    -4531, 640), (-956, 992, 4645)), 3, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0058 : BasePool := (.node gPool1p37_pool37Part0056
    gPool1p37_pool37Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0059 : BasePool := (.node gPool1p37_pool37Part0055
    gPool1p37_pool37Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0060 : BasePool := (.node gPool1p37_pool37Part0052
    gPool1p37_pool37Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0061 : BasePool := (.node gPool1p37_pool37Part0045
    gPool1p37_pool37Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0062 : BasePool := (.node gPool1p37_pool37Part0030
    gPool1p37_pool37Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0063 : BasePool := (.leaf ⟨((-1459, 4288, -1720), (4000,
    2075, 1780), (2312, -884,
    -4165)), 3, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0064 : BasePool := (.leaf ⟨((-2851, -2060, 3332), (668,
    3805, 2924), (-3860, 2180,
    -1955)), 3, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0065 : BasePool := (.node gPool1p37_pool37Part0063
    gPool1p37_pool37Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0066 : BasePool := (.leaf ⟨((3805, -2980, 340), (404,
    -35,
    -4828), (2972, 3820,
    221)), 3, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0067 : BasePool := (.leaf ⟨((1915, -4420, 520), (-2236,
    -1445, -4048), (3848, 1360, -2611)),
    3, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0068 : BasePool := (.node gPool1p37_pool37Part0066
    gPool1p37_pool37Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0069 : BasePool := (.node gPool1p37_pool37Part0065
    gPool1p37_pool37Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0070 : BasePool := (.leaf ⟨((1915, -3880, -2180), (-3544,
    -2765, 1808), (-2692, 880,
    -3931)), 3, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0071 : BasePool := (.leaf ⟨((-3451, -680, 3332), (3032,
    -2765, 2576), (1540, 3920, 2395)),
    3, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0072 : BasePool := (.node gPool1p37_pool37Part0070
    gPool1p37_pool37Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0073 : BasePool := (.leaf ⟨((4741, 920, 388), (-712,
    4435,
    -1816), (-700, 1720, 4475)), 3,
    2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0074 : BasePool := (.leaf ⟨((3155, -1880, -3160), (-2296,
    2245, -3628), (2872, 3860, 571)), 3, 2, 14,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0075 : BasePool := (.node gPool1p37_pool37Part0073
    gPool1p37_pool37Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0076 : BasePool := (.node gPool1p37_pool37Part0072
    gPool1p37_pool37Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0077 : BasePool := (.node gPool1p37_pool37Part0069
    gPool1p37_pool37Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0078 : BasePool := (.leaf ⟨((3995, -2720, -340), (224,
    -275,
    4832), (-2732, -4000,
    -101)), 3, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0079 : BasePool := (.leaf ⟨((-3451, 1660, -2968), (-3332,
    -805, 3424), (680, 4480, 1715)),
    3, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0080 : BasePool := (.node gPool1p37_pool37Part0078
    gPool1p37_pool37Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0081 : BasePool := (.leaf ⟨((3995, 2320, 1460), (-1904,
    4205, -1472), (-1972, 640, 4379)),
    3, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0082 : BasePool := (.leaf ⟨((3643, 3176, 340), (2776,
    -2893,
    -2720), (-1580, 2240, -3995)), 3, 4,
    1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0083 : BasePool := (.node gPool1p37_pool37Part0081
    gPool1p37_pool37Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0084 : BasePool := (.node gPool1p37_pool37Part0080
    gPool1p37_pool37Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0085 : BasePool := (.leaf ⟨((157, -3076, -3740), (-2924,
    -3043, 2380), (-3860, 2180,
    -1955)), 3, 4, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0086 : BasePool := (.leaf ⟨((-4379, 1472, -1460), (-640,
    -4205, -2320), (-1972, -1904,
    3995)), 3, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0087 : BasePool := (.node gPool1p37_pool37Part0085
    gPool1p37_pool37Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0088 : BasePool := (.leaf ⟨((3661, -2848, -1400), (2240,
    805, 4220), (-2248, -3836,
    1925)), 3, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0089 : BasePool := (.leaf ⟨((-1115, 3644, 2992), (2620,
    3035, -2720), (-3920, 992, -2669)),
    3, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0090 : BasePool := (.node gPool1p37_pool37Part0088
    gPool1p37_pool37Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0091 : BasePool := (.node gPool1p37_pool37Part0087
    gPool1p37_pool37Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0092 : BasePool := (.node gPool1p37_pool37Part0084
    gPool1p37_pool37Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0093 : BasePool := (.node gPool1p37_pool37Part0077
    gPool1p37_pool37Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0094 : BasePool := (.leaf ⟨((-3995, 1088, -2516), (-2240,
    -3859,
    1888), (-1580, 2720, 3685)), 3, 5, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0095 : BasePool := (.leaf ⟨((1925, -3836, -2248), (4220,
    805, 2240),
    (-1400, -2848, 3661)), 3, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0096 : BasePool := (.node gPool1p37_pool37Part0094
    gPool1p37_pool37Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0097 : BasePool := (.leaf ⟨((-1075, -752, 4664), (2000,
    4261, 1148),
    (-4280, 2180, -635)), 3, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0098 : BasePool := (.leaf ⟨((-3365, -868, 3376), (-1180,
    4699, 32), (-3280,
    -800, -3475)), 3, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0099 : BasePool := (.node gPool1p37_pool37Part0097
    gPool1p37_pool37Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0100 : BasePool := (.node gPool1p37_pool37Part0096
    gPool1p37_pool37Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0101 : BasePool := (.leaf ⟨((-3365, 3332, 1024), (2180,
    901,
    4232),
    (2720, 3400, -2125)), 3, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0102 : BasePool := (.leaf ⟨((4315, 2144, 508), (-320,
    1715,
    -4520), (-2180,
    3992, 1669)), 3, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0103 : BasePool := (.node gPool1p37_pool37Part0101
    gPool1p37_pool37Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0104 : BasePool := (.leaf ⟨((4795, -628, -296), (460,
    4421,
    -1928), (520,
    1880, 4435)), 3, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0105 : BasePool := (.leaf ⟨((4835, -308, 44), (220, 3869,
    2908), (-220, -2900,
    3875)), 3, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0106 : BasePool := (.node gPool1p37_pool37Part0104
    gPool1p37_pool37Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0107 : BasePool := (.node gPool1p37_pool37Part0103
    gPool1p37_pool37Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0108 : BasePool := (.node gPool1p37_pool37Part0100
    gPool1p37_pool37Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0109 : BasePool := (.leaf ⟨((-3995, -2740, -80), (-2380,
    3397,
    2504), (-1360, 2104, -4147)), 3, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0110 : BasePool := (.leaf ⟨((2747, -2804, -2840), (-1804,
    2203,
    -3920), (3560, 3280, 205)), 4, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0111 : BasePool := (.node gPool1p37_pool37Part0109
    gPool1p37_pool37Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0112 : BasePool := (.leaf ⟨((3997, -1804, 2060), (-796,
    -4253,
    -2180), (2620, 1460, -3805)), 4, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0113 : BasePool := (.leaf ⟨((-4771, 340, 772), (-572,
    1955,
    -4396),
    (-620, -4420, -1885)), 4, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0114 : BasePool := (.node gPool1p37_pool37Part0112
    gPool1p37_pool37Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0115 : BasePool := (.node gPool1p37_pool37Part0111
    gPool1p37_pool37Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0116 : BasePool := (.leaf ⟨((3101, 1660, -3332), (-1868,
    4445, 476), (3220, 980, 3485)), 4, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0117 : BasePool := (.leaf ⟨((-4667, 980, -856), (340,
    3995,
    2720),
    (1256, 2560, -3917)), 4, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0118 : BasePool := (.node gPool1p37_pool37Part0116
    gPool1p37_pool37Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0119 : BasePool := (.leaf ⟨((-1075, 4720, -200), (-1264,
    -485,
    -4652), (-4552, -980, 1339)), 4, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0120 : BasePool := (.leaf ⟨((3997, 2060, -1804), (2620,
    -3805, 1460),
    (-796, -2180, -4253)), 4, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0121 : BasePool := (.node gPool1p37_pool37Part0119
    gPool1p37_pool37Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0122 : BasePool := (.node gPool1p37_pool37Part0118
    gPool1p37_pool37Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0123 : BasePool := (.node gPool1p37_pool37Part0115
    gPool1p37_pool37Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0124 : BasePool := (.node gPool1p37_pool37Part0108
    gPool1p37_pool37Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0125 : BasePool := (.node gPool1p37_pool37Part0093
    gPool1p37_pool37Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0126 : BasePool := (.node gPool1p37_pool37Part0062
    gPool1p37_pool37Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0127 : BasePool := (.leaf ⟨((-4435, -920, 1720), (-1544,
    -955, -4492), (1192, -4660, 581)), 4, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0128 : BasePool := (.leaf ⟨((-2387, -520, 4184), (40,
    4805,
    620), (-4216, 340, -2363)), 4, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0129 : BasePool := (.node gPool1p37_pool37Part0127
    gPool1p37_pool37Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0130 : BasePool := (.leaf ⟨((3301, 320, -3532), (3232,
    1715,
    3176), (1460, -4520, 955)), 4, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0131 : BasePool := (.leaf ⟨((4795,
    680, 140), (-56, -595, 4808), (692, -4760, -581)), 4, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0132 : BasePool := (.node gPool1p37_pool37Part0130
    gPool1p37_pool37Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0133 : BasePool := (.node gPool1p37_pool37Part0129
    gPool1p37_pool37Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0134 : BasePool := (.leaf ⟨((3269, 3400, 1108), (-3208,
    2125, 2944), (1580, -2720, 3685)), 4, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0135 : BasePool := (.leaf ⟨((-187,
    -4760, -884), (2600, -845, 4000), (-4084, -320, 2587)), 4, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0136 : BasePool := (.node gPool1p37_pool37Part0134
    gPool1p37_pool37Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0137 : BasePool := (.leaf ⟨((-1339,
    -980, 4552), (-4652, 485, -1264), (-200, -4720, -1075)), 4, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0138 : BasePool := (.leaf ⟨((-4259, 740,
    -2188), (212, -4445, -1916), (-2300, -1780, 3875)), 4, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0139 : BasePool := (.node gPool1p37_pool37Part0137
    gPool1p37_pool37Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0140 : BasePool := (.node gPool1p37_pool37Part0136
    gPool1p37_pool37Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0141 : BasePool := (.node gPool1p37_pool37Part0133
    gPool1p37_pool37Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0142 : BasePool := (.leaf ⟨((2851, -3820, -868), (3868,
    2915, -124), (620, -620, 4765)), 4, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0143 : BasePool := (.leaf ⟨((3077, -1880, -3236), (3400,
    3155, 1400), (1564, -3160, 3323)), 4, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0144 : BasePool := (.node gPool1p37_pool37Part0142
    gPool1p37_pool37Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0145 : BasePool := (.leaf ⟨((3269, 1108, 3400), (-1580,
    -3685, 2720), (3208, -2944, -2125)), 4, 4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0146 : BasePool := (.leaf ⟨((-187, -884, -4760), (4084,
    -2587, 320), (-2600, -4000, 845)), 4, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0147 : BasePool := (.node gPool1p37_pool37Part0145
    gPool1p37_pool37Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0148 : BasePool := (.node gPool1p37_pool37Part0144
    gPool1p37_pool37Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0149 : BasePool := (.leaf ⟨((-1619, 1592, 4280), (3880,
    -1915, 2180), (2408, 4156, -635)), 4, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0150 : BasePool := (.leaf ⟨((4685, 520, 1120), (-1208,
    1019,
    4580), (256, -4708, 1115)), 4, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0151 : BasePool := (.node gPool1p37_pool37Part0149
    gPool1p37_pool37Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0152 : BasePool := (.leaf ⟨((-1339, 4552, -980), (200,
    1075,
    4720), (4652, 1264, -485)), 4, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0153 : BasePool := (.leaf ⟨((-4259,
    -2188, 740), (2300, -3875, 1780), (-212, 1916, 4445)), 4, 4, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0154 : BasePool := (.node gPool1p37_pool37Part0152
    gPool1p37_pool37Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0155 : BasePool := (.node gPool1p37_pool37Part0151
    gPool1p37_pool37Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0156 : BasePool := (.node gPool1p37_pool37Part0148
    gPool1p37_pool37Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0157 : BasePool := (.node gPool1p37_pool37Part0141
    gPool1p37_pool37Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0158 : BasePool := (.leaf ⟨((-2851, 868, 3820), (-620,
    -4765, 620), (3868, -124, 2915)), 4, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0159 : BasePool := (.leaf ⟨((1715, -320, -4520), (-3232,
    3301, -1460), (3176, 3532, 955)), 4, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0160 : BasePool := (.node gPool1p37_pool37Part0158
    gPool1p37_pool37Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0161 : BasePool := (.leaf ⟨((-595, 3400, 3400), (-2840,
    -3013, 2516), (3880, -1684, 2363)), 4, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0162 : BasePool := (.leaf ⟨((3565, 2576, -2032), (-3280,
    2725, -2300), (-80, 3068, 3749)), 4, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0163 : BasePool := (.node gPool1p37_pool37Part0161
    gPool1p37_pool37Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0164 : BasePool := (.node gPool1p37_pool37Part0160
    gPool1p37_pool37Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0165 : BasePool := (.leaf ⟨((2915, -1796, -3428), (2420,
    4195, -140), (3020, -1628, 3421)), 4, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0166 : BasePool := (.leaf ⟨((3995, 1972, -1904), (1460,
    -4379, -1472), (-2320, 640, -4205)), 4, 5, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0167 : BasePool := (.node gPool1p37_pool37Part0165
    gPool1p37_pool37Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0168 : BasePool := (.leaf ⟨((3685, -2896, -1228), (880,
    2765, -3880), (3020, 2728, 2629)), 4, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0169 : BasePool := (.leaf ⟨((-845,
    1376, 4568), (320, 4645, -1340), (-4760, 68, -901)), 4, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0170 : BasePool := (.node gPool1p37_pool37Part0168
    gPool1p37_pool37Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0171 : BasePool := (.node gPool1p37_pool37Part0167
    gPool1p37_pool37Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0172 : BasePool := (.node gPool1p37_pool37Part0164
    gPool1p37_pool37Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0173 : BasePool := (.leaf ⟨((-2845, 3700, 1300), (3740,
    3043, -476), (-1180, 724, -4643)), 4, 5, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0174 : BasePool := (.leaf ⟨((4795, -628, 296), (460,
    4421,
    1928), (-520, -1880, 4435)), 4, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0175 : BasePool := (.node gPool1p37_pool37Part0173
    gPool1p37_pool37Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0176 : BasePool := (.leaf ⟨((-3805, -2060, -2180), (2620,
    -3997, -796), (-1460, -1804, 4253)), 4, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0177 : BasePool := (.leaf ⟨((-2555, 1892, 3656), (-3740,
    731, -2992), (-1720, -4400, 1075)), 4, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0178 : BasePool := (.node gPool1p37_pool37Part0176
    gPool1p37_pool37Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0179 : BasePool := (.node gPool1p37_pool37Part0175
    gPool1p37_pool37Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0180 : BasePool := (.leaf ⟨((3565, -2032, 2576), (-80,
    3749,
    3068), (-3280, -2300, 2725)), 4, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0181 : BasePool := (.leaf ⟨((-2915, 3428, 1796), (3020,
    3421, -1628), (-2420, 140, -4195)), 4, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0182 : BasePool := (.node gPool1p37_pool37Part0180
    gPool1p37_pool37Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0183 : BasePool := (.leaf ⟨((-3995, 1904, -1972), (2320,
    4205, -640), (1460, -1472, -4379)), 4, 6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0184 : BasePool := (.leaf ⟨((-2555, 3656, 1892), (-1720,
    1075, -4400), (-3740, -2992, 731)), 4, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0185 : BasePool := (.node gPool1p37_pool37Part0183
    gPool1p37_pool37Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0186 : BasePool := (.node gPool1p37_pool37Part0182
    gPool1p37_pool37Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0187 : BasePool := (.node gPool1p37_pool37Part0179
    gPool1p37_pool37Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0188 : BasePool := (.node gPool1p37_pool37Part0172
    gPool1p37_pool37Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0189 : BasePool := (.node gPool1p37_pool37Part0157
    gPool1p37_pool37Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0190 : BasePool := (.leaf ⟨((3685, -1228, -2896), (3020,
    2629, 2728), (880, -3880,
    2765)), 4, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0191 : BasePool := (.leaf ⟨((-845, 4568, 1376), (-4760,
    -901, 68), (320, -1340, 4645)), 4,
    6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0192 : BasePool := (.node gPool1p37_pool37Part0190
    gPool1p37_pool37Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0193 : BasePool := (.leaf ⟨((4165, 392, 2444), (680,
    -4781,
    -392), (2380, 680, -4165)), 4, 6,
    17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0194 : BasePool := (.leaf ⟨((1615, -3230, -3230), (4522,
    1615, 646), (646, -3230, 3553)), 1, 2, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0195 : BasePool := (.node gPool1p37_pool37Part0193
    gPool1p37_pool37Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0196 : BasePool := (.node gPool1p37_pool37Part0192
    gPool1p37_pool37Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0197 : BasePool := (.leaf ⟨((1615, 4370, 1330), (3230,
    -95,
    -3610), (-3230, 2090, -2945)), 3, 0,
    18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0198 : BasePool := (.leaf ⟨((-3995, 2720, 340), (1360,
    1445,
    4420), (2380, 3740, -1955)), 3, 0, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0199 : BasePool := (.node gPool1p37_pool37Part0197
    gPool1p37_pool37Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0200 : BasePool := (.leaf ⟨((-3825, 2550, -1530), (-2958,
    -3519, 1530), (-306, 2142, 4335)), 0, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0201 : BasePool := (.leaf ⟨((-255, 4590, 1530), (3330,
    -945,
    3390), (3510, 1230, -3105)), 0, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0202 : BasePool := (.node gPool1p37_pool37Part0200
    gPool1p37_pool37Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0203 : BasePool := (.node gPool1p37_pool37Part0199
    gPool1p37_pool37Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0204 : BasePool := (.node gPool1p37_pool37Part0196
    gPool1p37_pool37Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0205 : BasePool := (.leaf ⟨((-595, 3400, 3400), (4760,
    901,
    -68), (-680, 3332, -3451)), 4, 6, 0,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0206 : BasePool := (.leaf ⟨((-1935, -3726, -2418),
    (-3930,
    207, 2826), (-2070, 3090, -3105)), 0, 5, 13,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0207 : BasePool := (.node gPool1p37_pool37Part0205
    gPool1p37_pool37Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0208 : BasePool := (.leaf ⟨((255, -4590, 1530), (4770,
    495,
    690), (-810, 1470, 4545)), 0, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0209 : BasePool := (.leaf ⟨((1955, -3740, -2380), (-3740,
    5,
    -3080), (2380, 3080, -2885)), 3, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0210 : BasePool := (.node gPool1p37_pool37Part0208
    gPool1p37_pool37Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0211 : BasePool := (.node gPool1p37_pool37Part0207
    gPool1p37_pool37Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0212 : BasePool := (.leaf ⟨((3519, 1530, -2958), (-3090,
    3105, -2070), (1242, 3390, 3231)), 0, 2,
    15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0213 : BasePool := (.leaf ⟨((-495, 4590, 1470), (2310,
    -1071, 4122), (4230, 1122, -2079)), 0, 5, 2,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0214 : BasePool := (.node gPool1p37_pool37Part0212
    gPool1p37_pool37Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0215 : BasePool := (.leaf ⟨((-495, -4554, 1578), (690,
    1503,
    4554), (-4770, 690, 495)), 0, 5, 13,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0216 : BasePool := (.leaf ⟨((495, 2310, 4230), (4590,
    1071,
    -1122), (-1470, 4122, -2079)), 0, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0217 : BasePool := (.node gPool1p37_pool37Part0215
    gPool1p37_pool37Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0218 : BasePool := (.node gPool1p37_pool37Part0214
    gPool1p37_pool37Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0219 : BasePool := (.node gPool1p37_pool37Part0211
    gPool1p37_pool37Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0220 : BasePool := (.node gPool1p37_pool37Part0204
    gPool1p37_pool37Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0221 : BasePool := (.leaf ⟨((495, -1470, -4590), (-4230,
    2079, -1122), (2310, 4122,
    -1071)), 0, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0222 : BasePool := (.leaf ⟨((-2145, 3978, 1746), (-3330,
    -255, -3510), (-2790, -2754,
    2847)), 0, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0223 : BasePool := (.node gPool1p37_pool37Part0221
    gPool1p37_pool37Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0224 : BasePool := (.leaf ⟨((-4305, -198, 2214), (-1170,
    4305, -1890), (-1890,
    -2214, -3873)), 0, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0225 : BasePool := (.leaf ⟨((925, 868, -4676), (-3500,
    -3101, -1268), (-3220, 3620,
    35)), 1, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0226 : BasePool := (.node gPool1p37_pool37Part0224
    gPool1p37_pool37Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0227 : BasePool := (.node gPool1p37_pool37Part0223
    gPool1p37_pool37Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0228 : BasePool := (.leaf ⟨((-595, -4024, -2632), (-680,
    -2555, 4060), (-4760,
    868, -251)), 1, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0229 : BasePool := (.leaf ⟨((-4573, -1564, 340), (-1036,
    3677, 2980), (-1220, 2740,
    -3805)), 2, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0230 : BasePool := (.node gPool1p37_pool37Part0228
    gPool1p37_pool37Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0231 : BasePool := (.leaf ⟨((-3077, 1564, -3400), (-3236,
    -3323, 1400), (-1880,
    3160, 3155)), 2, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0232 : BasePool := (.leaf ⟨((3475, -2144, -2608), (2720,
    3995, 340), (2000, -1708,
    4069)), 2, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0233 : BasePool := (.node gPool1p37_pool37Part0231
    gPool1p37_pool37Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0234 : BasePool := (.node gPool1p37_pool37Part0230
    gPool1p37_pool37Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0235 : BasePool := (.node gPool1p37_pool37Part0227
    gPool1p37_pool37Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0236 : BasePool := (.leaf ⟨((-3077, -3400, 1564), (1880,
    -3155,
    -3160), (3236, -1400, 3323)), 3, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0237 : BasePool := (.leaf ⟨((-3475, 2608, 2144), (2000,
    4069, -1708),
    (-2720, -340, -3995)), 3, 5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0238 : BasePool := (.node gPool1p37_pool37Part0236
    gPool1p37_pool37Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0239 : BasePool := (.leaf ⟨((2245, 872, -4204), (-1960,
    4429,
    -128), (3820, 1760, 2405)), 4, 5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0240 : BasePool := (.leaf ⟨((1715, -2144, -3992), (320,
    4315, -2180),
    (4520, 508, 1669)), 4, 5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0241 : BasePool := (.node gPool1p37_pool37Part0239
    gPool1p37_pool37Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0242 : BasePool := (.node gPool1p37_pool37Part0238
    gPool1p37_pool37Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0243 : BasePool := (.leaf ⟨((-3995, 1580, 2240), (340,
    -3643,
    3176), (2720, 2776, 2893)), 4, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0244 : BasePool := (.leaf ⟨((3995, -2240, -1580), (2720,
    2893, 2776),
    (-340, -3176, 3643)), 4, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0245 : BasePool := (.node gPool1p37_pool37Part0243
    gPool1p37_pool37Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0246 : BasePool := (.leaf ⟨((-3995, 1360, -2380), (-2720,
    -1445,
    3740), (340, 4420, 1955)), 2, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0247 : BasePool := (.leaf ⟨((1935, 2070, -3930), (1530,
    -4335, -1530),
    (-4170, -630, -2385)), 0, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0248 : BasePool := (.node gPool1p37_pool37Part0246
    gPool1p37_pool37Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0249 : BasePool := (.node gPool1p37_pool37Part0245
    gPool1p37_pool37Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0250 : BasePool := (.node gPool1p37_pool37Part0242
    gPool1p37_pool37Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0251 : BasePool := (.node gPool1p37_pool37Part0235
    gPool1p37_pool37Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0252 : BasePool := (.node gPool1p37_pool37Part0220
    gPool1p37_pool37Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0253 : BasePool := (.node gPool1p37_pool37Part0189
    gPool1p37_pool37Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0254 : BasePool := (.node gPool1p37_pool37Part0126
    gPool1p37_pool37Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0255 : BasePool := (.leaf ⟨((-3825, 2958, -306), (1530,
    2385, 3930), (2550, 3006, -2817)), 0, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0256 : BasePool := (.leaf ⟨((-4165, -520, -2420), (-2312,
    2509, 3440), (884, 4112, -2405)), 2, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0257 : BasePool := (.node gPool1p37_pool37Part0255
    gPool1p37_pool37Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0258 : BasePool := (.leaf ⟨((3995, -2240, -1580), (-1088,
    -3859, 2720), (-2516, -1888, -3685)), 4, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0259 : BasePool := (.leaf ⟨((901, -3640, 3068), (-1768,
    -3155, -3224), (4420, -520, -1915)), 4, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0260 : BasePool := (.node gPool1p37_pool37Part0258
    gPool1p37_pool37Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0261 : BasePool := (.node gPool1p37_pool37Part0257
    gPool1p37_pool37Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0262 : BasePool := (.leaf ⟨((3995, -1580, -2240), (-2516,
    -3685, -1888), (-1088, 2720, -3859)), 4,
    2, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0263 : BasePool := (.leaf ⟨((-157, -3860, 2924), (-3740,
    1955, 2380), (-3076, -2180, -3043)), 3, 2,
    1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0264 : BasePool := (.node gPool1p37_pool37Part0262
    gPool1p37_pool37Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0265 : BasePool := (.leaf ⟨((157, -2924, 3860), (-3076,
    -3043, -2180), (3740, -2380, -1955)), 2,
    1, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0266 : BasePool := (.leaf ⟨((-4335, 1530, 1530), (-2142,
    -3519, -2550), (306, -2958, 3825)), 0, 4, 0,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0267 : BasePool := (.node gPool1p37_pool37Part0265
    gPool1p37_pool37Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0268 : BasePool := (.node gPool1p37_pool37Part0264
    gPool1p37_pool37Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0269 : BasePool := (.node gPool1p37_pool37Part0261
    gPool1p37_pool37Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0270 : BasePool := (.leaf ⟨((-3519, -2550, -2142), (2958,
    -3825, -306), (-1530,
    -1530, 4335)), 0, 2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0271 : BasePool := (.leaf ⟨((2945, 3610, -1330), (-3838,
    2641, -1330), (-266, 1862,
    4465)), 3, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0272 : BasePool := (.node gPool1p37_pool37Part0270
    gPool1p37_pool37Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0273 : BasePool := (.leaf ⟨((1615, 4370, -1330), (-4522,
    1729, 190), (646, 1178,
    4655)), 4, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0274 : BasePool := (.leaf ⟨((2915, 2420, -3020), (3820,
    -2405, 1760), (-620, -3440,
    -3355)), 2, 0, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0275 : BasePool := (.node gPool1p37_pool37Part0273
    gPool1p37_pool37Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0276 : BasePool := (.node gPool1p37_pool37Part0272
    gPool1p37_pool37Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0277 : BasePool := (.leaf ⟨((2415, 2970, 2970), (-594,
    3633,
    -3150),
    (-4158, 1206, 2175)), 0, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0278 : BasePool := (.leaf ⟨((-3951, -690, -2718), (-2790,
    495, 3930), (-282,
    4770, -801)), 0, 2, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0279 : BasePool := (.node gPool1p37_pool37Part0277
    gPool1p37_pool37Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0280 : BasePool := (.leaf ⟨((-495, 4770, -690), (1578,
    -495,
    -4554), (-4554,
    -690, -1503)), 0, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0281 : BasePool := (.leaf ⟨((2385, -3930, -1530), (-3006,
    -2817, 2550), (-2958, -306,
    -3825)), 0, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0282 : BasePool := (.node gPool1p37_pool37Part0280
    gPool1p37_pool37Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0283 : BasePool := (.node gPool1p37_pool37Part0279
    gPool1p37_pool37Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0284 : BasePool := (.node gPool1p37_pool37Part0276
    gPool1p37_pool37Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0285 : BasePool := (.node gPool1p37_pool37Part0269
    gPool1p37_pool37Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0286 : BasePool := (.leaf ⟨((-4205, -640, 2320), (-640,
    -4205, -2320), (2320, -2320, 3565)), 3, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0287 : BasePool := (.leaf ⟨((-2125, -800, 4280), (-2720,
    -3475, -2000), (3400, -3280, 1075)), 3, 0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0288 : BasePool := (.node gPool1p37_pool37Part0286
    gPool1p37_pool37Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0289 : BasePool := (.leaf ⟨((-2405, -1300, -4000),
    (3700, -2845, -1300), (-2000, -3700, 2405)), 4, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0290 : BasePool := (.leaf ⟨((4475, -1220, -1400),
    (-700, 2275, -4220), (1720, 4100, 1925)), 4, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0291 : BasePool := (.node gPool1p37_pool37Part0289
    gPool1p37_pool37Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0292 : BasePool := (.node gPool1p37_pool37Part0288
    gPool1p37_pool37Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0293 : BasePool := (.leaf ⟨((-2405,
    -4000, -1300), (2000, -2405, 3700), (-3700, 1300, 2845)), 4, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0294 : BasePool := (.leaf ⟨((4475, -1400,
    -1220), (-1720, -1925, -4100), (700, 4220, -2275)), 4, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0295 : BasePool := (.node gPool1p37_pool37Part0293
    gPool1p37_pool37Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0296 : BasePool := (.leaf ⟨((1551,
    -4518, 810), (-18, 849, 4770), (-4590, -1530, 255)), 0, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0297 : BasePool := (.leaf ⟨((-2915, -3020,
    -2420), (-2684, -605, 3988), (-2788, 3740, -1309)), 1, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0298 : BasePool := (.node gPool1p37_pool37Part0296
    gPool1p37_pool37Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0299 : BasePool := (.node gPool1p37_pool37Part0295
    gPool1p37_pool37Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0300 : BasePool := (.node gPool1p37_pool37Part0292
    gPool1p37_pool37Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0301 : BasePool := (.leaf ⟨((-2875, -3220, -2200), (-724,
    -2245, 4232), (-3832, 2840, 851)), 1, 3, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0302 : BasePool := (.leaf ⟨((-2875, -2200, -3220), (3832,
    -851, -2840), (724, -4232, 2245)), 1, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0303 : BasePool := (.node gPool1p37_pool37Part0301
    gPool1p37_pool37Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0304 : BasePool := (.leaf ⟨((3685, -3020, -880), (-1228,
    -2629, 3880), (-2896, -2728, -2765)), 2, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0305 : BasePool := (.leaf ⟨((-1883, 1660, -4144), (-4220,
    805, 2240), (1456, 4480, 1133)), 2, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0306 : BasePool := (.node gPool1p37_pool37Part0304
    gPool1p37_pool37Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0307 : BasePool := (.node gPool1p37_pool37Part0303
    gPool1p37_pool37Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0308 : BasePool := (.leaf ⟨((1955, -4420, 340), (-2924,
    -1565, -3532), (3332, 1220, -3299)), 2, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0309 : BasePool := (.leaf ⟨((-1883, -4144, 1660), (1456,
    1133, 4480), (-4220, 2240, 805)), 3, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0310 : BasePool := (.node gPool1p37_pool37Part0308
    gPool1p37_pool37Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0311 : BasePool := (.leaf ⟨((-3685, 880, 3020), (-2896,
    -2765, -2728), (1228, -3880, 2629)), 3, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0312 : BasePool := (.leaf ⟨((-4403, -1960, 496), (-680,
    2555, 4060), (-1904, 3620, -2597)), 3, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0313 : BasePool := (.node gPool1p37_pool37Part0311
    gPool1p37_pool37Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0314 : BasePool := (.node gPool1p37_pool37Part0310
    gPool1p37_pool37Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0315 : BasePool := (.node gPool1p37_pool37Part0307
    gPool1p37_pool37Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0316 : BasePool := (.node gPool1p37_pool37Part0300
    gPool1p37_pool37Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0317 : BasePool := (.node gPool1p37_pool37Part0285
    gPool1p37_pool37Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0318 : BasePool := (.leaf ⟨((2405, -3440, 2420), (4112,
    2509, -520), (-884, 2312,
    4165)), 3, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0319 : BasePool := (.leaf ⟨((2461, -3148, 2740), (2020,
    -1885, -3980), (3652, 3164, 355)),
    3, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0320 : BasePool := (.node gPool1p37_pool37Part0318
    gPool1p37_pool37Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0321 : BasePool := (.leaf ⟨((-2915, 2420, 3020), (-1796,
    -4195, 1628), (3428, -140, 3421)),
    4, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0322 : BasePool := (.leaf ⟨((-2075, -3280, 2900), (-3824,
    -205, -2968), (2132, -3560, -2501)), 4,
    3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0323 : BasePool := (.node gPool1p37_pool37Part0321
    gPool1p37_pool37Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0324 : BasePool := (.node gPool1p37_pool37Part0320
    gPool1p37_pool37Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0325 : BasePool := (.leaf ⟨((-2915, 3020, 2420), (-3428,
    -3421, 140), (1796, -1628,
    4195)), 4, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0326 : BasePool := (.leaf ⟨((4737, -234, -990), (-990,
    -2145, -4230), (-234, 4338, -2145)),
    0, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0327 : BasePool := (.node gPool1p37_pool37Part0325
    gPool1p37_pool37Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0328 : BasePool := (.leaf ⟨((-4069, 1708, -2000), (340,
    3995, 2720), (2608, 2144, -3475)),
    4, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0329 : BasePool := (.leaf ⟨((2021, -3500, -2672), (-172,
    2875, -3896), (4400, 1720, 1075)), 4, 2,
    13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0330 : BasePool := (.node gPool1p37_pool37Part0328
    gPool1p37_pool37Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0331 : BasePool := (.node gPool1p37_pool37Part0327
    gPool1p37_pool37Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0332 : BasePool := (.node gPool1p37_pool37Part0324
    gPool1p37_pool37Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0333 : BasePool := (.leaf ⟨((4069, 2000, -1708), (-2608,
    3475, -2144), (340,
    2720, 3995)), 4, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0334 : BasePool := (.leaf ⟨((3805, -2620, 1460), (-2980,
    -3035, 2320), (-340, -2720,
    -3995)), 4, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0335 : BasePool := (.node gPool1p37_pool37Part0333
    gPool1p37_pool37Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0336 : BasePool := (.leaf ⟨((2097, 990, 4254), (3846,
    -2655,
    -1278), (2070, 3930,
    -1935)), 0, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0337 : BasePool := (.leaf ⟨((2415, 2970, -2970), (4158,
    -2175, 1206), (-594, -3150,
    -3633)), 0, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0338 : BasePool := (.node gPool1p37_pool37Part0336
    gPool1p37_pool37Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0339 : BasePool := (.node gPool1p37_pool37Part0335
    gPool1p37_pool37Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0340 : BasePool := (.leaf ⟨((3805, 340, -2980), (-1460,
    -3995, -2320),
    (-2620, 2720, -3035)), 2, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0341 : BasePool := (.leaf ⟨((3155, -520, 3640), (-520,
    4685,
    1120), (-3640,
    -1120, 2995)), 2, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0342 : BasePool := (.node gPool1p37_pool37Part0340
    gPool1p37_pool37Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0343 : BasePool := (.leaf ⟨((-4525, 200, 1720), (-1720,
    -1075, -4400),
    (200, -4720, 1075)), 2, 0, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0344 : BasePool := (.leaf ⟨((3995, 2560, 980), (-1360,
    3355,
    -3220), (-2380,
    2380, 3485)), 3, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0345 : BasePool := (.node gPool1p37_pool37Part0343
    gPool1p37_pool37Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0346 : BasePool := (.node gPool1p37_pool37Part0342
    gPool1p37_pool37Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0347 : BasePool := (.node gPool1p37_pool37Part0339
    gPool1p37_pool37Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0348 : BasePool := (.node gPool1p37_pool37Part0332
    gPool1p37_pool37Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0349 : BasePool := (.leaf ⟨((3355, 620, 3440), (3020,
    -2915, -2420), (1760, 3820, -2405)), 4, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0350 : BasePool := (.leaf ⟨((-1647, 150, -4554), (-2754,
    3825, 1122), (3630, 2970, -1215)), 0, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0351 : BasePool := (.node gPool1p37_pool37Part0349
    gPool1p37_pool37Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0352 : BasePool := (.leaf ⟨((-2847, 1746, -3510), (2790,
    -2145, -3330), (-2754, -3978, 255)), 0, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0353 : BasePool := (.leaf ⟨((-1915, -4420, 520), (-3068,
    901,
    -3640), (3224, -1768, -3155)), 2, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0354 : BasePool := (.node gPool1p37_pool37Part0352
    gPool1p37_pool37Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0355 : BasePool := (.node gPool1p37_pool37Part0351
    gPool1p37_pool37Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0356 : BasePool := (.leaf ⟨((4147, 1360, -2104),
    (80, 3995, 2740), (2504, -2380, 3397)), 2, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0357 : BasePool := (.leaf ⟨((1133, 4480, -1456), (2240,
    805,
    4220), (4144, -1660, -1883)), 3, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0358 : BasePool := (.node gPool1p37_pool37Part0356
    gPool1p37_pool37Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0359 : BasePool := (.leaf ⟨((3131, 1192, 3500), (-200,
    -4525,
    1720), (3692, -1256, -2875)), 3, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0360 : BasePool := (.leaf ⟨((595, 4760, -680), (-4216,
    187,
    -2380),
    (-2312, 884, 4165)), 3, 1, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0361 : BasePool := (.node gPool1p37_pool37Part0359
    gPool1p37_pool37Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0362 : BasePool := (.node gPool1p37_pool37Part0358
    gPool1p37_pool37Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0363 : BasePool := (.node gPool1p37_pool37Part0355
    gPool1p37_pool37Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0364 : BasePool := (.leaf ⟨((-2531, 1340, -3908),
    (1108, -4195, -2156), (-3980, -2020, 1885)), 3, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0365 : BasePool := (.leaf ⟨((-3619, 3220, -92), (92,
    -35, -4844), (-3220, -3620, -35)), 4, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0366 : BasePool := (.node gPool1p37_pool37Part0364
    gPool1p37_pool37Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0367 : BasePool := (.leaf ⟨((255, 3330, -3510), (-4590,
    -945, -1230), (-1530, 3390, 3105)), 0, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0368 : BasePool := (.leaf ⟨((35, -3820, 2980), (3220,
    2245,
    2840), (-3620, 1960, 2555)), 2, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0369 : BasePool := (.node gPool1p37_pool37Part0367
    gPool1p37_pool37Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0370 : BasePool := (.node gPool1p37_pool37Part0366
    gPool1p37_pool37Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0371 : BasePool := (.leaf ⟨((-639, -3390, -3402),
    (-4410, -945, 1770), (-1902, 3330, -2961)), 0, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0372 : BasePool := (.leaf ⟨((-3619, -92, 3220),
    (-3220, -35, -3620), (92, -4844, -35)), 4, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0373 : BasePool := (.node gPool1p37_pool37Part0371
    gPool1p37_pool37Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0374 : BasePool := (.leaf ⟨((4389, 2052, 0), (-2052,
    4389, 0), (0, 0, 4845)), 0, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0375 : BasePool := (.leaf ⟨((2945, 266, -3838), (-1330,
    -4465, -1330),
    (-3610, 1862, -2641)), 1, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0376 : BasePool := (.node gPool1p37_pool37Part0374
    gPool1p37_pool37Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0377 : BasePool := (.node gPool1p37_pool37Part0373
    gPool1p37_pool37Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0378 : BasePool := (.node gPool1p37_pool37Part0370
    gPool1p37_pool37Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0379 : BasePool := (.node gPool1p37_pool37Part0363
    gPool1p37_pool37Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0380 : BasePool := (.node gPool1p37_pool37Part0348
    gPool1p37_pool37Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0381 : BasePool := (.node gPool1p37_pool37Part0317
    gPool1p37_pool37Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0382 : BasePool := (.leaf ⟨((-4095, 450, -2550), (1770,
    3969, -2142), (1890, -2742, -3519)), 0, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0383 : BasePool := (.leaf ⟨((4195, 460, 2380), (140,
    -4795,
    680), (2420, -520, -4165)), 1, 0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0384 : BasePool := (.node gPool1p37_pool37Part0382
    gPool1p37_pool37Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0385 : BasePool := (.leaf ⟨((-3685, 1580, 2720), (3020,
    605,
    3740), (880, 4540, -1445)), 1, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0386 : BasePool := (.leaf ⟨((2555,
    -2980, -2840), (3620, 35, 3220), (-1960, -3820, 2245)), 2, 0, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0387 : BasePool := (.node gPool1p37_pool37Part0385
    gPool1p37_pool37Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0388 : BasePool := (.node gPool1p37_pool37Part0384
    gPool1p37_pool37Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0389 : BasePool := (.leaf ⟨((2145, 4230, -990), (4338,
    -2145, 234), (-234, -990, -4737)), 0, 2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0390 : BasePool := (.leaf ⟨((-4305,
    -2070, 810), (-1170, 609, -4662), (1890, -4338, -1041)), 0, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0391 : BasePool := (.node gPool1p37_pool37Part0389
    gPool1p37_pool37Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0392 : BasePool := (.leaf ⟨((-901, -4168, 2300), (3400,
    1075, 3280), (-3332, 2224, 2725)), 1, 1, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0393 : BasePool := (.leaf ⟨((1243, 4624, 740), (-976,
    -493,
    4720), (4580, -1360, 805)), 2, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0394 : BasePool := (.node gPool1p37_pool37Part0392
    gPool1p37_pool37Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0395 : BasePool := (.node gPool1p37_pool37Part0391
    gPool1p37_pool37Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0396 : BasePool := (.node gPool1p37_pool37Part0388
    gPool1p37_pool37Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0397 : BasePool := (.leaf ⟨((805, -4220, 2240), (3836,
    1925,
    2248), (-2848, 1400, 3661)), 2, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0398 : BasePool := (.leaf ⟨((1309, -3740, -2788), (-3988,
    605, -2684), (2420, 3020, -2915)), 2, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0399 : BasePool := (.node gPool1p37_pool37Part0397
    gPool1p37_pool37Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0400 : BasePool := (.leaf ⟨((-955, 4748, 136), (-2060,
    -539,
    4352), (4280, 800, 2125)), 2, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0401 : BasePool := (.leaf ⟨((-3355, 3392, 844), (2560,
    3181,
    -2608), (-2380, -1360, -3995)), 2, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0402 : BasePool := (.node gPool1p37_pool37Part0400
    gPool1p37_pool37Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0403 : BasePool := (.node gPool1p37_pool37Part0399
    gPool1p37_pool37Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0404 : BasePool := (.leaf ⟨((-3565, 3248, -464), (-2320,
    -2011, 3748), (2320, 2980, 3035)), 2, 6,
    16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0405 : BasePool := (.leaf ⟨((-3451, -680, 3332), (-2968,
    -1715, -3424), (1660, -4480, 805)), 3, 2, 10,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0406 : BasePool := (.node gPool1p37_pool37Part0404
    gPool1p37_pool37Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0407 : BasePool := (.leaf ⟨((-4699, 868, -800), (1180,
    3365,
    -3280), (-32, -3376, -3475)), 4, 1, 6,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0408 : BasePool := (.leaf ⟨((1133, 4144, -2240), (-1456,
    -1883, -4220), (-4480, 1660, 805)), 4, 1, 6,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0409 : BasePool := (.node gPool1p37_pool37Part0407
    gPool1p37_pool37Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0410 : BasePool := (.node gPool1p37_pool37Part0406
    gPool1p37_pool37Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0411 : BasePool := (.node gPool1p37_pool37Part0403
    gPool1p37_pool37Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0412 : BasePool := (.node gPool1p37_pool37Part0396
    gPool1p37_pool37Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0413 : BasePool := (.leaf ⟨((-1307, -3376, -3220),
    (-4624,
    493, 1360),
    (-620, 3440, -3355)), 4, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0414 : BasePool := (.leaf ⟨((-2995, 1120, 3640), (-3584,
    -2395, -2212),
    (1288, -4060, 2309)), 4, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0415 : BasePool := (.node gPool1p37_pool37Part0413
    gPool1p37_pool37Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0416 : BasePool := (.leaf ⟨((-1075, -3896, -2672),
    (-1720,
    2875,
    -3500), (4400, 172, -2021)), 4, 6, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0417 : BasePool := (.leaf ⟨((255, 3978, -2754), (-4590,
    1071, 1122),
    (1530, 2550, 3825)), 0, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0418 : BasePool := (.node gPool1p37_pool37Part0416
    gPool1p37_pool37Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0419 : BasePool := (.node gPool1p37_pool37Part0415
    gPool1p37_pool37Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0420 : BasePool := (.leaf ⟨((-3553, 950, -3154), (-3230,
    -95,
    3610), (646, 4750, 703)), 1, 2, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0421 : BasePool := (.leaf ⟨((-3825, 2970, -150), (-1122,
    -1215, 4554),
    (2754, 3630, 1647)), 0, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0422 : BasePool := (.node gPool1p37_pool37Part0420
    gPool1p37_pool37Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0423 : BasePool := (.leaf ⟨((355, 2740, 3980), (-4060,
    2333,
    -1244),
    (-2620, -3244, 2467)), 2, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0424 : BasePool := (.leaf ⟨((5, 220, 4840), (-4004,
    -2725,
    128), (2728,
    -4000, 179)), 4, 2, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0425 : BasePool := (.node gPool1p37_pool37Part0423
    gPool1p37_pool37Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0426 : BasePool := (.node gPool1p37_pool37Part0422
    gPool1p37_pool37Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0427 : BasePool := (.node gPool1p37_pool37Part0419
    gPool1p37_pool37Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0428 : BasePool := (.leaf ⟨((4333, -1856, -1120), (-1856,
    -1883, -4060), (1120, 4060, -2395)), 2, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0429 : BasePool := (.leaf ⟨((4335, -2070, -630), (1530,
    1935,
    4170), (-1530, -3930, 2385)), 0, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0430 : BasePool := (.node gPool1p37_pool37Part0428
    gPool1p37_pool37Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0431 : BasePool := (.leaf ⟨((-4435, -920, -1720), (1880,
    -3155, -3160), (-520, -3560, 3245)), 3, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0432 : BasePool := (.leaf ⟨((4335, 306, -2142), (630,
    -4767,
    594), (-2070, -810, -4305)), 0, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0433 : BasePool := (.node gPool1p37_pool37Part0431
    gPool1p37_pool37Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0434 : BasePool := (.node gPool1p37_pool37Part0430
    gPool1p37_pool37Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0435 : BasePool := (.leaf ⟨((-495, 3402, -3414),
    (1470, 3375, 3150), (4590, -714, -1377)), 0, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0436 : BasePool := (.leaf ⟨((4645, -1340, -320), (1340,
    4133, 2144), (-320, -2144, 4333)), 1, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0437 : BasePool := (.node gPool1p37_pool37Part0435
    gPool1p37_pool37Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0438 : BasePool := (.leaf ⟨((-1955, -2924, -3332),
    (-4420, 1565, 1220), (340, 3532, -3299)), 1, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0439 : BasePool := (.leaf ⟨((-3451, 3332, -680), (-1660,
    -805, 4480), (2968, 3424, 1715)), 2, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0440 : BasePool := (.node gPool1p37_pool37Part0438
    gPool1p37_pool37Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0441 : BasePool := (.node gPool1p37_pool37Part0437
    gPool1p37_pool37Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0442 : BasePool := (.node gPool1p37_pool37Part0434
    gPool1p37_pool37Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0443 : BasePool := (.node gPool1p37_pool37Part0427
    gPool1p37_pool37Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0444 : BasePool := (.node gPool1p37_pool37Part0412
    gPool1p37_pool37Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0445 : BasePool := (.leaf ⟨((805, 2240, -4220), (-2848,
    3661, 1400), (3836, 2248, 1925)), 3, 1, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0446 : BasePool := (.leaf ⟨((1309,
    -2788, -3740), (2420, -2915, 3020), (-3988, -2684, 605)), 3, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0447 : BasePool := (.node gPool1p37_pool37Part0445
    gPool1p37_pool37Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0448 : BasePool := (.leaf ⟨((-1243, -740, -4624), (-4580,
    -805, 1360), (-976, 4720, -493)), 3, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0449 : BasePool := (.leaf ⟨((1571, -4580, -172), (-628,
    -35,
    -4804), (4540, 1580, -605)), 3, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0450 : BasePool := (.node gPool1p37_pool37Part0448
    gPool1p37_pool37Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0451 : BasePool := (.node gPool1p37_pool37Part0447
    gPool1p37_pool37Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0452 : BasePool := (.leaf ⟨((-955, 136, 4748), (4280,
    2125,
    800), (-2060, 4352, -539)), 3, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0453 : BasePool := (.leaf ⟨((-3355, 844, 3392), (-2380,
    -3995, -1360), (2560, -2608, 3181)), 3, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0454 : BasePool := (.node gPool1p37_pool37Part0452
    gPool1p37_pool37Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0455 : BasePool := (.leaf ⟨((-3565, -464, 3248), (2320,
    3035, 2980), (-2320, 3748, -2011)), 3, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0456 : BasePool := (.leaf ⟨((-2995, 3640, 1120), (1288,
    2309, -4060), (-3584, -2212, -2395)), 4, 1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0457 : BasePool := (.node gPool1p37_pool37Part0455
    gPool1p37_pool37Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0458 : BasePool := (.node gPool1p37_pool37Part0454
    gPool1p37_pool37Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0459 : BasePool := (.node gPool1p37_pool37Part0451
    gPool1p37_pool37Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0460 : BasePool := (.leaf ⟨((-227, -436, 4820), (1564,
    -4573, -340), (4580, 1540, 355)), 4, 1, 14,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0461 : BasePool := (.leaf ⟨((-1307, -3220, -3376), (-620,
    -3355, 3440), (-4624, 1360, 493)), 4, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0462 : BasePool := (.node gPool1p37_pool37Part0460
    gPool1p37_pool37Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0463 : BasePool := (.leaf ⟨((35, -4220, -2380), (-4012,
    1309, -2380), (2716, 1988, -3485)), 3, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0464 : BasePool := (.leaf ⟨((4333, -1120, -1856), (-1120,
    2395, -4060), (1856, 4060, 1883)), 3, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0465 : BasePool := (.node gPool1p37_pool37Part0463
    gPool1p37_pool37Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0466 : BasePool := (.node gPool1p37_pool37Part0462
    gPool1p37_pool37Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0467 : BasePool := (.leaf ⟨((3995, -2516, -1088), (-340,
    -2363, 4216), (-2720, -3400, -2125)), 4,
    5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0468 : BasePool := (.leaf ⟨((-3363, -684, 3420), (-3420,
    -285, -3420), (684, -4788, -285)), 0, 1, 9,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0469 : BasePool := (.node gPool1p37_pool37Part0467
    gPool1p37_pool37Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0470 : BasePool := (.leaf ⟨((-2033, -950, -4294), (4370,
    95,
    -2090), (494, -4750, 817)), 2, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0471 : BasePool := (.leaf ⟨((-4465, 266, 1862), (1330,
    -2945, 3610), (1330, 3838, 2641)), 1, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0472 : BasePool := (.node gPool1p37_pool37Part0470
    gPool1p37_pool37Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0473 : BasePool := (.node gPool1p37_pool37Part0469
    gPool1p37_pool37Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0474 : BasePool := (.node gPool1p37_pool37Part0466
    gPool1p37_pool37Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0475 : BasePool := (.node gPool1p37_pool37Part0459
    gPool1p37_pool37Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0476 : BasePool := (.leaf ⟨((4545, -810, -1470), (-1530,
    -255, -4590), (690, 4770,
    -495)), 0, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0477 : BasePool := (.leaf ⟨((595, 680, 4760), (3400,
    -3451,
    68), (3400, 3332, -901)), 4,
    6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0478 : BasePool := (.node gPool1p37_pool37Part0476
    gPool1p37_pool37Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0479 : BasePool := (.leaf ⟨((-4573, 340, 1564), (1564,
    1955,
    4148), (-340, 4420, -1955)), 4,
    3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0480 : BasePool := (.leaf ⟨((-1309, -2380, -4012),
    (-3740,
    -1955, 2380), (-2788, 3740, -1309)), 1, 2,
    0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0481 : BasePool := (.node gPool1p37_pool37Part0479
    gPool1p37_pool37Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0482 : BasePool := (.node gPool1p37_pool37Part0478
    gPool1p37_pool37Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0483 : BasePool := (.leaf ⟨((-2405, -620, -4160), (3980,
    -1885, -2020), (-1360, -4420,
    1445)), 1, 0, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0484 : BasePool := (.leaf ⟨((595, 680, 4760), (-4520,
    1715,
    320), (-1640, -4480, 845)), 4,
    0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0485 : BasePool := (.node gPool1p37_pool37Part0483
    gPool1p37_pool37Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0486 : BasePool := (.leaf ⟨((4435, -920, 1720), (-1880,
    -3155, 3160), (520, -3560, -3245)),
    1, 0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0487 : BasePool := (.leaf ⟨((-2405, -4160, 620), (-1360,
    1445, 4420), (-3980, 2020, -1885)), 2, 0,
    10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0488 : BasePool := (.node gPool1p37_pool37Part0486
    gPool1p37_pool37Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0489 : BasePool := (.node gPool1p37_pool37Part0485
    gPool1p37_pool37Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0490 : BasePool := (.node gPool1p37_pool37Part0482
    gPool1p37_pool37Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0491 : BasePool := (.leaf ⟨((-1377, -4386, -1530), (2790,
    495, -3930), (3714,
    -1998, 2385)), 0, 1, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0492 : BasePool := (.leaf ⟨((3951, -282, -2790), (2718,
    -801, 3930), (-690, -4770,
    -495)), 0, 1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0493 : BasePool := (.node gPool1p37_pool37Part0491
    gPool1p37_pool37Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0494 : BasePool := (.leaf ⟨((4195, -2420, 140), (2380,
    4165,
    680), (-460, -520,
    4795)), 2, 0, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0495 : BasePool := (.leaf ⟨((4195, -2180, -1060), (-2020,
    -4315, 880), (-1340, -320,
    -4645)), 2, 0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0496 : BasePool := (.node gPool1p37_pool37Part0494
    gPool1p37_pool37Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0497 : BasePool := (.node gPool1p37_pool37Part0493
    gPool1p37_pool37Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0498 : BasePool := (.leaf ⟨((-3995, -340, -2720), (-2740,
    355, 3980),
    (-80, 4820, -485)), 3, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0499 : BasePool := (.leaf ⟨((-495, 3930, 2790), (-1998,
    2385, -3714), (-4386,
    -1530, 1377)), 0, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0500 : BasePool := (.node gPool1p37_pool37Part0498
    gPool1p37_pool37Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0501 : BasePool := (.leaf ⟨((639, -1902, 4410), (3402,
    -2961, -1770), (3390,
    3330, 945)), 0, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0502 : BasePool := (.leaf ⟨((-4305, 594, 2142), (-810,
    -4767, -306), (2070, -630,
    4335)), 0, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0503 : BasePool := (.node gPool1p37_pool37Part0501
    gPool1p37_pool37Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0504 : BasePool := (.node gPool1p37_pool37Part0500
    gPool1p37_pool37Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0505 : BasePool := (.node gPool1p37_pool37Part0497
    gPool1p37_pool37Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0506 : BasePool := (.node gPool1p37_pool37Part0490
    gPool1p37_pool37Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0507 : BasePool := (.node gPool1p37_pool37Part0475
    gPool1p37_pool37Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0508 : BasePool := (.node gPool1p37_pool37Part0444
    gPool1p37_pool37Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0509 : BasePool := (.node gPool1p37_pool37Part0381
    gPool1p37_pool37Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p37_pool37Part0510 : BasePool := (.node gPool1p37_pool37Part0254
    gPool1p37_pool37Part0509)

/-- Generated certificate root. -/
noncomputable def pool37 : BasePool := gPool1p37_pool37Part0510

theorem pool37_ok : poolValid 17 19 dirs17 dirs19 pool37 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
