/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p47 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool47` for the quad geo pool1p47 case. -/
noncomputable abbrev gPool1p47_pool47Part0000 : BasePool := (.leaf ⟨((2125, 3904, -1928), (-2720,
    -485, -3980), (-3400, 2828, 1979)), 1, 5, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0001 : BasePool := (.leaf ⟨((3565, -2672, -1904), (3280,
    2971,
    1972), (80, -2740, 3995)), 1, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0002 : BasePool := (.node gPool1p47_pool47Part0000
    gPool1p47_pool47Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0003 : BasePool := (.leaf ⟨((-2395, -4060, -1120),
    (-4060,
    1883,
    1856), (-1120, 1856, -4333)), 1, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0004 : BasePool := (.leaf ⟨((2995, 1288, -3584), (-3640,
    2309, -2212),
    (1120, 4060, 2395)), 1, 6, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0005 : BasePool := (.node gPool1p47_pool47Part0003
    gPool1p47_pool47Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0006 : BasePool := (.node gPool1p47_pool47Part0002
    gPool1p47_pool47Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0007 : BasePool := (.leaf ⟨((2245, 3628, 2296), (-3860,
    571,
    2872), (1880, -3160, 3155)), 1, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0008 : BasePool := (.leaf ⟨((-1925, -4100, -1720), (3652,
    -389,
    -3160), (2536, -2552, 3245)), 2, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0009 : BasePool := (.node gPool1p47_pool47Part0007
    gPool1p47_pool47Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0010 : BasePool := (.leaf ⟨((4685, -520, 1120), (1208,
    1019,
    -4580), (256, 4708, 1115)), 2, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0011 : BasePool := (.leaf ⟨((-4795, 680, -140), (-56,
    595,
    4808),
    (692, 4760, -581)), 2, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0012 : BasePool := (.node gPool1p47_pool47Part0010
    gPool1p47_pool47Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0013 : BasePool := (.node gPool1p47_pool47Part0009
    gPool1p47_pool47Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0014 : BasePool := (.node gPool1p47_pool47Part0006
    gPool1p47_pool47Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0015 : BasePool := (.leaf ⟨((-485, -4820, 80), (4564,
    -485, -1552), (1552, -80, 4589)), 2, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0016 : BasePool := (.leaf ⟨((-1075, -2224, 4168), (-3280,
    -2725,
    -2300), (3400, -3332, -901)), 2, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0017 : BasePool := (.node gPool1p47_pool47Part0015
    gPool1p47_pool47Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0018 : BasePool := (.leaf ⟨((2915, 3428, -1796), (-3020,
    3421, 1628), (2420, 140, 4195)), 2, 5, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0019 : BasePool := (.leaf ⟨((3565, 2032, 2576), (80,
    3749,
    -3068),
    (-3280, 2300, 2725)), 2, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0020 : BasePool := (.node gPool1p47_pool47Part0018
    gPool1p47_pool47Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0021 : BasePool := (.node gPool1p47_pool47Part0017
    gPool1p47_pool47Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0022 : BasePool := (.leaf ⟨((4645, -548, -1264), (-1060,
    -4261, -2048), (-880, 2240, -4205)), 2, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0023 : BasePool := (.leaf ⟨((3805, 2980, -340), (-2740,
    3677,
    1564), (1220, -1036, 4573)), 2, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0024 : BasePool := (.node gPool1p47_pool47Part0022
    gPool1p47_pool47Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0025 : BasePool := (.leaf ⟨((4165, -2444, 392), (-2380,
    -4165,
    -680), (680, 392, -4781)), 2, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0026 : BasePool := (.leaf ⟨((-101, 4832, 340), (4000,
    275,
    -2720),
    (-2732, 224, -3995)), 3, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0027 : BasePool := (.node gPool1p47_pool47Part0025
    gPool1p47_pool47Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0028 : BasePool := (.node gPool1p47_pool47Part0024
    gPool1p47_pool47Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0029 : BasePool := (.node gPool1p47_pool47Part0021
    gPool1p47_pool47Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0030 : BasePool := (.node gPool1p47_pool47Part0014
    gPool1p47_pool47Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0031 : BasePool := (.leaf ⟨((4165, -2380,
    -680), (-1868, -2149, -3920), (1624, 3632, -2765)), 3, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0032 : BasePool := (.leaf ⟨((2893, 3176, -2240),
    (2776, -3643, -1580), (-2720, -340, -3995)), 3, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0033 : BasePool := (.node gPool1p47_pool47Part0031
    gPool1p47_pool47Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0034 : BasePool := (.leaf ⟨((-1309, -1988,
    4220), (-2380, -3485, -2380), (4012, -2716, -35)), 3, 4, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0035 : BasePool := (.leaf ⟨((-485, 4364, -2048),
    (1780, 2075, 4000), (4480, -352, -1811)), 3, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0036 : BasePool := (.node gPool1p47_pool47Part0034
    gPool1p47_pool47Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0037 : BasePool := (.node gPool1p47_pool47Part0033
    gPool1p47_pool47Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0038 : BasePool := (.leaf ⟨((1925, 3652,
    -2536), (4100, -389, 2552), (1720, -3160, -3245)), 3, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0039 : BasePool := (.leaf ⟨((-955, -4520, 1460),
    (4280, -173, 2264), (-2060, 1736, 4027)), 3, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0040 : BasePool := (.node gPool1p47_pool47Part0038
    gPool1p47_pool47Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0041 : BasePool := (.leaf ⟨((3397, -2740, -2104),
    (-2380, -3995, 1360), (-2504, 80, -4147)), 4, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0042 : BasePool := (.leaf ⟨((-2221, -1400, 4072), (-472,
    -4475, -1796), (4280, -1220, 1915)), 4, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0043 : BasePool := (.node gPool1p47_pool47Part0041
    gPool1p47_pool47Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0044 : BasePool := (.node gPool1p47_pool47Part0040
    gPool1p47_pool47Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0045 : BasePool := (.node gPool1p47_pool47Part0037
    gPool1p47_pool47Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0046 : BasePool := (.leaf ⟨((-4645,
    -1220, 640), (-956, 4475, 1592), (-992, 1400, -4531)), 4, 2, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0047 : BasePool := (.leaf ⟨((3643, -340,
    3176), (-1580, 3995, 2240), (-2776, -2720, 2893)), 4, 3, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0048 : BasePool := (.node gPool1p47_pool47Part0046
    gPool1p47_pool47Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0049 : BasePool := (.leaf ⟨((2395,
    -1120, -4060), (-3584, -2995, -1288), (-2212, 3640, -2309)), 4, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0050 : BasePool := (.leaf ⟨((4709,
    1120, -212), (-1088, 4685, 584), (340, -520, 4805)), 4, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0051 : BasePool := (.node gPool1p47_pool47Part0049
    gPool1p47_pool47Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0052 : BasePool := (.node gPool1p47_pool47Part0048
    gPool1p47_pool47Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0053 : BasePool := (.leaf ⟨((3245, -3272, -1496), (3560,
    2629, 1972), (-520, -2420, 4165)), 4, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0054 : BasePool := (.leaf ⟨((-35,
    -1948, 4436), (1580, 4189, 1852), (-4580, 1460, 605)), 4, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0055 : BasePool := (.node gPool1p47_pool47Part0053
    gPool1p47_pool47Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0056 : BasePool := (.leaf ⟨((3565,
    2672, 1904), (-3280, 2971, 1972), (-80, -2740, 3995)), 4, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0057 : BasePool := (.leaf ⟨((-2395, -3584,
    2212), (1120, -2995, -3640), (4060, -1288, 2309)), 4, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0058 : BasePool := (.node gPool1p47_pool47Part0056
    gPool1p47_pool47Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0059 : BasePool := (.node gPool1p47_pool47Part0055
    gPool1p47_pool47Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0060 : BasePool := (.node gPool1p47_pool47Part0052
    gPool1p47_pool47Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0061 : BasePool := (.node gPool1p47_pool47Part0045
    gPool1p47_pool47Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0062 : BasePool := (.node gPool1p47_pool47Part0030
    gPool1p47_pool47Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0063 : BasePool := (.leaf ⟨((-205, -3560, 3280), (2840,
    -2747, -2804), (3920, 1804, 2203)), 4, 6,
    15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0064 : BasePool := (.leaf ⟨((-493, 4624, 1360), (1360,
    1445,
    -4420), (-4624, -68, -1445)), 4, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0065 : BasePool := (.node gPool1p47_pool47Part0063
    gPool1p47_pool47Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0066 : BasePool := (.leaf ⟨((-4763, -80, -884), (880,
    205,
    -4760), (116, -4840, -187)), 1, 2, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0067 : BasePool := (.leaf ⟨((3131, 3500, -1192), (-3692,
    2875, -1256), (-200, 1720, 4525)), 1, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0068 : BasePool := (.node gPool1p47_pool47Part0066
    gPool1p47_pool47Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0069 : BasePool := (.node gPool1p47_pool47Part0065
    gPool1p47_pool47Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0070 : BasePool := (.leaf ⟨((-947, -4160, 2296), (2720,
    1445, 3740), (-3896, 2020, 2053)), 1, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0071 : BasePool := (.leaf ⟨((3155, -920, 3560), (3656,
    1285,
    -2908), (-392, 4580, 1531)), 3, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0072 : BasePool := (.node gPool1p47_pool47Part0070
    gPool1p47_pool47Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0073 : BasePool := (.leaf ⟨((-403, 4000, 2704), (-1760,
    2405, -3820), (-4496, -1300, 1253)), 4, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0074 : BasePool := (.leaf ⟨((-1075, -4688, -584), (2000,
    91,
    -4412), (4280, -1220, 1915)), 4, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0075 : BasePool := (.node gPool1p47_pool47Part0073
    gPool1p47_pool47Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0076 : BasePool := (.node gPool1p47_pool47Part0072
    gPool1p47_pool47Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0077 : BasePool := (.node gPool1p47_pool47Part0069
    gPool1p47_pool47Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0078 : BasePool := (.leaf ⟨((955, -3880, -2740), (920,
    2893,
    -3776), (4660, 224, 1307)), 4,
    5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0079 : BasePool := (.leaf ⟨((-2053, -3740, 2296), (-2020,
    -1445, -4160), (3896, -2720, -947)), 4, 2,
    2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0080 : BasePool := (.node gPool1p47_pool47Part0078
    gPool1p47_pool47Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0081 : BasePool := (.leaf ⟨((-4645, -1220, 640), (-220,
    -1565, -4580), (1360, -4420, 1445)), 4,
    0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0082 : BasePool := (.leaf ⟨((-2275, -4220, 700), (-1484,
    35,
    -4612), (4012, -2380, -1309)), 4, 2, 9,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0083 : BasePool := (.node gPool1p47_pool47Part0081
    gPool1p47_pool47Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0084 : BasePool := (.node gPool1p47_pool47Part0080
    gPool1p47_pool47Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0085 : BasePool := (.leaf ⟨((-2587, 320, 4084), (-4000,
    845,
    -2600), (-884, -4760, -187)),
    2, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0086 : BasePool := (.leaf ⟨((1757, 3260, 3124), (1300,
    2845,
    -3700), (-4324, 2180, 157)), 2, 3, 8,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0087 : BasePool := (.node gPool1p47_pool47Part0085
    gPool1p47_pool47Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0088 : BasePool := (.leaf ⟨((1309, 3740, 2788), (2380,
    1955,
    -3740), (-4012, 2380, -1309)), 3, 3, 0,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0089 : BasePool := (.leaf ⟨((-4645, 220, 1360), (1220,
    -1565, 4420), (640, 4580, 1445)), 4, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0090 : BasePool := (.node gPool1p47_pool47Part0088
    gPool1p47_pool47Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0091 : BasePool := (.node gPool1p47_pool47Part0087
    gPool1p47_pool47Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0092 : BasePool := (.node gPool1p47_pool47Part0084
    gPool1p47_pool47Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0093 : BasePool := (.node gPool1p47_pool47Part0077
    gPool1p47_pool47Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0094 : BasePool := (.leaf ⟨((1709, -4312, 1400), (1400,
    1925, 4220), (-4312, -1084,
    1925)), 1, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0095 : BasePool := (.leaf ⟨((-805, 3836, -2848), (-4220,
    -1925, -1400), (-2240, 2248,
    3661)), 1, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0096 : BasePool := (.node gPool1p47_pool47Part0094
    gPool1p47_pool47Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0097 : BasePool := (.leaf ⟨((-2245, 4280, -340), (4216,
    2125, -1088), (-812, -800,
    -4709)), 1, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0098 : BasePool := (.leaf ⟨((-2885, -56, -3892), (-3080,
    2995, 2240), (2380, 3808,
    -1819)), 2, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0099 : BasePool := (.node gPool1p47_pool47Part0097
    gPool1p47_pool47Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0100 : BasePool := (.node gPool1p47_pool47Part0096
    gPool1p47_pool47Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0101 : BasePool := (.leaf ⟨((3293, -3076, 1780), (3476,
    3293, -740),
    (-740, 1780, 4445)), 2, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0102 : BasePool := (.leaf ⟨((-3685, -2720, -1580), (2944,
    -2125, -3208), (1108,
    -3400, 3269)), 4, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0103 : BasePool := (.node gPool1p47_pool47Part0101
    gPool1p47_pool47Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0104 : BasePool := (.leaf ⟨((4253, 796, -2180), (1804,
    -3997, 2060), (-1460,
    -2620, -3805)), 4, 4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0105 : BasePool := (.leaf ⟨((4645, -220, 1360), (-1220,
    1565, 4420), (-640, -4580,
    1445)), 3, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0106 : BasePool := (.node gPool1p47_pool47Part0104
    gPool1p47_pool47Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0107 : BasePool := (.node gPool1p47_pool47Part0103
    gPool1p47_pool47Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0108 : BasePool := (.node gPool1p47_pool47Part0100
    gPool1p47_pool47Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0109 : BasePool := (.leaf ⟨((-1309, 4012, -2380), (-2788,
    1309,
    3740), (3740, 2380, 1955)), 3, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0110 : BasePool := (.leaf ⟨((-3375, 3402, 714), (-1470,
    -495, -4590),
    (-3150, -3414, 1377)), 0, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0111 : BasePool := (.node gPool1p47_pool47Part0109
    gPool1p47_pool47Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0112 : BasePool := (.leaf ⟨((-3077, 1564, 3400), (-3364,
    773,
    -3400), (-1640, -4520, 595)), 1, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0113 : BasePool := (.leaf ⟨((925, -3500, 3220), (-868,
    3101,
    3620),
    (-4676, -1268, -35)), 1, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0114 : BasePool := (.node gPool1p47_pool47Part0112
    gPool1p47_pool47Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0115 : BasePool := (.node gPool1p47_pool47Part0111
    gPool1p47_pool47Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0116 : BasePool := (.leaf ⟨((2363, 620, 4184), (-340,
    4805,
    -520), (-4216, -40, 2387)), 1, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0117 : BasePool := (.leaf ⟨((-3323, -1400, -3236),
    (-3160,
    3155, 1880),
    (1564, 3400, -3077)), 1, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0118 : BasePool := (.node gPool1p47_pool47Part0116
    gPool1p47_pool47Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0119 : BasePool := (.leaf ⟨((-851, 2200, -4232), (3832,
    2875, 724),
    (2840, -3220, -2245)), 1, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0120 : BasePool := (.leaf ⟨((3749, 80, 3068), (2032,
    3565,
    -2576), (-2300,
    3280, 2725)), 1, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0121 : BasePool := (.node gPool1p47_pool47Part0119
    gPool1p47_pool47Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0122 : BasePool := (.node gPool1p47_pool47Part0118
    gPool1p47_pool47Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0123 : BasePool := (.node gPool1p47_pool47Part0115
    gPool1p47_pool47Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0124 : BasePool := (.node gPool1p47_pool47Part0108
    gPool1p47_pool47Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0125 : BasePool := (.node gPool1p47_pool47Part0093
    gPool1p47_pool47Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0126 : BasePool := (.node gPool1p47_pool47Part0062
    gPool1p47_pool47Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0127 : BasePool := (.leaf ⟨((2125,
    1720, 4000), (-136, 4475, -1852), (-4352, 700, 2011)), 1, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0128 : BasePool := (.leaf ⟨((-1115, 2620,
    -3920), (1852, -3461, -2840), (-4336, -2152, -205)), 1, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0129 : BasePool := (.node gPool1p47_pool47Part0127
    gPool1p47_pool47Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0130 : BasePool := (.leaf ⟨((5, -2728,
    4004), (-4840, 179, 128), (-220, -4000, -2725)), 1, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0131 : BasePool := (.leaf ⟨((-2555, 4072, 604),
    (-2840, -1229, -3728), (-2980, -2320, 3035)), 1, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0132 : BasePool := (.node gPool1p47_pool47Part0130
    gPool1p47_pool47Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0133 : BasePool := (.node gPool1p47_pool47Part0129
    gPool1p47_pool47Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0134 : BasePool := (.leaf ⟨((2405,
    -4000, -1300), (-4160, -2483, -56), (-620, 1144, -4667)), 1, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0135 : BasePool := (.leaf ⟨((2875, -1256,
    -3692), (1720, 4525, -200), (3500, -1192, 3131)), 1, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0136 : BasePool := (.node gPool1p47_pool47Part0134
    gPool1p47_pool47Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0137 : BasePool := (.leaf ⟨((3685, -368,
    3124), (-880, 4499, 1568), (-3020, -1760, 3355)), 1, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0138 : BasePool := (.leaf ⟨((-35, -92, -4844),
    (-3220, -3619, 92), (-3620, 3220, -35)), 1, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0139 : BasePool := (.node gPool1p47_pool47Part0137
    gPool1p47_pool47Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0140 : BasePool := (.node gPool1p47_pool47Part0136
    gPool1p47_pool47Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0141 : BasePool := (.node gPool1p47_pool47Part0133
    gPool1p47_pool47Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0142 : BasePool := (.leaf ⟨((-2395, 3584, -2212), (-1120,
    -2995, -3640), (-4060, -1288, 2309)), 1, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0143 : BasePool := (.leaf ⟨((3451, -3032, -1540), (680,
    2765, -3920), (3332, 2576, 2395)), 2, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0144 : BasePool := (.node gPool1p47_pool47Part0142
    gPool1p47_pool47Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0145 : BasePool := (.leaf ⟨((157, 3700, -3124), (-2180,
    2845, 3260), (4324, 1300, 1757)), 2, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0146 : BasePool := (.leaf ⟨((4645,
    -320, 1340), (-1376, -845, 4568), (-68, -4760, -901)), 2, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0147 : BasePool := (.node gPool1p47_pool47Part0145
    gPool1p47_pool47Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0148 : BasePool := (.node gPool1p47_pool47Part0144
    gPool1p47_pool47Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0149 : BasePool := (.leaf ⟨((-2125, 4280, -800), (4216,
    2245, 812), (1088, -340, -4709)), 2, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0150 : BasePool := (.leaf ⟨((-2387, 4216, -40), (4184,
    2363,
    -620), (-520, -340, -4805)), 2, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0151 : BasePool := (.node gPool1p47_pool47Part0149
    gPool1p47_pool47Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0152 : BasePool := (.leaf ⟨((-4091, 2488, 740), (200,
    -1075,
    4720), (2588, 4016, 805)), 2, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0153 : BasePool := (.leaf ⟨((-3875,
    2900, 220), (2908, 3869, 220), (-44, 308, -4835)), 3, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0154 : BasePool := (.node gPool1p47_pool47Part0152
    gPool1p47_pool47Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0155 : BasePool := (.node gPool1p47_pool47Part0151
    gPool1p47_pool47Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0156 : BasePool := (.node gPool1p47_pool47Part0148
    gPool1p47_pool47Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0157 : BasePool := (.node gPool1p47_pool47Part0141
    gPool1p47_pool47Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0158 : BasePool := (.leaf ⟨((4453, 140, -1904), (140,
    4795,
    680), (1904, -680, 4403)), 3, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0159 : BasePool := (.leaf ⟨((-1955, 3740, 2380), (1012,
    2909, -3740), (-4316, -1012, -1955)), 3, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0160 : BasePool := (.node gPool1p47_pool47Part0158
    gPool1p47_pool47Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0161 : BasePool := (.leaf ⟨((-187, -884, 4760), (-116,
    4763,
    880), (-4840, -80, -205)), 3, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0162 : BasePool := (.leaf ⟨((-3475, -2000, -2720), (1328,
    2779, -3740), (3104, -3428, -1445)), 4, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0163 : BasePool := (.node gPool1p47_pool47Part0161
    gPool1p47_pool47Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0164 : BasePool := (.node gPool1p47_pool47Part0160
    gPool1p47_pool47Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0165 : BasePool := (.leaf ⟨((3365, -2180, -2720), (-3332,
    -901, -3400), (1024, 4232, -2125)), 4, 1, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0166 : BasePool := (.leaf ⟨((4445, 1660, -980), (-1868,
    3101, -3220), (-476, 3332, 3485)), 4, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0167 : BasePool := (.node gPool1p47_pool47Part0165
    gPool1p47_pool47Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0168 : BasePool := (.leaf ⟨((3451, 2168, -2620), (3400,
    -2125, 2720), (68, -3776, -3035)), 4, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0169 : BasePool := (.leaf ⟨((-2125, -800, -4280), (4352,
    -539, -2060), (-136, -4748, 955)), 4, 1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0170 : BasePool := (.node gPool1p47_pool47Part0168
    gPool1p47_pool47Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0171 : BasePool := (.node gPool1p47_pool47Part0167
    gPool1p47_pool47Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0172 : BasePool := (.node gPool1p47_pool47Part0164
    gPool1p47_pool47Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0173 : BasePool := (.leaf ⟨((-2971, 3280, 1972), (-2672,
    -3565, 1904), (2740, 80, 3995)), 4,
    2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0174 : BasePool := (.leaf ⟨((2501, -3560, -2132), (2968,
    -205, 3824), (-2900, -3280, 2075)), 4, 2, 8,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0175 : BasePool := (.node gPool1p47_pool47Part0173
    gPool1p47_pool47Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0176 : BasePool := (.leaf ⟨((2405, -3980, 1360), (2956,
    485,
    -3808), (2992, 2720, 2669)), 4, 3, 4,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0177 : BasePool := (.leaf ⟨((3131, -3500, 1192), (3692,
    2875, -1256), (200, 1720, 4525)), 4, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0178 : BasePool := (.node gPool1p47_pool47Part0176
    gPool1p47_pool47Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0179 : BasePool := (.node gPool1p47_pool47Part0175
    gPool1p47_pool47Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0180 : BasePool := (.leaf ⟨((2461, -2740, -3148), (3652,
    -355, 3164), (-2020, -3980, 1885)), 4, 3,
    8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0181 : BasePool := (.leaf ⟨((-1811, 4448, -640), (-1120,
    -1115, -4580), (-4352, -1564, 1445)), 4, 4, 6,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0182 : BasePool := (.node gPool1p47_pool47Part0180
    gPool1p47_pool47Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0183 : BasePool := (.leaf ⟨((-805, 4720, 740), (-4480,
    -485,
    -1780), (-1660, -980, 4445)), 3, 0, 12,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0184 : BasePool := (.leaf ⟨((-2125, -2720, 3400), (4352,
    -1445, 1564), (136, 3740, 3077)), 4, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0185 : BasePool := (.node gPool1p47_pool47Part0183
    gPool1p47_pool47Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0186 : BasePool := (.node gPool1p47_pool47Part0182
    gPool1p47_pool47Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0187 : BasePool := (.node gPool1p47_pool47Part0179
    gPool1p47_pool47Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0188 : BasePool := (.node gPool1p47_pool47Part0172
    gPool1p47_pool47Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0189 : BasePool := (.node gPool1p47_pool47Part0157
    gPool1p47_pool47Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0190 : BasePool := (.leaf ⟨((-2203, 3280, 2804), (3920,
    205,
    2840), (1804,
    3560, -2747)), 3, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0191 : BasePool := (.leaf ⟨((-2851, 3868, -620), (-3820,
    -2915, -620), (-868, 124,
    4765)), 4, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0192 : BasePool := (.node gPool1p47_pool47Part0190
    gPool1p47_pool47Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0193 : BasePool := (.leaf ⟨((2669, -992, -3920), (2720,
    -3035, 2620), (-2992,
    -3644, -1115)), 4, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0194 : BasePool := (.leaf ⟨((-1115, -1120, -4580), (-256,
    -4685, 1208), (-4708,
    520, 1019)), 3, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0195 : BasePool := (.node gPool1p47_pool47Part0193
    gPool1p47_pool47Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0196 : BasePool := (.node gPool1p47_pool47Part0192
    gPool1p47_pool47Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0197 : BasePool := (.leaf ⟨((1075, -1720, 4400), (-3896,
    -2875,
    -172), (2672, -3500, -2021)), 4, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0198 : BasePool := (.leaf ⟨((2885, -3080, 2380), (-3752,
    -2989, 680),
    (1036, -2248, -4165)), 4, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0199 : BasePool := (.node gPool1p47_pool47Part0197
    gPool1p47_pool47Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0200 : BasePool := (.leaf ⟨((-485, -3980, -2720), (-2828,
    -1979,
    3400), (-3904, 1928, -2125)), 1, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0201 : BasePool := (.leaf ⟨((1925, -4220, -1400), (-1084,
    -1925,
    4312), (-4312, -1400, -1709)), 4, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0202 : BasePool := (.node gPool1p47_pool47Part0200
    gPool1p47_pool47Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0203 : BasePool := (.node gPool1p47_pool47Part0199
    gPool1p47_pool47Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0204 : BasePool := (.node gPool1p47_pool47Part0196
    gPool1p47_pool47Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0205 : BasePool := (.leaf ⟨((4205, -880,
    2240), (1264, 4645, -548), (-2048, 1060, 4261)), 1, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0206 : BasePool := (.leaf ⟨((-1075, 4720, 200),
    (-4016, -805, -2588), (-2488, -740, 4091)), 3, 2, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0207 : BasePool := (.node gPool1p47_pool47Part0205
    gPool1p47_pool47Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0208 : BasePool := (.leaf ⟨((3859, 2240, -1888),
    (1088, -3995, -2516), (-2720, 1580, -3685)), 4, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0209 : BasePool := (.leaf ⟨((-4195, -1340, 2020),
    (-1108, -2531, -3980), (2156, -3908, 1885)), 4, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0210 : BasePool := (.node gPool1p47_pool47Part0208
    gPool1p47_pool47Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0211 : BasePool := (.node gPool1p47_pool47Part0207
    gPool1p47_pool47Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0212 : BasePool := (.leaf ⟨((-2587,
    320, -4084), (-4000, 845, 2600), (884, 4760, -187)), 1, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0213 : BasePool := (.leaf ⟨((2125, 2720,
    -3400), (2944, -3685, -1108), (-3208, -1580, -3269)), 4, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0214 : BasePool := (.node gPool1p47_pool47Part0212
    gPool1p47_pool47Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0215 : BasePool := (.leaf ⟨((-1075,
    -2000, -4280), (-4688, -91, 1220), (-584, 4412, -1915)), 4, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0216 : BasePool := (.leaf ⟨((1905, -3150,
    -3150), (-4410, -849, -1818), (630, 3582, -3201)), 0, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0217 : BasePool := (.node gPool1p47_pool47Part0215
    gPool1p47_pool47Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0218 : BasePool := (.node gPool1p47_pool47Part0214
    gPool1p47_pool47Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0219 : BasePool := (.node gPool1p47_pool47Part0211
    gPool1p47_pool47Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0220 : BasePool := (.node gPool1p47_pool47Part0204
    gPool1p47_pool47Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0221 : BasePool := (.leaf ⟨((-635, -2180, -4280), (-4420,
    1955, -340), (1880, 3860, -2245)), 1, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0222 : BasePool := (.leaf ⟨((-4805, 620, 40), (620, 4765,
    620), (40, 620, -4805)), 3, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0223 : BasePool := (.node gPool1p47_pool47Part0221
    gPool1p47_pool47Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0224 : BasePool := (.leaf ⟨((403, -1760, -4496), (-4000,
    2405, -1300), (2704, 3820, -1253)), 1, 2, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0225 : BasePool := (.leaf ⟨((3397, 3160, 1396), (-1720,
    3245, -3160), (-2996, 1720, 3397)), 1, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0226 : BasePool := (.node gPool1p47_pool47Part0224
    gPool1p47_pool47Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0227 : BasePool := (.node gPool1p47_pool47Part0223
    gPool1p47_pool47Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0228 : BasePool := (.leaf ⟨((1285, 1180, -4520), (3484,
    -3365, 112), (-3112, -3280, -1741)), 1, 2, 14,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0229 : BasePool := (.leaf ⟨((-2053, 3740, -2296), (2020,
    -1445, -4160), (-3896, -2720, -947)), 1, 3, 3,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0230 : BasePool := (.node gPool1p47_pool47Part0228
    gPool1p47_pool47Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0231 : BasePool := (.leaf ⟨((3485, -2380, -2380), (1988,
    -1309, 4220), (-2716, -4012, 35)), 1, 4, 2,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0232 : BasePool := (.leaf ⟨((989, -2452, -4060), (-2300,
    -3875, 1780), (-4148, 1564, -1955)), 1, 4, 9,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0233 : BasePool := (.node gPool1p47_pool47Part0231
    gPool1p47_pool47Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0234 : BasePool := (.node gPool1p47_pool47Part0230
    gPool1p47_pool47Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0235 : BasePool := (.node gPool1p47_pool47Part0227
    gPool1p47_pool47Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0236 : BasePool := (.leaf ⟨((1925, -4216, 1412), (1720,
    2125, 4000), (-4100, -1088,
    2341)), 1, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0237 : BasePool := (.leaf ⟨((4445, 476, 1868), (980,
    3485,
    -3220), (-1660, 3332, 3101)), 1,
    5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0238 : BasePool := (.node gPool1p47_pool47Part0236
    gPool1p47_pool47Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0239 : BasePool := (.leaf ⟨((3035, 464, -3748), (-2320,
    -3565, -2320), (-2980, 3248, -2011)),
    1, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0240 : BasePool := (.leaf ⟨((3475, 3232, 976), (-800,
    2149,
    -4268), (-3280, 2900, 2075)), 1, 5, 9,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0241 : BasePool := (.node gPool1p47_pool47Part0239
    gPool1p47_pool47Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0242 : BasePool := (.node gPool1p47_pool47Part0238
    gPool1p47_pool47Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0243 : BasePool := (.leaf ⟨((-2995, 3584, -1288), (-1120,
    -2395, -4060), (-3640, -2212,
    2309)), 1, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0244 : BasePool := (.leaf ⟨((2405, 1760, -3820), (-4000,
    -403, -2704), (-1300, 4496,
    1253)), 1, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0245 : BasePool := (.node gPool1p47_pool47Part0243
    gPool1p47_pool47Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0246 : BasePool := (.leaf ⟨((1955, -340, -4420), (3740,
    -2467, 1844), (-2380,
    -4156, -733)), 1, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0247 : BasePool := (.leaf ⟨((-845, 3616, 3112), (-4480,
    485,
    -1780), (-1640, -3188,
    3259)), 1, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0248 : BasePool := (.node gPool1p47_pool47Part0246
    gPool1p47_pool47Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0249 : BasePool := (.node gPool1p47_pool47Part0245
    gPool1p47_pool47Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0250 : BasePool := (.node gPool1p47_pool47Part0242
    gPool1p47_pool47Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0251 : BasePool := (.node gPool1p47_pool47Part0235
    gPool1p47_pool47Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0252 : BasePool := (.node gPool1p47_pool47Part0220
    gPool1p47_pool47Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0253 : BasePool := (.node gPool1p47_pool47Part0189
    gPool1p47_pool47Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0254 : BasePool := (.node gPool1p47_pool47Part0126
    gPool1p47_pool47Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0255 : BasePool := (.leaf ⟨((4645,
    1060, -880), (-548, 4261, 2240), (1264, -2048, 4205)), 2, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0256 : BasePool := (.leaf ⟨((-3875, 220,
    2900), (-44, -4835, 308), (2908, 220, 3869)), 2, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0257 : BasePool := (.node gPool1p47_pool47Part0255
    gPool1p47_pool47Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0258 : BasePool := (.leaf ⟨((-3685, 3020,
    880), (-3124, -3355, -1568), (-368, -1760, 4499)), 2, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0259 : BasePool := (.leaf ⟨((4301, -1768, 1360),
    (920, -1285, -4580), (2032, 4324, -805)), 2, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0260 : BasePool := (.node gPool1p47_pool47Part0258
    gPool1p47_pool47Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0261 : BasePool := (.node gPool1p47_pool47Part0257
    gPool1p47_pool47Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0262 : BasePool := (.leaf ⟨((1133, -4144,
    -2240), (1456, -1883, 4220), (-4480, -1660, 805)), 2, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0263 : BasePool := (.leaf ⟨((1925, 1400, -4220),
    (2248, 3661, 2240), (3836, -2848, 805)), 2, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0264 : BasePool := (.node gPool1p47_pool47Part0262
    gPool1p47_pool47Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0265 : BasePool := (.leaf ⟨((-4165, -1972, -1496),
    (1780, -4421, 872), (-1720, 200, 4525)), 2, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0266 : BasePool := (.leaf ⟨((2125, -4232, -1024), (-3400,
    -901, -3332), (2720, 2180, -3365)), 2, 6, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0267 : BasePool := (.node gPool1p47_pool47Part0265
    gPool1p47_pool47Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0268 : BasePool := (.node gPool1p47_pool47Part0264
    gPool1p47_pool47Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0269 : BasePool := (.node gPool1p47_pool47Part0261
    gPool1p47_pool47Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0270 : BasePool := (.leaf ⟨((4165,
    1624, 1868), (-680, -2765, 3920), (2380, -3632, -2149)), 2, 6, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0271 : BasePool := (.leaf ⟨((-3323, 3236,
    -1400), (-1564, -3077, -3400), (-3160, -1880, 3155)), 3, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0272 : BasePool := (.node gPool1p47_pool47Part0270
    gPool1p47_pool47Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0273 : BasePool := (.leaf ⟨((2461,
    -3652, 2020), (2740, -355, -3980), (3148, 3164, 1885)), 3, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0274 : BasePool := (.leaf ⟨((-3227, -3436,
    1120), (2836, -1477, 3640), (-2240, 3080, 2995)), 3, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0275 : BasePool := (.node gPool1p47_pool47Part0273
    gPool1p47_pool47Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0276 : BasePool := (.node gPool1p47_pool47Part0272
    gPool1p47_pool47Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0277 : BasePool := (.leaf ⟨((-4795, -680, 140), (56, 595,
    4808), (-692, 4760, -581)), 3, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0278 : BasePool := (.leaf ⟨((2555, -680,
    -4060), (-4024, 595, -2632), (868, 4760, -251)), 3, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0279 : BasePool := (.node gPool1p47_pool47Part0277
    gPool1p47_pool47Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0280 : BasePool := (.leaf ⟨((4645, 320,
    -1340), (1376, -845, 4568), (68, -4760, -901)), 3, 2, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0281 : BasePool := (.leaf ⟨((-4499, 1760, -368),
    (-1568, -3355, 3124), (880, 3020, 3685)), 3, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0282 : BasePool := (.node gPool1p47_pool47Part0280
    gPool1p47_pool47Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0283 : BasePool := (.node gPool1p47_pool47Part0279
    gPool1p47_pool47Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0284 : BasePool := (.node gPool1p47_pool47Part0276
    gPool1p47_pool47Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0285 : BasePool := (.node gPool1p47_pool47Part0269
    gPool1p47_pool47Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0286 : BasePool := (.leaf ⟨((-1339, -200, 4652), (4552,
    -1075, 1264), (980, 4720, 485)), 3, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0287 : BasePool := (.leaf ⟨((4645,
    1220, 640), (-956, 4475, -1592), (-992, 1400, 4531)), 3, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0288 : BasePool := (.node gPool1p47_pool47Part0286
    gPool1p47_pool47Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0289 : BasePool := (.leaf ⟨((4403,
    1360, 1496), (2000, -2405, -3700), (-296, 3980, -2747)), 3, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0290 : BasePool := (.leaf ⟨((2333, -1244,
    -4060), (3244, -2467, 2620), (-2740, -3980, -355)), 3, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0291 : BasePool := (.node gPool1p47_pool47Part0289
    gPool1p47_pool47Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0292 : BasePool := (.node gPool1p47_pool47Part0288
    gPool1p47_pool47Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0293 : BasePool := (.leaf ⟨((3101, -1868, -3220), (1660,
    4445, -980), (3332, -476, 3485)), 3, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0294 : BasePool := (.leaf ⟨((4795, -460, 520), (-628,
    -4421,
    1880), (296, -1928, -4435)), 3, 4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0295 : BasePool := (.node gPool1p47_pool47Part0293
    gPool1p47_pool47Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0296 : BasePool := (.leaf ⟨((-163, -1316, -4660), (1684,
    -4387, 1180), (-4540, -1580, 605)), 3, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0297 : BasePool := (.leaf ⟨((-3805, -2972, 404), (340,
    221,
    4828), (-2980, 3820, 35)), 3, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0298 : BasePool := (.node gPool1p47_pool47Part0296
    gPool1p47_pool47Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0299 : BasePool := (.node gPool1p47_pool47Part0295
    gPool1p47_pool47Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0300 : BasePool := (.node gPool1p47_pool47Part0292
    gPool1p47_pool47Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0301 : BasePool := (.leaf ⟨((-3485, 3332, -476), (3220,
    3101, -1868), (-980, -1660, -4445)), 3, 6, 11,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0302 : BasePool := (.leaf ⟨((2845, -3700, 1300), (3740,
    3043, 476), (-1180, 724, 4643)), 3, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0303 : BasePool := (.node gPool1p47_pool47Part0301
    gPool1p47_pool47Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0304 : BasePool := (.leaf ⟨((485, -2720, -3980), (-3808,
    -2669, 1360), (-2956, 2992, -2405)), 4, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0305 : BasePool := (.leaf ⟨((173, -1736, -4520), (2264,
    4027, -1460), (4280, -2060, 955)), 4, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0306 : BasePool := (.node gPool1p47_pool47Part0304
    gPool1p47_pool47Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0307 : BasePool := (.node gPool1p47_pool47Part0303
    gPool1p47_pool47Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0308 : BasePool := (.leaf ⟨((4301, 1768, 1360), (2200,
    -2875, -3220), (-368, 3476, -3355)), 4, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0309 : BasePool := (.leaf ⟨((-4667, 620, -1144), (1300,
    2405, -4000), (56, -4160, -2483)), 4, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0310 : BasePool := (.node gPool1p47_pool47Part0308
    gPool1p47_pool47Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0311 : BasePool := (.leaf ⟨((2333, -2180, -3644), (140,
    4195, -2420), (4244, 1060, 2083)), 4, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0312 : BasePool := (.leaf ⟨((3805, -340, -2980), (2972,
    -221, 3820), (-404, -4828, 35)), 4, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0313 : BasePool := (.node gPool1p47_pool47Part0311
    gPool1p47_pool47Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0314 : BasePool := (.node gPool1p47_pool47Part0310
    gPool1p47_pool47Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0315 : BasePool := (.node gPool1p47_pool47Part0307
    gPool1p47_pool47Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0316 : BasePool := (.node gPool1p47_pool47Part0300
    gPool1p47_pool47Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0317 : BasePool := (.node gPool1p47_pool47Part0285
    gPool1p47_pool47Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0318 : BasePool := (.leaf ⟨((3461, 1852, -2840), (2620,
    1115, 3920), (2152, -4336,
    -205)), 4, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0319 : BasePool := (.leaf ⟨((3805, -2740, 1220), (-508,
    -2531, -4100), (2956, 3092,
    -2275)), 4, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0320 : BasePool := (.node gPool1p47_pool47Part0318
    gPool1p47_pool47Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0321 : BasePool := (.leaf ⟨((-1309, 4012, 2380), (700,
    -2275, 4220), (4612, 1484,
    35)), 4, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0322 : BasePool := (.leaf ⟨((4445, -476, -1868), (-980,
    3485, -3220), (1660, 3332, 3101)),
    4, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0323 : BasePool := (.node gPool1p47_pool47Part0321
    gPool1p47_pool47Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0324 : BasePool := (.node gPool1p47_pool47Part0320
    gPool1p47_pool47Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0325 : BasePool := (.leaf ⟨((-3155, -3160, 1880), (-1400,
    3323, 3236), (-3400, 1564,
    -3077)), 4, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0326 : BasePool := (.leaf ⟨((4645, 956, 992), (-1220,
    4475,
    1400), (-640, -1592, 4531)),
    4, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0327 : BasePool := (.node gPool1p47_pool47Part0325
    gPool1p47_pool47Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0328 : BasePool := (.leaf ⟨((3475, -976, -3232), (3280,
    2075, 2900), (800, -4268, 2149)),
    4, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0329 : BasePool := (.leaf ⟨((2885, -2380, -3080), (-3892,
    -1819, -2240), (-56, 3808, -2995)), 2, 4,
    3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0330 : BasePool := (.node gPool1p47_pool47Part0328
    gPool1p47_pool47Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0331 : BasePool := (.node gPool1p47_pool47Part0327
    gPool1p47_pool47Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0332 : BasePool := (.node gPool1p47_pool47Part0324
    gPool1p47_pool47Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0333 : BasePool := (.leaf ⟨((2527, -2014, 3610), (-3914,
    -2527, 1330), (1330,
    -3610, -2945)), 3, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0334 : BasePool := (.leaf ⟨((-1615, 4294, 1558), (-3230,
    95,
    -3610), (-3230, -2242,
    2831)), 4, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0335 : BasePool := (.node gPool1p47_pool47Part0333
    gPool1p47_pool47Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0336 : BasePool := (.leaf ⟨((3969, -2358, -1470), (-2658,
    -3969, -810), (-810,
    1470, -4545)), 0, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0337 : BasePool := (.leaf ⟨((-3279, -3330, -1278), (1530,
    255, -4590), (3222, -3510,
    879)), 0, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0338 : BasePool := (.node gPool1p47_pool47Part0336
    gPool1p47_pool47Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0339 : BasePool := (.node gPool1p47_pool47Part0335
    gPool1p47_pool47Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0340 : BasePool := (.leaf ⟨((3917, -256, -2840), (-2144,
    2917, -3220),
    (1880, 3860, 2245)), 2, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0341 : BasePool := (.leaf ⟨((1885, 4396, -772), (4420,
    -1955, -340), (-620,
    -572, -4771)), 2, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0342 : BasePool := (.node gPool1p47_pool47Part0340
    gPool1p47_pool47Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0343 : BasePool := (.leaf ⟨((1709, -4088, -1960), (-1960,
    -2555, 3620),
    (-4088, -484, -2555)), 3, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0344 : BasePool := (.leaf ⟨((4645, -1360, 220), (-592,
    -2669, -4000), (1244,
    3808, -2725)), 3, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0345 : BasePool := (.node gPool1p47_pool47Part0343
    gPool1p47_pool47Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0346 : BasePool := (.node gPool1p47_pool47Part0342
    gPool1p47_pool47Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0347 : BasePool := (.node gPool1p47_pool47Part0339
    gPool1p47_pool47Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0348 : BasePool := (.node gPool1p47_pool47Part0332
    gPool1p47_pool47Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0349 : BasePool := (.leaf ⟨((-2461, 3148, 2740),
    (2020, -1885, 3980), (3652, 3164, -355)), 4, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0350 : BasePool := (.leaf ⟨((-4475, 1592, 956), (1400,
    4531, -992), (-1220, -640, -4645)), 4, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0351 : BasePool := (.node gPool1p47_pool47Part0349
    gPool1p47_pool47Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0352 : BasePool := (.leaf ⟨((3685, 2516, -1888),
    (1580, -3995, -2240), (-2720, 1088, -3859)), 4, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0353 : BasePool := (.leaf ⟨((3155, -3656, -392),
    (-920, -1285, 4580), (-3560, -2908, -1531)), 4, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0354 : BasePool := (.node gPool1p47_pool47Part0352
    gPool1p47_pool47Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0355 : BasePool := (.node gPool1p47_pool47Part0351
    gPool1p47_pool47Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0356 : BasePool := (.leaf ⟨((-595,
    3400, -3400), (-3880, -2363, -1684), (-2840, 2516, 3013)), 3, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0357 : BasePool := (.leaf ⟨((-4465,
    1862, -266), (1330, 2641, -3838), (-1330, -3610, -2945)), 2, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0358 : BasePool := (.node gPool1p47_pool47Part0356
    gPool1p47_pool47Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0359 : BasePool := (.leaf ⟨((-3375, 714, 3402), (3150,
    -1377, 3414), (1470, 4590, 495)), 0, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0360 : BasePool := (.leaf ⟨((3355,
    3440, -620), (-1760, 2405, 3820), (3020, -2420, 2915)), 3, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0361 : BasePool := (.node gPool1p47_pool47Part0359
    gPool1p47_pool47Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0362 : BasePool := (.node gPool1p47_pool47Part0358
    gPool1p47_pool47Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0363 : BasePool := (.node gPool1p47_pool47Part0355
    gPool1p47_pool47Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0364 : BasePool := (.leaf ⟨((2501, -2132, -3560), (2900,
    -2075, 3280), (-2968, -3824, 205)), 4, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0365 : BasePool := (.leaf ⟨((4165, 2312, -884), (-1720,
    1459, -4288), (-1780, 4000, 2075)), 3, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0366 : BasePool := (.node gPool1p47_pool47Part0364
    gPool1p47_pool47Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0367 : BasePool := (.leaf ⟨((-805, 2848, -3836), (2240,
    3661, 2248), (4220, -1400, -1925)), 4, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0368 : BasePool := (.leaf ⟨((763, -4760, -484), (4600,
    595,
    1400), (-1316, -680, 4613)), 2, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0369 : BasePool := (.node gPool1p47_pool47Part0367
    gPool1p47_pool47Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0370 : BasePool := (.node gPool1p47_pool47Part0366
    gPool1p47_pool47Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0371 : BasePool := (.leaf ⟨((4589, -752, -1360), (1360,
    3995, 2380), (752, -2636, 3995)), 3, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0372 : BasePool := (.leaf ⟨((-2587, 4084, -320), (-884,
    -187, 4760), (4000, 2600, 845)), 4, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0373 : BasePool := (.node gPool1p47_pool47Part0371
    gPool1p47_pool47Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0374 : BasePool := (.leaf ⟨((-1955, 3740, -2380), (-3860,
    -157, 2924), (2180, 3076, 3043)), 4, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0375 : BasePool := (.leaf ⟨((1715, -4520, -320), (-3992,
    -1669, 2180), (-2144, -508, -4315)), 4, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0376 : BasePool := (.node gPool1p47_pool47Part0374
    gPool1p47_pool47Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0377 : BasePool := (.node gPool1p47_pool47Part0373
    gPool1p47_pool47Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0378 : BasePool := (.node gPool1p47_pool47Part0370
    gPool1p47_pool47Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0379 : BasePool := (.node gPool1p47_pool47Part0363
    gPool1p47_pool47Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0380 : BasePool := (.node gPool1p47_pool47Part0348
    gPool1p47_pool47Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0381 : BasePool := (.node gPool1p47_pool47Part0317
    gPool1p47_pool47Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0382 : BasePool := (.leaf ⟨((-4475, 1220, -1400), (-1796,
    -1915, 4072),
    (472, 4280, 2221)), 3, 2, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0383 : BasePool := (.leaf ⟨((805, -2240, 4220), (1360,
    -3995, -2380), (4580,
    1580, -35)), 2, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0384 : BasePool := (.node gPool1p47_pool47Part0382
    gPool1p47_pool47Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0385 : BasePool := (.leaf ⟨((2797, -3904, -640), (3904,
    2597, 1220), (-640,
    -1220, 4645)), 4, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0386 : BasePool := (.leaf ⟨((-4315, -320, -2180), (1088,
    3859, -2720), (1916, -2912,
    -3365)), 4, 1, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0387 : BasePool := (.node gPool1p47_pool47Part0385
    gPool1p47_pool47Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0388 : BasePool := (.node gPool1p47_pool47Part0384
    gPool1p47_pool47Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0389 : BasePool := (.leaf ⟨((4645, 1244, -592), (220,
    -2725,
    -4000),
    (-1360, 3808, -2669)), 4, 6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0390 : BasePool := (.leaf ⟨((-3995, -340, 2720), (-980,
    4667, -856), (-2560,
    -1256, -3917)), 4, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0391 : BasePool := (.node gPool1p47_pool47Part0389
    gPool1p47_pool47Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0392 : BasePool := (.leaf ⟨((-955, -4216, 2188), (3880,
    595,
    2840),
    (-2740, 2312, 3259)), 2, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0393 : BasePool := (.leaf ⟨((2245, 2840, 3220), (-1880,
    3917, -2144), (-3860,
    -256, 2917)), 3, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0394 : BasePool := (.node gPool1p47_pool47Part0392
    gPool1p47_pool47Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0395 : BasePool := (.node gPool1p47_pool47Part0391
    gPool1p47_pool47Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0396 : BasePool := (.node gPool1p47_pool47Part0388
    gPool1p47_pool47Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0397 : BasePool := (.leaf ⟨((-109, -4112, 2560), (4720,
    485,
    980), (-1088, 2516, 3995)), 4, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0398 : BasePool := (.leaf ⟨((-1075, -584, -4688), (4280,
    1915, -1220),
    (2000, -4412, 91)), 4, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0399 : BasePool := (.node gPool1p47_pool47Part0397
    gPool1p47_pool47Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0400 : BasePool := (.leaf ⟨((-955, 4660, 920), (4492,
    581,
    1720),
    (1544, 1192, -4435)), 3, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0401 : BasePool := (.leaf ⟨((187, -2380, 4216), (1460,
    -3995, -2320), (4616,
    1360, 563)), 3, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0402 : BasePool := (.node gPool1p47_pool47Part0400
    gPool1p47_pool47Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0403 : BasePool := (.node gPool1p47_pool47Part0399
    gPool1p47_pool47Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0404 : BasePool := (.leaf ⟨((-595, 3400, -3400), (1640,
    -3077, -3364),
    (-4520, -1564, -773)), 3, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0405 : BasePool := (.leaf ⟨((493, 1360, 4624), (-4624,
    1445,
    68), (-1360,
    -4420, 1445)), 1, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0406 : BasePool := (.node gPool1p47_pool47Part0404
    gPool1p47_pool47Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0407 : BasePool := (.leaf ⟨((605, 4540, 1580), (3740,
    -1445,
    2720), (3020,
    880, -3685)), 3, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0408 : BasePool := (.leaf ⟨((2079, 4122, 1470), (-1122,
    -1071, 4590), (4230, -2310,
    495)), 0, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0409 : BasePool := (.node gPool1p47_pool47Part0407
    gPool1p47_pool47Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0410 : BasePool := (.node gPool1p47_pool47Part0406
    gPool1p47_pool47Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0411 : BasePool := (.node gPool1p47_pool47Part0403
    gPool1p47_pool47Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0412 : BasePool := (.node gPool1p47_pool47Part0396
    gPool1p47_pool47Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0413 : BasePool := (.leaf ⟨((-1811, -4448, 640), (1120,
    -1115, -4580), (4352, -1564, 1445)), 1, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0414 : BasePool := (.leaf ⟨((-3451, 3332, 680), (1540,
    2395,
    -3920), (-3032, -2576, -2765)), 1, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0415 : BasePool := (.node gPool1p47_pool47Part0413
    gPool1p47_pool47Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0416 : BasePool := (.leaf ⟨((-4771, 572, 620), (-340,
    1955,
    -4420), (-772, -4396, -1885)), 1, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0417 : BasePool := (.leaf ⟨((3365, -1180, -3280), (3484,
    1285,
    3112), (112, -4520, 1741)), 1, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0418 : BasePool := (.node gPool1p47_pool47Part0416
    gPool1p47_pool47Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0419 : BasePool := (.node gPool1p47_pool47Part0415
    gPool1p47_pool47Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0420 : BasePool := (.leaf ⟨((-2909, -3740, 1012),
    (1012, -1955, -4316), (3740, -2380, 1955)), 1, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0421 : BasePool := (.leaf ⟨((4445, 980, -1660), (476,
    3485, 3332), (1868, -3220, 3101)), 1, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0422 : BasePool := (.node gPool1p47_pool47Part0420
    gPool1p47_pool47Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0423 : BasePool := (.leaf ⟨((-2797, -640, -3904), (-640,
    -4645, 1220), (-3904, 1220, 2597)), 1, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0424 : BasePool := (.leaf ⟨((4165, 2380, -680), (-308,
    1819,
    4480), (2456, -3808, 1715)), 1, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0425 : BasePool := (.node gPool1p47_pool47Part0423
    gPool1p47_pool47Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0426 : BasePool := (.node gPool1p47_pool47Part0422
    gPool1p47_pool47Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0427 : BasePool := (.node gPool1p47_pool47Part0419
    gPool1p47_pool47Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0428 : BasePool := (.leaf ⟨((3685, -2516,
    1888), (-1580, -3995, -2240), (2720, 1088, -3859)), 1, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0429 : BasePool := (.leaf ⟨((-2845, 212,
    -3916), (-3740, 1309, 2788), (1180, 4660, -605)), 1, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0430 : BasePool := (.node gPool1p47_pool47Part0428
    gPool1p47_pool47Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0431 : BasePool := (.leaf ⟨((-3995, 340,
    -2720), (980, 4667, -856), (2560, -1256, -3917)), 1, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0432 : BasePool := (.leaf ⟨((-4435, 1544,
    -1192), (920, -955, -4660), (-1720, -4492, 581)), 1, 6, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0433 : BasePool := (.node gPool1p47_pool47Part0431
    gPool1p47_pool47Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0434 : BasePool := (.node gPool1p47_pool47Part0430
    gPool1p47_pool47Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0435 : BasePool := (.leaf ⟨((-763, -484, -4760), (1316,
    4613, -680), (4600, -1400, -595)), 2, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0436 : BasePool := (.leaf ⟨((4499,
    368, -1760), (-880, -3685, -3020), (-1568, 3124, -3355)), 2, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0437 : BasePool := (.node gPool1p47_pool47Part0435
    gPool1p47_pool47Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0438 : BasePool := (.leaf ⟨((-3475, 1328, -3104), (-2000,
    2779, 3428), (2720, 3740, -1445)), 2, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0439 : BasePool := (.leaf ⟨((-4709, 1088, 340), (-800,
    -2125, -4280), (-812, -4216, 2245)), 3, 1, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0440 : BasePool := (.node gPool1p47_pool47Part0438
    gPool1p47_pool47Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0441 : BasePool := (.node gPool1p47_pool47Part0437
    gPool1p47_pool47Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0442 : BasePool := (.node gPool1p47_pool47Part0434
    gPool1p47_pool47Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0443 : BasePool := (.node gPool1p47_pool47Part0427
    gPool1p47_pool47Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0444 : BasePool := (.node gPool1p47_pool47Part0412
    gPool1p47_pool47Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0445 : BasePool := (.leaf ⟨((-2611, -3848, -1360), (520,
    -1915, 4420), (-4048, 2236,
    1445)), 3, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0446 : BasePool := (.leaf ⟨((4301, 1768, -1360), (-920,
    -1285, -4580), (-2032, 4324, -805)),
    3, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0447 : BasePool := (.node gPool1p47_pool47Part0445
    gPool1p47_pool47Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0448 : BasePool := (.leaf ⟨((1157, 3076, 3560), (4676,
    -1157, -520), (520, 3560, -3245)),
    3, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0449 : BasePool := (.leaf ⟨((3995, 1360, -2380), (-2608,
    3181, -2560), (844, 3392, 3355)), 3, 1,
    16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0450 : BasePool := (.node gPool1p47_pool47Part0448
    gPool1p47_pool47Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0451 : BasePool := (.node gPool1p47_pool47Part0447
    gPool1p47_pool47Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0452 : BasePool := (.leaf ⟨((4403, -1496, -1360), (-1496,
    -4603, 220), (-1360, 220,
    -4645)), 3, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0453 : BasePool := (.leaf ⟨((4589, 1360, 752), (752,
    -3995,
    2636), (1360, -2380, -3995)),
    3, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0454 : BasePool := (.node gPool1p47_pool47Part0452
    gPool1p47_pool47Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0455 : BasePool := (.leaf ⟨((1955, 2380, 3740), (4316,
    -1955, -1012), (1012, 3740, -2909)),
    3, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0456 : BasePool := (.leaf ⟨((-3995, 80, 2740), (-1904,
    -3565, -2672), (1972, -3280, 2971)), 3, 2,
    17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0457 : BasePool := (.node gPool1p47_pool47Part0455
    gPool1p47_pool47Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0458 : BasePool := (.node gPool1p47_pool47Part0454
    gPool1p47_pool47Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0459 : BasePool := (.node gPool1p47_pool47Part0451
    gPool1p47_pool47Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0460 : BasePool := (.leaf ⟨((-563, -1360, -4616), (2320,
    3995, -1460), (4216,
    -2380, 187)), 3, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0461 : BasePool := (.leaf ⟨((-571, -3860, -2872), (3628,
    -2245, 2296), (-3160, -1880,
    3155)), 3, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0462 : BasePool := (.node gPool1p47_pool47Part0460
    gPool1p47_pool47Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0463 : BasePool := (.leaf ⟨((3805, -2980, 340), (2740,
    3677,
    1564), (-1220, -1036,
    4573)), 3, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0464 : BasePool := (.leaf ⟨((-4067, 2444, 980), (2044,
    4067,
    -1660), (-1660, -980, -4445)),
    4, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0465 : BasePool := (.node gPool1p47_pool47Part0463
    gPool1p47_pool47Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0466 : BasePool := (.node gPool1p47_pool47Part0462
    gPool1p47_pool47Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0467 : BasePool := (.leaf ⟨((-3707, -3076, -520), (-1724,
    2693, -3640), (2600,
    -2600, -3155)), 4, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0468 : BasePool := (.leaf ⟨((-2245, -4280, 340), (-4216,
    2125, -1088), (812, -800,
    -4709)), 4, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0469 : BasePool := (.node gPool1p47_pool47Part0467
    gPool1p47_pool47Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0470 : BasePool := (.leaf ⟨((2221, 4280, -472), (4072,
    -1915, 1796), (1400, -1220,
    -4475)), 4, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0471 : BasePool := (.leaf ⟨((2075, 1780, 4000), (-4364,
    485,
    2048), (352, -4480, 1811)),
    4, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0472 : BasePool := (.node gPool1p47_pool47Part0470
    gPool1p47_pool47Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0473 : BasePool := (.node gPool1p47_pool47Part0469
    gPool1p47_pool47Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0474 : BasePool := (.node gPool1p47_pool47Part0466
    gPool1p47_pool47Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0475 : BasePool := (.node gPool1p47_pool47Part0459
    gPool1p47_pool47Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0476 : BasePool := (.leaf ⟨((4573, -1540, -436), (-340,
    355,
    -4820), (1564, 4580, 227)), 4, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0477 : BasePool := (.leaf ⟨((1133, 4480, 1456), (2240,
    805,
    -4220),
    (-4144, 1660, -1883)), 4, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0478 : BasePool := (.node gPool1p47_pool47Part0476
    gPool1p47_pool47Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0479 : BasePool := (.leaf ⟨((-1309, -4220, -1988), (4012,
    35,
    -2716), (2380, -2380, 3485)), 4, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0480 : BasePool := (.leaf ⟨((-2011, -4352, 700), (4000,
    -2125,
    -1720), (1852, -136, 4475)), 4, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0481 : BasePool := (.node gPool1p47_pool47Part0479
    gPool1p47_pool47Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0482 : BasePool := (.node gPool1p47_pool47Part0478
    gPool1p47_pool47Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0483 : BasePool := (.leaf ⟨((-605, -4660, -1180),
    (-2788, 1309, -3740), (3916, 212, -2845)), 4, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0484 : BasePool := (.leaf ⟨((-4795, -140, -680), (-140,
    -4453, 1904), (-680, 1904, 4403)), 4, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0485 : BasePool := (.node gPool1p47_pool47Part0483
    gPool1p47_pool47Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0486 : BasePool := (.leaf ⟨((805, 4220, 2240), (-1660,
    -1883, 4144), (4480, -1456, 1133)), 4, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0487 : BasePool := (.leaf ⟨((-3707, 3076, 520), (1724,
    2693,
    -3640), (-2600, -2600, -3155)), 1, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0488 : BasePool := (.node gPool1p47_pool47Part0486
    gPool1p47_pool47Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0489 : BasePool := (.node gPool1p47_pool47Part0485
    gPool1p47_pool47Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0490 : BasePool := (.node gPool1p47_pool47Part0482
    gPool1p47_pool47Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0491 : BasePool := (.leaf ⟨((2125, 4000,
    1720), (-4352, 2011, 700), (-136, -1852, 4475)), 1, 4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0492 : BasePool := (.leaf ⟨((3451, -968, -3260),
    (3400, 1075, 3280), (68, -4624, 1445)), 1, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0493 : BasePool := (.node gPool1p47_pool47Part0491
    gPool1p47_pool47Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0494 : BasePool := (.leaf ⟨((-3875, -2300, -1780),
    (-2452, 989, 4060), (-1564, 4148, -1955)), 2, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0495 : BasePool := (.leaf ⟨((1709, 4088, 1960), (1960,
    -2555, 3620), (4088, -484, -2555)), 2, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0496 : BasePool := (.node gPool1p47_pool47Part0494
    gPool1p47_pool47Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0497 : BasePool := (.node gPool1p47_pool47Part0493
    gPool1p47_pool47Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0498 : BasePool := (.leaf ⟨((1459, 2312,
    4000), (-1720, 4165, -1780), (-4288, -884, 2075)), 3, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0499 : BasePool := (.leaf ⟨((-2765, 680, -3920),
    (-1624, 4165, 1868), (3632, 2380, -2149)), 3, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0500 : BasePool := (.node gPool1p47_pool47Part0498
    gPool1p47_pool47Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0501 : BasePool := (.leaf ⟨((3293, 3076, -1780),
    (-3476, 3293, -740), (740, 1780, 4445)), 3, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0502 : BasePool := (.leaf ⟨((3749, -3068, -80), (2300,
    2725, 3280), (-2032, -2576, 3565)), 4, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0503 : BasePool := (.node gPool1p47_pool47Part0501
    gPool1p47_pool47Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0504 : BasePool := (.node gPool1p47_pool47Part0500
    gPool1p47_pool47Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0505 : BasePool := (.node gPool1p47_pool47Part0497
    gPool1p47_pool47Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0506 : BasePool := (.node gPool1p47_pool47Part0490
    gPool1p47_pool47Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0507 : BasePool := (.node gPool1p47_pool47Part0475
    gPool1p47_pool47Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0508 : BasePool := (.node gPool1p47_pool47Part0444
    gPool1p47_pool47Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0509 : BasePool := (.node gPool1p47_pool47Part0381
    gPool1p47_pool47Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47Part0510 : BasePool := (.node gPool1p47_pool47Part0254
    gPool1p47_pool47Part0509)

/-- Generated certificate root. -/
noncomputable def pool47 : BasePool := gPool1p47_pool47Part0510

theorem pool47_ok : poolValid 17 19 dirs17 dirs19 pool47 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
