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
noncomputable abbrev gPool1p47_pool47_part_0000 : BasePool := (.leaf ⟨((2125, 3904, -1928), (-2720,
    -485, -3980), (-3400, 2828, 1979)), 1, 5, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0001 : BasePool := (.leaf ⟨((3565, -2672, -1904), (3280,
    2971,
    1972), (80, -2740, 3995)), 1, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0002 : BasePool := (.node gPool1p47_pool47_part_0000
    gPool1p47_pool47_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0003 : BasePool := (.leaf ⟨((-2395, -4060, -1120),
    (-4060,
    1883,
    1856), (-1120, 1856, -4333)), 1, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0004 : BasePool := (.leaf ⟨((2995, 1288, -3584), (-3640,
    2309, -2212),
    (1120, 4060, 2395)), 1, 6, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0005 : BasePool := (.node gPool1p47_pool47_part_0003
    gPool1p47_pool47_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0006 : BasePool := (.node gPool1p47_pool47_part_0002
    gPool1p47_pool47_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0007 : BasePool := (.leaf ⟨((2245, 3628, 2296), (-3860,
    571,
    2872), (1880, -3160, 3155)), 1, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0008 : BasePool := (.leaf ⟨((-1925, -4100, -1720), (3652,
    -389,
    -3160), (2536, -2552, 3245)), 2, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0009 : BasePool := (.node gPool1p47_pool47_part_0007
    gPool1p47_pool47_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0010 : BasePool := (.leaf ⟨((4685, -520, 1120), (1208,
    1019,
    -4580), (256, 4708, 1115)), 2, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0011 : BasePool := (.leaf ⟨((-4795, 680, -140), (-56,
    595,
    4808),
    (692, 4760, -581)), 2, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0012 : BasePool := (.node gPool1p47_pool47_part_0010
    gPool1p47_pool47_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0013 : BasePool := (.node gPool1p47_pool47_part_0009
    gPool1p47_pool47_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0014 : BasePool := (.node gPool1p47_pool47_part_0006
    gPool1p47_pool47_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0015 : BasePool := (.leaf ⟨((-485, -4820, 80), (4564,
    -485, -1552), (1552, -80, 4589)), 2, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0016 : BasePool := (.leaf ⟨((-1075, -2224, 4168), (-3280,
    -2725,
    -2300), (3400, -3332, -901)), 2, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0017 : BasePool := (.node gPool1p47_pool47_part_0015
    gPool1p47_pool47_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0018 : BasePool := (.leaf ⟨((2915, 3428, -1796), (-3020,
    3421, 1628), (2420, 140, 4195)), 2, 5, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0019 : BasePool := (.leaf ⟨((3565, 2032, 2576), (80,
    3749,
    -3068),
    (-3280, 2300, 2725)), 2, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0020 : BasePool := (.node gPool1p47_pool47_part_0018
    gPool1p47_pool47_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0021 : BasePool := (.node gPool1p47_pool47_part_0017
    gPool1p47_pool47_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0022 : BasePool := (.leaf ⟨((4645, -548, -1264), (-1060,
    -4261, -2048), (-880, 2240, -4205)), 2, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0023 : BasePool := (.leaf ⟨((3805, 2980, -340), (-2740,
    3677,
    1564), (1220, -1036, 4573)), 2, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0024 : BasePool := (.node gPool1p47_pool47_part_0022
    gPool1p47_pool47_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0025 : BasePool := (.leaf ⟨((4165, -2444, 392), (-2380,
    -4165,
    -680), (680, 392, -4781)), 2, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0026 : BasePool := (.leaf ⟨((-101, 4832, 340), (4000,
    275,
    -2720),
    (-2732, 224, -3995)), 3, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0027 : BasePool := (.node gPool1p47_pool47_part_0025
    gPool1p47_pool47_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0028 : BasePool := (.node gPool1p47_pool47_part_0024
    gPool1p47_pool47_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0029 : BasePool := (.node gPool1p47_pool47_part_0021
    gPool1p47_pool47_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0030 : BasePool := (.node gPool1p47_pool47_part_0014
    gPool1p47_pool47_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0031 : BasePool := (.leaf ⟨((4165, -2380,
    -680), (-1868, -2149, -3920), (1624, 3632, -2765)), 3, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0032 : BasePool := (.leaf ⟨((2893, 3176, -2240),
    (2776, -3643, -1580), (-2720, -340, -3995)), 3, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0033 : BasePool := (.node gPool1p47_pool47_part_0031
    gPool1p47_pool47_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0034 : BasePool := (.leaf ⟨((-1309, -1988,
    4220), (-2380, -3485, -2380), (4012, -2716, -35)), 3, 4, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0035 : BasePool := (.leaf ⟨((-485, 4364, -2048),
    (1780, 2075, 4000), (4480, -352, -1811)), 3, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0036 : BasePool := (.node gPool1p47_pool47_part_0034
    gPool1p47_pool47_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0037 : BasePool := (.node gPool1p47_pool47_part_0033
    gPool1p47_pool47_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0038 : BasePool := (.leaf ⟨((1925, 3652,
    -2536), (4100, -389, 2552), (1720, -3160, -3245)), 3, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0039 : BasePool := (.leaf ⟨((-955, -4520, 1460),
    (4280, -173, 2264), (-2060, 1736, 4027)), 3, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0040 : BasePool := (.node gPool1p47_pool47_part_0038
    gPool1p47_pool47_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0041 : BasePool := (.leaf ⟨((3397, -2740, -2104),
    (-2380, -3995, 1360), (-2504, 80, -4147)), 4, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0042 : BasePool := (.leaf ⟨((-2221, -1400, 4072), (-472,
    -4475, -1796), (4280, -1220, 1915)), 4, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0043 : BasePool := (.node gPool1p47_pool47_part_0041
    gPool1p47_pool47_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0044 : BasePool := (.node gPool1p47_pool47_part_0040
    gPool1p47_pool47_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0045 : BasePool := (.node gPool1p47_pool47_part_0037
    gPool1p47_pool47_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0046 : BasePool := (.leaf ⟨((-4645,
    -1220, 640), (-956, 4475, 1592), (-992, 1400, -4531)), 4, 2, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0047 : BasePool := (.leaf ⟨((3643, -340,
    3176), (-1580, 3995, 2240), (-2776, -2720, 2893)), 4, 3, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0048 : BasePool := (.node gPool1p47_pool47_part_0046
    gPool1p47_pool47_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0049 : BasePool := (.leaf ⟨((2395,
    -1120, -4060), (-3584, -2995, -1288), (-2212, 3640, -2309)), 4, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0050 : BasePool := (.leaf ⟨((4709,
    1120, -212), (-1088, 4685, 584), (340, -520, 4805)), 4, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0051 : BasePool := (.node gPool1p47_pool47_part_0049
    gPool1p47_pool47_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0052 : BasePool := (.node gPool1p47_pool47_part_0048
    gPool1p47_pool47_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0053 : BasePool := (.leaf ⟨((3245, -3272, -1496), (3560,
    2629, 1972), (-520, -2420, 4165)), 4, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0054 : BasePool := (.leaf ⟨((-35,
    -1948, 4436), (1580, 4189, 1852), (-4580, 1460, 605)), 4, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0055 : BasePool := (.node gPool1p47_pool47_part_0053
    gPool1p47_pool47_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0056 : BasePool := (.leaf ⟨((3565,
    2672, 1904), (-3280, 2971, 1972), (-80, -2740, 3995)), 4, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0057 : BasePool := (.leaf ⟨((-2395, -3584,
    2212), (1120, -2995, -3640), (4060, -1288, 2309)), 4, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0058 : BasePool := (.node gPool1p47_pool47_part_0056
    gPool1p47_pool47_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0059 : BasePool := (.node gPool1p47_pool47_part_0055
    gPool1p47_pool47_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0060 : BasePool := (.node gPool1p47_pool47_part_0052
    gPool1p47_pool47_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0061 : BasePool := (.node gPool1p47_pool47_part_0045
    gPool1p47_pool47_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0062 : BasePool := (.node gPool1p47_pool47_part_0030
    gPool1p47_pool47_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0063 : BasePool := (.leaf ⟨((-205, -3560, 3280), (2840,
    -2747, -2804), (3920, 1804, 2203)), 4, 6,
    15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0064 : BasePool := (.leaf ⟨((-493, 4624, 1360), (1360,
    1445,
    -4420), (-4624, -68, -1445)), 4, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0065 : BasePool := (.node gPool1p47_pool47_part_0063
    gPool1p47_pool47_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0066 : BasePool := (.leaf ⟨((-4763, -80, -884), (880,
    205,
    -4760), (116, -4840, -187)), 1, 2, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0067 : BasePool := (.leaf ⟨((3131, 3500, -1192), (-3692,
    2875, -1256), (-200, 1720, 4525)), 1, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0068 : BasePool := (.node gPool1p47_pool47_part_0066
    gPool1p47_pool47_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0069 : BasePool := (.node gPool1p47_pool47_part_0065
    gPool1p47_pool47_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0070 : BasePool := (.leaf ⟨((-947, -4160, 2296), (2720,
    1445, 3740), (-3896, 2020, 2053)), 1, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0071 : BasePool := (.leaf ⟨((3155, -920, 3560), (3656,
    1285,
    -2908), (-392, 4580, 1531)), 3, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0072 : BasePool := (.node gPool1p47_pool47_part_0070
    gPool1p47_pool47_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0073 : BasePool := (.leaf ⟨((-403, 4000, 2704), (-1760,
    2405, -3820), (-4496, -1300, 1253)), 4, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0074 : BasePool := (.leaf ⟨((-1075, -4688, -584), (2000,
    91,
    -4412), (4280, -1220, 1915)), 4, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0075 : BasePool := (.node gPool1p47_pool47_part_0073
    gPool1p47_pool47_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0076 : BasePool := (.node gPool1p47_pool47_part_0072
    gPool1p47_pool47_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0077 : BasePool := (.node gPool1p47_pool47_part_0069
    gPool1p47_pool47_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0078 : BasePool := (.leaf ⟨((955, -3880, -2740), (920,
    2893,
    -3776), (4660, 224, 1307)), 4,
    5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0079 : BasePool := (.leaf ⟨((-2053, -3740, 2296), (-2020,
    -1445, -4160), (3896, -2720, -947)), 4, 2,
    2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0080 : BasePool := (.node gPool1p47_pool47_part_0078
    gPool1p47_pool47_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0081 : BasePool := (.leaf ⟨((-4645, -1220, 640), (-220,
    -1565, -4580), (1360, -4420, 1445)), 4,
    0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0082 : BasePool := (.leaf ⟨((-2275, -4220, 700), (-1484,
    35,
    -4612), (4012, -2380, -1309)), 4, 2, 9,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0083 : BasePool := (.node gPool1p47_pool47_part_0081
    gPool1p47_pool47_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0084 : BasePool := (.node gPool1p47_pool47_part_0080
    gPool1p47_pool47_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0085 : BasePool := (.leaf ⟨((-2587, 320, 4084), (-4000,
    845,
    -2600), (-884, -4760, -187)),
    2, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0086 : BasePool := (.leaf ⟨((1757, 3260, 3124), (1300,
    2845,
    -3700), (-4324, 2180, 157)), 2, 3, 8,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0087 : BasePool := (.node gPool1p47_pool47_part_0085
    gPool1p47_pool47_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0088 : BasePool := (.leaf ⟨((1309, 3740, 2788), (2380,
    1955,
    -3740), (-4012, 2380, -1309)), 3, 3, 0,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0089 : BasePool := (.leaf ⟨((-4645, 220, 1360), (1220,
    -1565, 4420), (640, 4580, 1445)), 4, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0090 : BasePool := (.node gPool1p47_pool47_part_0088
    gPool1p47_pool47_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0091 : BasePool := (.node gPool1p47_pool47_part_0087
    gPool1p47_pool47_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0092 : BasePool := (.node gPool1p47_pool47_part_0084
    gPool1p47_pool47_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0093 : BasePool := (.node gPool1p47_pool47_part_0077
    gPool1p47_pool47_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0094 : BasePool := (.leaf ⟨((1709, -4312, 1400), (1400,
    1925, 4220), (-4312, -1084,
    1925)), 1, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0095 : BasePool := (.leaf ⟨((-805, 3836, -2848), (-4220,
    -1925, -1400), (-2240, 2248,
    3661)), 1, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0096 : BasePool := (.node gPool1p47_pool47_part_0094
    gPool1p47_pool47_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0097 : BasePool := (.leaf ⟨((-2245, 4280, -340), (4216,
    2125, -1088), (-812, -800,
    -4709)), 1, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0098 : BasePool := (.leaf ⟨((-2885, -56, -3892), (-3080,
    2995, 2240), (2380, 3808,
    -1819)), 2, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0099 : BasePool := (.node gPool1p47_pool47_part_0097
    gPool1p47_pool47_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0100 : BasePool := (.node gPool1p47_pool47_part_0096
    gPool1p47_pool47_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0101 : BasePool := (.leaf ⟨((3293, -3076, 1780), (3476,
    3293, -740),
    (-740, 1780, 4445)), 2, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0102 : BasePool := (.leaf ⟨((-3685, -2720, -1580), (2944,
    -2125, -3208), (1108,
    -3400, 3269)), 4, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0103 : BasePool := (.node gPool1p47_pool47_part_0101
    gPool1p47_pool47_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0104 : BasePool := (.leaf ⟨((4253, 796, -2180), (1804,
    -3997, 2060), (-1460,
    -2620, -3805)), 4, 4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0105 : BasePool := (.leaf ⟨((4645, -220, 1360), (-1220,
    1565, 4420), (-640, -4580,
    1445)), 3, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0106 : BasePool := (.node gPool1p47_pool47_part_0104
    gPool1p47_pool47_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0107 : BasePool := (.node gPool1p47_pool47_part_0103
    gPool1p47_pool47_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0108 : BasePool := (.node gPool1p47_pool47_part_0100
    gPool1p47_pool47_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0109 : BasePool := (.leaf ⟨((-1309, 4012, -2380), (-2788,
    1309,
    3740), (3740, 2380, 1955)), 3, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0110 : BasePool := (.leaf ⟨((-3375, 3402, 714), (-1470,
    -495, -4590),
    (-3150, -3414, 1377)), 0, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0111 : BasePool := (.node gPool1p47_pool47_part_0109
    gPool1p47_pool47_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0112 : BasePool := (.leaf ⟨((-3077, 1564, 3400), (-3364,
    773,
    -3400), (-1640, -4520, 595)), 1, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0113 : BasePool := (.leaf ⟨((925, -3500, 3220), (-868,
    3101,
    3620),
    (-4676, -1268, -35)), 1, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0114 : BasePool := (.node gPool1p47_pool47_part_0112
    gPool1p47_pool47_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0115 : BasePool := (.node gPool1p47_pool47_part_0111
    gPool1p47_pool47_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0116 : BasePool := (.leaf ⟨((2363, 620, 4184), (-340,
    4805,
    -520), (-4216, -40, 2387)), 1, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0117 : BasePool := (.leaf ⟨((-3323, -1400, -3236),
    (-3160,
    3155, 1880),
    (1564, 3400, -3077)), 1, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0118 : BasePool := (.node gPool1p47_pool47_part_0116
    gPool1p47_pool47_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0119 : BasePool := (.leaf ⟨((-851, 2200, -4232), (3832,
    2875, 724),
    (2840, -3220, -2245)), 1, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0120 : BasePool := (.leaf ⟨((3749, 80, 3068), (2032,
    3565,
    -2576), (-2300,
    3280, 2725)), 1, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0121 : BasePool := (.node gPool1p47_pool47_part_0119
    gPool1p47_pool47_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0122 : BasePool := (.node gPool1p47_pool47_part_0118
    gPool1p47_pool47_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0123 : BasePool := (.node gPool1p47_pool47_part_0115
    gPool1p47_pool47_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0124 : BasePool := (.node gPool1p47_pool47_part_0108
    gPool1p47_pool47_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0125 : BasePool := (.node gPool1p47_pool47_part_0093
    gPool1p47_pool47_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0126 : BasePool := (.node gPool1p47_pool47_part_0062
    gPool1p47_pool47_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0127 : BasePool := (.leaf ⟨((2125,
    1720, 4000), (-136, 4475, -1852), (-4352, 700, 2011)), 1, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0128 : BasePool := (.leaf ⟨((-1115, 2620,
    -3920), (1852, -3461, -2840), (-4336, -2152, -205)), 1, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0129 : BasePool := (.node gPool1p47_pool47_part_0127
    gPool1p47_pool47_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0130 : BasePool := (.leaf ⟨((5, -2728,
    4004), (-4840, 179, 128), (-220, -4000, -2725)), 1, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0131 : BasePool := (.leaf ⟨((-2555, 4072, 604),
    (-2840, -1229, -3728), (-2980, -2320, 3035)), 1, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0132 : BasePool := (.node gPool1p47_pool47_part_0130
    gPool1p47_pool47_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0133 : BasePool := (.node gPool1p47_pool47_part_0129
    gPool1p47_pool47_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0134 : BasePool := (.leaf ⟨((2405,
    -4000, -1300), (-4160, -2483, -56), (-620, 1144, -4667)), 1, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0135 : BasePool := (.leaf ⟨((2875, -1256,
    -3692), (1720, 4525, -200), (3500, -1192, 3131)), 1, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0136 : BasePool := (.node gPool1p47_pool47_part_0134
    gPool1p47_pool47_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0137 : BasePool := (.leaf ⟨((3685, -368,
    3124), (-880, 4499, 1568), (-3020, -1760, 3355)), 1, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0138 : BasePool := (.leaf ⟨((-35, -92, -4844),
    (-3220, -3619, 92), (-3620, 3220, -35)), 1, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0139 : BasePool := (.node gPool1p47_pool47_part_0137
    gPool1p47_pool47_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0140 : BasePool := (.node gPool1p47_pool47_part_0136
    gPool1p47_pool47_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0141 : BasePool := (.node gPool1p47_pool47_part_0133
    gPool1p47_pool47_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0142 : BasePool := (.leaf ⟨((-2395, 3584, -2212), (-1120,
    -2995, -3640), (-4060, -1288, 2309)), 1, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0143 : BasePool := (.leaf ⟨((3451, -3032, -1540), (680,
    2765, -3920), (3332, 2576, 2395)), 2, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0144 : BasePool := (.node gPool1p47_pool47_part_0142
    gPool1p47_pool47_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0145 : BasePool := (.leaf ⟨((157, 3700, -3124), (-2180,
    2845, 3260), (4324, 1300, 1757)), 2, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0146 : BasePool := (.leaf ⟨((4645,
    -320, 1340), (-1376, -845, 4568), (-68, -4760, -901)), 2, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0147 : BasePool := (.node gPool1p47_pool47_part_0145
    gPool1p47_pool47_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0148 : BasePool := (.node gPool1p47_pool47_part_0144
    gPool1p47_pool47_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0149 : BasePool := (.leaf ⟨((-2125, 4280, -800), (4216,
    2245, 812), (1088, -340, -4709)), 2, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0150 : BasePool := (.leaf ⟨((-2387, 4216, -40), (4184,
    2363,
    -620), (-520, -340, -4805)), 2, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0151 : BasePool := (.node gPool1p47_pool47_part_0149
    gPool1p47_pool47_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0152 : BasePool := (.leaf ⟨((-4091, 2488, 740), (200,
    -1075,
    4720), (2588, 4016, 805)), 2, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0153 : BasePool := (.leaf ⟨((-3875,
    2900, 220), (2908, 3869, 220), (-44, 308, -4835)), 3, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0154 : BasePool := (.node gPool1p47_pool47_part_0152
    gPool1p47_pool47_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0155 : BasePool := (.node gPool1p47_pool47_part_0151
    gPool1p47_pool47_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0156 : BasePool := (.node gPool1p47_pool47_part_0148
    gPool1p47_pool47_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0157 : BasePool := (.node gPool1p47_pool47_part_0141
    gPool1p47_pool47_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0158 : BasePool := (.leaf ⟨((4453, 140, -1904), (140,
    4795,
    680), (1904, -680, 4403)), 3, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0159 : BasePool := (.leaf ⟨((-1955, 3740, 2380), (1012,
    2909, -3740), (-4316, -1012, -1955)), 3, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0160 : BasePool := (.node gPool1p47_pool47_part_0158
    gPool1p47_pool47_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0161 : BasePool := (.leaf ⟨((-187, -884, 4760), (-116,
    4763,
    880), (-4840, -80, -205)), 3, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0162 : BasePool := (.leaf ⟨((-3475, -2000, -2720), (1328,
    2779, -3740), (3104, -3428, -1445)), 4, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0163 : BasePool := (.node gPool1p47_pool47_part_0161
    gPool1p47_pool47_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0164 : BasePool := (.node gPool1p47_pool47_part_0160
    gPool1p47_pool47_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0165 : BasePool := (.leaf ⟨((3365, -2180, -2720), (-3332,
    -901, -3400), (1024, 4232, -2125)), 4, 1, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0166 : BasePool := (.leaf ⟨((4445, 1660, -980), (-1868,
    3101, -3220), (-476, 3332, 3485)), 4, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0167 : BasePool := (.node gPool1p47_pool47_part_0165
    gPool1p47_pool47_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0168 : BasePool := (.leaf ⟨((3451, 2168, -2620), (3400,
    -2125, 2720), (68, -3776, -3035)), 4, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0169 : BasePool := (.leaf ⟨((-2125, -800, -4280), (4352,
    -539, -2060), (-136, -4748, 955)), 4, 1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0170 : BasePool := (.node gPool1p47_pool47_part_0168
    gPool1p47_pool47_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0171 : BasePool := (.node gPool1p47_pool47_part_0167
    gPool1p47_pool47_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0172 : BasePool := (.node gPool1p47_pool47_part_0164
    gPool1p47_pool47_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0173 : BasePool := (.leaf ⟨((-2971, 3280, 1972), (-2672,
    -3565, 1904), (2740, 80, 3995)), 4,
    2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0174 : BasePool := (.leaf ⟨((2501, -3560, -2132), (2968,
    -205, 3824), (-2900, -3280, 2075)), 4, 2, 8,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0175 : BasePool := (.node gPool1p47_pool47_part_0173
    gPool1p47_pool47_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0176 : BasePool := (.leaf ⟨((2405, -3980, 1360), (2956,
    485,
    -3808), (2992, 2720, 2669)), 4, 3, 4,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0177 : BasePool := (.leaf ⟨((3131, -3500, 1192), (3692,
    2875, -1256), (200, 1720, 4525)), 4, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0178 : BasePool := (.node gPool1p47_pool47_part_0176
    gPool1p47_pool47_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0179 : BasePool := (.node gPool1p47_pool47_part_0175
    gPool1p47_pool47_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0180 : BasePool := (.leaf ⟨((2461, -2740, -3148), (3652,
    -355, 3164), (-2020, -3980, 1885)), 4, 3,
    8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0181 : BasePool := (.leaf ⟨((-1811, 4448, -640), (-1120,
    -1115, -4580), (-4352, -1564, 1445)), 4, 4, 6,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0182 : BasePool := (.node gPool1p47_pool47_part_0180
    gPool1p47_pool47_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0183 : BasePool := (.leaf ⟨((-805, 4720, 740), (-4480,
    -485,
    -1780), (-1660, -980, 4445)), 3, 0, 12,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0184 : BasePool := (.leaf ⟨((-2125, -2720, 3400), (4352,
    -1445, 1564), (136, 3740, 3077)), 4, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0185 : BasePool := (.node gPool1p47_pool47_part_0183
    gPool1p47_pool47_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0186 : BasePool := (.node gPool1p47_pool47_part_0182
    gPool1p47_pool47_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0187 : BasePool := (.node gPool1p47_pool47_part_0179
    gPool1p47_pool47_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0188 : BasePool := (.node gPool1p47_pool47_part_0172
    gPool1p47_pool47_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0189 : BasePool := (.node gPool1p47_pool47_part_0157
    gPool1p47_pool47_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0190 : BasePool := (.leaf ⟨((-2203, 3280, 2804), (3920,
    205,
    2840), (1804,
    3560, -2747)), 3, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0191 : BasePool := (.leaf ⟨((-2851, 3868, -620), (-3820,
    -2915, -620), (-868, 124,
    4765)), 4, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0192 : BasePool := (.node gPool1p47_pool47_part_0190
    gPool1p47_pool47_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0193 : BasePool := (.leaf ⟨((2669, -992, -3920), (2720,
    -3035, 2620), (-2992,
    -3644, -1115)), 4, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0194 : BasePool := (.leaf ⟨((-1115, -1120, -4580), (-256,
    -4685, 1208), (-4708,
    520, 1019)), 3, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0195 : BasePool := (.node gPool1p47_pool47_part_0193
    gPool1p47_pool47_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0196 : BasePool := (.node gPool1p47_pool47_part_0192
    gPool1p47_pool47_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0197 : BasePool := (.leaf ⟨((1075, -1720, 4400), (-3896,
    -2875,
    -172), (2672, -3500, -2021)), 4, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0198 : BasePool := (.leaf ⟨((2885, -3080, 2380), (-3752,
    -2989, 680),
    (1036, -2248, -4165)), 4, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0199 : BasePool := (.node gPool1p47_pool47_part_0197
    gPool1p47_pool47_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0200 : BasePool := (.leaf ⟨((-485, -3980, -2720), (-2828,
    -1979,
    3400), (-3904, 1928, -2125)), 1, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0201 : BasePool := (.leaf ⟨((1925, -4220, -1400), (-1084,
    -1925,
    4312), (-4312, -1400, -1709)), 4, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0202 : BasePool := (.node gPool1p47_pool47_part_0200
    gPool1p47_pool47_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0203 : BasePool := (.node gPool1p47_pool47_part_0199
    gPool1p47_pool47_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0204 : BasePool := (.node gPool1p47_pool47_part_0196
    gPool1p47_pool47_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0205 : BasePool := (.leaf ⟨((4205, -880,
    2240), (1264, 4645, -548), (-2048, 1060, 4261)), 1, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0206 : BasePool := (.leaf ⟨((-1075, 4720, 200),
    (-4016, -805, -2588), (-2488, -740, 4091)), 3, 2, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0207 : BasePool := (.node gPool1p47_pool47_part_0205
    gPool1p47_pool47_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0208 : BasePool := (.leaf ⟨((3859, 2240, -1888),
    (1088, -3995, -2516), (-2720, 1580, -3685)), 4, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0209 : BasePool := (.leaf ⟨((-4195, -1340, 2020),
    (-1108, -2531, -3980), (2156, -3908, 1885)), 4, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0210 : BasePool := (.node gPool1p47_pool47_part_0208
    gPool1p47_pool47_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0211 : BasePool := (.node gPool1p47_pool47_part_0207
    gPool1p47_pool47_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0212 : BasePool := (.leaf ⟨((-2587,
    320, -4084), (-4000, 845, 2600), (884, 4760, -187)), 1, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0213 : BasePool := (.leaf ⟨((2125, 2720,
    -3400), (2944, -3685, -1108), (-3208, -1580, -3269)), 4, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0214 : BasePool := (.node gPool1p47_pool47_part_0212
    gPool1p47_pool47_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0215 : BasePool := (.leaf ⟨((-1075,
    -2000, -4280), (-4688, -91, 1220), (-584, 4412, -1915)), 4, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0216 : BasePool := (.leaf ⟨((1905, -3150,
    -3150), (-4410, -849, -1818), (630, 3582, -3201)), 0, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0217 : BasePool := (.node gPool1p47_pool47_part_0215
    gPool1p47_pool47_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0218 : BasePool := (.node gPool1p47_pool47_part_0214
    gPool1p47_pool47_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0219 : BasePool := (.node gPool1p47_pool47_part_0211
    gPool1p47_pool47_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0220 : BasePool := (.node gPool1p47_pool47_part_0204
    gPool1p47_pool47_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0221 : BasePool := (.leaf ⟨((-635, -2180, -4280), (-4420,
    1955, -340), (1880, 3860, -2245)), 1, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0222 : BasePool := (.leaf ⟨((-4805, 620, 40), (620, 4765,
    620), (40, 620, -4805)), 3, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0223 : BasePool := (.node gPool1p47_pool47_part_0221
    gPool1p47_pool47_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0224 : BasePool := (.leaf ⟨((403, -1760, -4496), (-4000,
    2405, -1300), (2704, 3820, -1253)), 1, 2, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0225 : BasePool := (.leaf ⟨((3397, 3160, 1396), (-1720,
    3245, -3160), (-2996, 1720, 3397)), 1, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0226 : BasePool := (.node gPool1p47_pool47_part_0224
    gPool1p47_pool47_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0227 : BasePool := (.node gPool1p47_pool47_part_0223
    gPool1p47_pool47_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0228 : BasePool := (.leaf ⟨((1285, 1180, -4520), (3484,
    -3365, 112), (-3112, -3280, -1741)), 1, 2, 14,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0229 : BasePool := (.leaf ⟨((-2053, 3740, -2296), (2020,
    -1445, -4160), (-3896, -2720, -947)), 1, 3, 3,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0230 : BasePool := (.node gPool1p47_pool47_part_0228
    gPool1p47_pool47_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0231 : BasePool := (.leaf ⟨((3485, -2380, -2380), (1988,
    -1309, 4220), (-2716, -4012, 35)), 1, 4, 2,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0232 : BasePool := (.leaf ⟨((989, -2452, -4060), (-2300,
    -3875, 1780), (-4148, 1564, -1955)), 1, 4, 9,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0233 : BasePool := (.node gPool1p47_pool47_part_0231
    gPool1p47_pool47_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0234 : BasePool := (.node gPool1p47_pool47_part_0230
    gPool1p47_pool47_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0235 : BasePool := (.node gPool1p47_pool47_part_0227
    gPool1p47_pool47_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0236 : BasePool := (.leaf ⟨((1925, -4216, 1412), (1720,
    2125, 4000), (-4100, -1088,
    2341)), 1, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0237 : BasePool := (.leaf ⟨((4445, 476, 1868), (980,
    3485,
    -3220), (-1660, 3332, 3101)), 1,
    5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0238 : BasePool := (.node gPool1p47_pool47_part_0236
    gPool1p47_pool47_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0239 : BasePool := (.leaf ⟨((3035, 464, -3748), (-2320,
    -3565, -2320), (-2980, 3248, -2011)),
    1, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0240 : BasePool := (.leaf ⟨((3475, 3232, 976), (-800,
    2149,
    -4268), (-3280, 2900, 2075)), 1, 5, 9,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0241 : BasePool := (.node gPool1p47_pool47_part_0239
    gPool1p47_pool47_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0242 : BasePool := (.node gPool1p47_pool47_part_0238
    gPool1p47_pool47_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0243 : BasePool := (.leaf ⟨((-2995, 3584, -1288), (-1120,
    -2395, -4060), (-3640, -2212,
    2309)), 1, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0244 : BasePool := (.leaf ⟨((2405, 1760, -3820), (-4000,
    -403, -2704), (-1300, 4496,
    1253)), 1, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0245 : BasePool := (.node gPool1p47_pool47_part_0243
    gPool1p47_pool47_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0246 : BasePool := (.leaf ⟨((1955, -340, -4420), (3740,
    -2467, 1844), (-2380,
    -4156, -733)), 1, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0247 : BasePool := (.leaf ⟨((-845, 3616, 3112), (-4480,
    485,
    -1780), (-1640, -3188,
    3259)), 1, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0248 : BasePool := (.node gPool1p47_pool47_part_0246
    gPool1p47_pool47_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0249 : BasePool := (.node gPool1p47_pool47_part_0245
    gPool1p47_pool47_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0250 : BasePool := (.node gPool1p47_pool47_part_0242
    gPool1p47_pool47_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0251 : BasePool := (.node gPool1p47_pool47_part_0235
    gPool1p47_pool47_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0252 : BasePool := (.node gPool1p47_pool47_part_0220
    gPool1p47_pool47_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0253 : BasePool := (.node gPool1p47_pool47_part_0189
    gPool1p47_pool47_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0254 : BasePool := (.node gPool1p47_pool47_part_0126
    gPool1p47_pool47_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0255 : BasePool := (.leaf ⟨((4645,
    1060, -880), (-548, 4261, 2240), (1264, -2048, 4205)), 2, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0256 : BasePool := (.leaf ⟨((-3875, 220,
    2900), (-44, -4835, 308), (2908, 220, 3869)), 2, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0257 : BasePool := (.node gPool1p47_pool47_part_0255
    gPool1p47_pool47_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0258 : BasePool := (.leaf ⟨((-3685, 3020,
    880), (-3124, -3355, -1568), (-368, -1760, 4499)), 2, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0259 : BasePool := (.leaf ⟨((4301, -1768, 1360),
    (920, -1285, -4580), (2032, 4324, -805)), 2, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0260 : BasePool := (.node gPool1p47_pool47_part_0258
    gPool1p47_pool47_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0261 : BasePool := (.node gPool1p47_pool47_part_0257
    gPool1p47_pool47_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0262 : BasePool := (.leaf ⟨((1133, -4144,
    -2240), (1456, -1883, 4220), (-4480, -1660, 805)), 2, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0263 : BasePool := (.leaf ⟨((1925, 1400, -4220),
    (2248, 3661, 2240), (3836, -2848, 805)), 2, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0264 : BasePool := (.node gPool1p47_pool47_part_0262
    gPool1p47_pool47_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0265 : BasePool := (.leaf ⟨((-4165, -1972, -1496),
    (1780, -4421, 872), (-1720, 200, 4525)), 2, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0266 : BasePool := (.leaf ⟨((2125, -4232, -1024), (-3400,
    -901, -3332), (2720, 2180, -3365)), 2, 6, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0267 : BasePool := (.node gPool1p47_pool47_part_0265
    gPool1p47_pool47_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0268 : BasePool := (.node gPool1p47_pool47_part_0264
    gPool1p47_pool47_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0269 : BasePool := (.node gPool1p47_pool47_part_0261
    gPool1p47_pool47_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0270 : BasePool := (.leaf ⟨((4165,
    1624, 1868), (-680, -2765, 3920), (2380, -3632, -2149)), 2, 6, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0271 : BasePool := (.leaf ⟨((-3323, 3236,
    -1400), (-1564, -3077, -3400), (-3160, -1880, 3155)), 3, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0272 : BasePool := (.node gPool1p47_pool47_part_0270
    gPool1p47_pool47_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0273 : BasePool := (.leaf ⟨((2461,
    -3652, 2020), (2740, -355, -3980), (3148, 3164, 1885)), 3, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0274 : BasePool := (.leaf ⟨((-3227, -3436,
    1120), (2836, -1477, 3640), (-2240, 3080, 2995)), 3, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0275 : BasePool := (.node gPool1p47_pool47_part_0273
    gPool1p47_pool47_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0276 : BasePool := (.node gPool1p47_pool47_part_0272
    gPool1p47_pool47_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0277 : BasePool := (.leaf ⟨((-4795, -680, 140), (56, 595,
    4808), (-692, 4760, -581)), 3, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0278 : BasePool := (.leaf ⟨((2555, -680,
    -4060), (-4024, 595, -2632), (868, 4760, -251)), 3, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0279 : BasePool := (.node gPool1p47_pool47_part_0277
    gPool1p47_pool47_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0280 : BasePool := (.leaf ⟨((4645, 320,
    -1340), (1376, -845, 4568), (68, -4760, -901)), 3, 2, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0281 : BasePool := (.leaf ⟨((-4499, 1760, -368),
    (-1568, -3355, 3124), (880, 3020, 3685)), 3, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0282 : BasePool := (.node gPool1p47_pool47_part_0280
    gPool1p47_pool47_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0283 : BasePool := (.node gPool1p47_pool47_part_0279
    gPool1p47_pool47_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0284 : BasePool := (.node gPool1p47_pool47_part_0276
    gPool1p47_pool47_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0285 : BasePool := (.node gPool1p47_pool47_part_0269
    gPool1p47_pool47_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0286 : BasePool := (.leaf ⟨((-1339, -200, 4652), (4552,
    -1075, 1264), (980, 4720, 485)), 3, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0287 : BasePool := (.leaf ⟨((4645,
    1220, 640), (-956, 4475, -1592), (-992, 1400, 4531)), 3, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0288 : BasePool := (.node gPool1p47_pool47_part_0286
    gPool1p47_pool47_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0289 : BasePool := (.leaf ⟨((4403,
    1360, 1496), (2000, -2405, -3700), (-296, 3980, -2747)), 3, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0290 : BasePool := (.leaf ⟨((2333, -1244,
    -4060), (3244, -2467, 2620), (-2740, -3980, -355)), 3, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0291 : BasePool := (.node gPool1p47_pool47_part_0289
    gPool1p47_pool47_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0292 : BasePool := (.node gPool1p47_pool47_part_0288
    gPool1p47_pool47_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0293 : BasePool := (.leaf ⟨((3101, -1868, -3220), (1660,
    4445, -980), (3332, -476, 3485)), 3, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0294 : BasePool := (.leaf ⟨((4795, -460, 520), (-628,
    -4421,
    1880), (296, -1928, -4435)), 3, 4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0295 : BasePool := (.node gPool1p47_pool47_part_0293
    gPool1p47_pool47_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0296 : BasePool := (.leaf ⟨((-163, -1316, -4660), (1684,
    -4387, 1180), (-4540, -1580, 605)), 3, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0297 : BasePool := (.leaf ⟨((-3805, -2972, 404), (340,
    221,
    4828), (-2980, 3820, 35)), 3, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0298 : BasePool := (.node gPool1p47_pool47_part_0296
    gPool1p47_pool47_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0299 : BasePool := (.node gPool1p47_pool47_part_0295
    gPool1p47_pool47_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0300 : BasePool := (.node gPool1p47_pool47_part_0292
    gPool1p47_pool47_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0301 : BasePool := (.leaf ⟨((-3485, 3332, -476), (3220,
    3101, -1868), (-980, -1660, -4445)), 3, 6, 11,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0302 : BasePool := (.leaf ⟨((2845, -3700, 1300), (3740,
    3043, 476), (-1180, 724, 4643)), 3, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0303 : BasePool := (.node gPool1p47_pool47_part_0301
    gPool1p47_pool47_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0304 : BasePool := (.leaf ⟨((485, -2720, -3980), (-3808,
    -2669, 1360), (-2956, 2992, -2405)), 4, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0305 : BasePool := (.leaf ⟨((173, -1736, -4520), (2264,
    4027, -1460), (4280, -2060, 955)), 4, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0306 : BasePool := (.node gPool1p47_pool47_part_0304
    gPool1p47_pool47_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0307 : BasePool := (.node gPool1p47_pool47_part_0303
    gPool1p47_pool47_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0308 : BasePool := (.leaf ⟨((4301, 1768, 1360), (2200,
    -2875, -3220), (-368, 3476, -3355)), 4, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0309 : BasePool := (.leaf ⟨((-4667, 620, -1144), (1300,
    2405, -4000), (56, -4160, -2483)), 4, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0310 : BasePool := (.node gPool1p47_pool47_part_0308
    gPool1p47_pool47_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0311 : BasePool := (.leaf ⟨((2333, -2180, -3644), (140,
    4195, -2420), (4244, 1060, 2083)), 4, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0312 : BasePool := (.leaf ⟨((3805, -340, -2980), (2972,
    -221, 3820), (-404, -4828, 35)), 4, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0313 : BasePool := (.node gPool1p47_pool47_part_0311
    gPool1p47_pool47_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0314 : BasePool := (.node gPool1p47_pool47_part_0310
    gPool1p47_pool47_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0315 : BasePool := (.node gPool1p47_pool47_part_0307
    gPool1p47_pool47_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0316 : BasePool := (.node gPool1p47_pool47_part_0300
    gPool1p47_pool47_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0317 : BasePool := (.node gPool1p47_pool47_part_0285
    gPool1p47_pool47_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0318 : BasePool := (.leaf ⟨((3461, 1852, -2840), (2620,
    1115, 3920), (2152, -4336,
    -205)), 4, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0319 : BasePool := (.leaf ⟨((3805, -2740, 1220), (-508,
    -2531, -4100), (2956, 3092,
    -2275)), 4, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0320 : BasePool := (.node gPool1p47_pool47_part_0318
    gPool1p47_pool47_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0321 : BasePool := (.leaf ⟨((-1309, 4012, 2380), (700,
    -2275, 4220), (4612, 1484,
    35)), 4, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0322 : BasePool := (.leaf ⟨((4445, -476, -1868), (-980,
    3485, -3220), (1660, 3332, 3101)),
    4, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0323 : BasePool := (.node gPool1p47_pool47_part_0321
    gPool1p47_pool47_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0324 : BasePool := (.node gPool1p47_pool47_part_0320
    gPool1p47_pool47_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0325 : BasePool := (.leaf ⟨((-3155, -3160, 1880), (-1400,
    3323, 3236), (-3400, 1564,
    -3077)), 4, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0326 : BasePool := (.leaf ⟨((4645, 956, 992), (-1220,
    4475,
    1400), (-640, -1592, 4531)),
    4, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0327 : BasePool := (.node gPool1p47_pool47_part_0325
    gPool1p47_pool47_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0328 : BasePool := (.leaf ⟨((3475, -976, -3232), (3280,
    2075, 2900), (800, -4268, 2149)),
    4, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0329 : BasePool := (.leaf ⟨((2885, -2380, -3080), (-3892,
    -1819, -2240), (-56, 3808, -2995)), 2, 4,
    3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0330 : BasePool := (.node gPool1p47_pool47_part_0328
    gPool1p47_pool47_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0331 : BasePool := (.node gPool1p47_pool47_part_0327
    gPool1p47_pool47_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0332 : BasePool := (.node gPool1p47_pool47_part_0324
    gPool1p47_pool47_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0333 : BasePool := (.leaf ⟨((2527, -2014, 3610), (-3914,
    -2527, 1330), (1330,
    -3610, -2945)), 3, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0334 : BasePool := (.leaf ⟨((-1615, 4294, 1558), (-3230,
    95,
    -3610), (-3230, -2242,
    2831)), 4, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0335 : BasePool := (.node gPool1p47_pool47_part_0333
    gPool1p47_pool47_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0336 : BasePool := (.leaf ⟨((3969, -2358, -1470), (-2658,
    -3969, -810), (-810,
    1470, -4545)), 0, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0337 : BasePool := (.leaf ⟨((-3279, -3330, -1278), (1530,
    255, -4590), (3222, -3510,
    879)), 0, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0338 : BasePool := (.node gPool1p47_pool47_part_0336
    gPool1p47_pool47_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0339 : BasePool := (.node gPool1p47_pool47_part_0335
    gPool1p47_pool47_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0340 : BasePool := (.leaf ⟨((3917, -256, -2840), (-2144,
    2917, -3220),
    (1880, 3860, 2245)), 2, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0341 : BasePool := (.leaf ⟨((1885, 4396, -772), (4420,
    -1955, -340), (-620,
    -572, -4771)), 2, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0342 : BasePool := (.node gPool1p47_pool47_part_0340
    gPool1p47_pool47_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0343 : BasePool := (.leaf ⟨((1709, -4088, -1960), (-1960,
    -2555, 3620),
    (-4088, -484, -2555)), 3, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0344 : BasePool := (.leaf ⟨((4645, -1360, 220), (-592,
    -2669, -4000), (1244,
    3808, -2725)), 3, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0345 : BasePool := (.node gPool1p47_pool47_part_0343
    gPool1p47_pool47_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0346 : BasePool := (.node gPool1p47_pool47_part_0342
    gPool1p47_pool47_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0347 : BasePool := (.node gPool1p47_pool47_part_0339
    gPool1p47_pool47_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0348 : BasePool := (.node gPool1p47_pool47_part_0332
    gPool1p47_pool47_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0349 : BasePool := (.leaf ⟨((-2461, 3148, 2740),
    (2020, -1885, 3980), (3652, 3164, -355)), 4, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0350 : BasePool := (.leaf ⟨((-4475, 1592, 956), (1400,
    4531, -992), (-1220, -640, -4645)), 4, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0351 : BasePool := (.node gPool1p47_pool47_part_0349
    gPool1p47_pool47_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0352 : BasePool := (.leaf ⟨((3685, 2516, -1888),
    (1580, -3995, -2240), (-2720, 1088, -3859)), 4, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0353 : BasePool := (.leaf ⟨((3155, -3656, -392),
    (-920, -1285, 4580), (-3560, -2908, -1531)), 4, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0354 : BasePool := (.node gPool1p47_pool47_part_0352
    gPool1p47_pool47_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0355 : BasePool := (.node gPool1p47_pool47_part_0351
    gPool1p47_pool47_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0356 : BasePool := (.leaf ⟨((-595,
    3400, -3400), (-3880, -2363, -1684), (-2840, 2516, 3013)), 3, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0357 : BasePool := (.leaf ⟨((-4465,
    1862, -266), (1330, 2641, -3838), (-1330, -3610, -2945)), 2, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0358 : BasePool := (.node gPool1p47_pool47_part_0356
    gPool1p47_pool47_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0359 : BasePool := (.leaf ⟨((-3375, 714, 3402), (3150,
    -1377, 3414), (1470, 4590, 495)), 0, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0360 : BasePool := (.leaf ⟨((3355,
    3440, -620), (-1760, 2405, 3820), (3020, -2420, 2915)), 3, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0361 : BasePool := (.node gPool1p47_pool47_part_0359
    gPool1p47_pool47_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0362 : BasePool := (.node gPool1p47_pool47_part_0358
    gPool1p47_pool47_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0363 : BasePool := (.node gPool1p47_pool47_part_0355
    gPool1p47_pool47_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0364 : BasePool := (.leaf ⟨((2501, -2132, -3560), (2900,
    -2075, 3280), (-2968, -3824, 205)), 4, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0365 : BasePool := (.leaf ⟨((4165, 2312, -884), (-1720,
    1459, -4288), (-1780, 4000, 2075)), 3, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0366 : BasePool := (.node gPool1p47_pool47_part_0364
    gPool1p47_pool47_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0367 : BasePool := (.leaf ⟨((-805, 2848, -3836), (2240,
    3661, 2248), (4220, -1400, -1925)), 4, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0368 : BasePool := (.leaf ⟨((763, -4760, -484), (4600,
    595,
    1400), (-1316, -680, 4613)), 2, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0369 : BasePool := (.node gPool1p47_pool47_part_0367
    gPool1p47_pool47_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0370 : BasePool := (.node gPool1p47_pool47_part_0366
    gPool1p47_pool47_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0371 : BasePool := (.leaf ⟨((4589, -752, -1360), (1360,
    3995, 2380), (752, -2636, 3995)), 3, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0372 : BasePool := (.leaf ⟨((-2587, 4084, -320), (-884,
    -187, 4760), (4000, 2600, 845)), 4, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0373 : BasePool := (.node gPool1p47_pool47_part_0371
    gPool1p47_pool47_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0374 : BasePool := (.leaf ⟨((-1955, 3740, -2380), (-3860,
    -157, 2924), (2180, 3076, 3043)), 4, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0375 : BasePool := (.leaf ⟨((1715, -4520, -320), (-3992,
    -1669, 2180), (-2144, -508, -4315)), 4, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0376 : BasePool := (.node gPool1p47_pool47_part_0374
    gPool1p47_pool47_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0377 : BasePool := (.node gPool1p47_pool47_part_0373
    gPool1p47_pool47_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0378 : BasePool := (.node gPool1p47_pool47_part_0370
    gPool1p47_pool47_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0379 : BasePool := (.node gPool1p47_pool47_part_0363
    gPool1p47_pool47_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0380 : BasePool := (.node gPool1p47_pool47_part_0348
    gPool1p47_pool47_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0381 : BasePool := (.node gPool1p47_pool47_part_0317
    gPool1p47_pool47_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0382 : BasePool := (.leaf ⟨((-4475, 1220, -1400), (-1796,
    -1915, 4072),
    (472, 4280, 2221)), 3, 2, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0383 : BasePool := (.leaf ⟨((805, -2240, 4220), (1360,
    -3995, -2380), (4580,
    1580, -35)), 2, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0384 : BasePool := (.node gPool1p47_pool47_part_0382
    gPool1p47_pool47_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0385 : BasePool := (.leaf ⟨((2797, -3904, -640), (3904,
    2597, 1220), (-640,
    -1220, 4645)), 4, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0386 : BasePool := (.leaf ⟨((-4315, -320, -2180), (1088,
    3859, -2720), (1916, -2912,
    -3365)), 4, 1, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0387 : BasePool := (.node gPool1p47_pool47_part_0385
    gPool1p47_pool47_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0388 : BasePool := (.node gPool1p47_pool47_part_0384
    gPool1p47_pool47_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0389 : BasePool := (.leaf ⟨((4645, 1244, -592), (220,
    -2725,
    -4000),
    (-1360, 3808, -2669)), 4, 6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0390 : BasePool := (.leaf ⟨((-3995, -340, 2720), (-980,
    4667, -856), (-2560,
    -1256, -3917)), 4, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0391 : BasePool := (.node gPool1p47_pool47_part_0389
    gPool1p47_pool47_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0392 : BasePool := (.leaf ⟨((-955, -4216, 2188), (3880,
    595,
    2840),
    (-2740, 2312, 3259)), 2, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0393 : BasePool := (.leaf ⟨((2245, 2840, 3220), (-1880,
    3917, -2144), (-3860,
    -256, 2917)), 3, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0394 : BasePool := (.node gPool1p47_pool47_part_0392
    gPool1p47_pool47_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0395 : BasePool := (.node gPool1p47_pool47_part_0391
    gPool1p47_pool47_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0396 : BasePool := (.node gPool1p47_pool47_part_0388
    gPool1p47_pool47_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0397 : BasePool := (.leaf ⟨((-109, -4112, 2560), (4720,
    485,
    980), (-1088, 2516, 3995)), 4, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0398 : BasePool := (.leaf ⟨((-1075, -584, -4688), (4280,
    1915, -1220),
    (2000, -4412, 91)), 4, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0399 : BasePool := (.node gPool1p47_pool47_part_0397
    gPool1p47_pool47_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0400 : BasePool := (.leaf ⟨((-955, 4660, 920), (4492,
    581,
    1720),
    (1544, 1192, -4435)), 3, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0401 : BasePool := (.leaf ⟨((187, -2380, 4216), (1460,
    -3995, -2320), (4616,
    1360, 563)), 3, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0402 : BasePool := (.node gPool1p47_pool47_part_0400
    gPool1p47_pool47_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0403 : BasePool := (.node gPool1p47_pool47_part_0399
    gPool1p47_pool47_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0404 : BasePool := (.leaf ⟨((-595, 3400, -3400), (1640,
    -3077, -3364),
    (-4520, -1564, -773)), 3, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0405 : BasePool := (.leaf ⟨((493, 1360, 4624), (-4624,
    1445,
    68), (-1360,
    -4420, 1445)), 1, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0406 : BasePool := (.node gPool1p47_pool47_part_0404
    gPool1p47_pool47_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0407 : BasePool := (.leaf ⟨((605, 4540, 1580), (3740,
    -1445,
    2720), (3020,
    880, -3685)), 3, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0408 : BasePool := (.leaf ⟨((2079, 4122, 1470), (-1122,
    -1071, 4590), (4230, -2310,
    495)), 0, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0409 : BasePool := (.node gPool1p47_pool47_part_0407
    gPool1p47_pool47_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0410 : BasePool := (.node gPool1p47_pool47_part_0406
    gPool1p47_pool47_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0411 : BasePool := (.node gPool1p47_pool47_part_0403
    gPool1p47_pool47_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0412 : BasePool := (.node gPool1p47_pool47_part_0396
    gPool1p47_pool47_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0413 : BasePool := (.leaf ⟨((-1811, -4448, 640), (1120,
    -1115, -4580), (4352, -1564, 1445)), 1, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0414 : BasePool := (.leaf ⟨((-3451, 3332, 680), (1540,
    2395,
    -3920), (-3032, -2576, -2765)), 1, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0415 : BasePool := (.node gPool1p47_pool47_part_0413
    gPool1p47_pool47_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0416 : BasePool := (.leaf ⟨((-4771, 572, 620), (-340,
    1955,
    -4420), (-772, -4396, -1885)), 1, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0417 : BasePool := (.leaf ⟨((3365, -1180, -3280), (3484,
    1285,
    3112), (112, -4520, 1741)), 1, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0418 : BasePool := (.node gPool1p47_pool47_part_0416
    gPool1p47_pool47_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0419 : BasePool := (.node gPool1p47_pool47_part_0415
    gPool1p47_pool47_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0420 : BasePool := (.leaf ⟨((-2909, -3740, 1012),
    (1012, -1955, -4316), (3740, -2380, 1955)), 1, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0421 : BasePool := (.leaf ⟨((4445, 980, -1660), (476,
    3485, 3332), (1868, -3220, 3101)), 1, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0422 : BasePool := (.node gPool1p47_pool47_part_0420
    gPool1p47_pool47_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0423 : BasePool := (.leaf ⟨((-2797, -640, -3904), (-640,
    -4645, 1220), (-3904, 1220, 2597)), 1, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0424 : BasePool := (.leaf ⟨((4165, 2380, -680), (-308,
    1819,
    4480), (2456, -3808, 1715)), 1, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0425 : BasePool := (.node gPool1p47_pool47_part_0423
    gPool1p47_pool47_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0426 : BasePool := (.node gPool1p47_pool47_part_0422
    gPool1p47_pool47_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0427 : BasePool := (.node gPool1p47_pool47_part_0419
    gPool1p47_pool47_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0428 : BasePool := (.leaf ⟨((3685, -2516,
    1888), (-1580, -3995, -2240), (2720, 1088, -3859)), 1, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0429 : BasePool := (.leaf ⟨((-2845, 212,
    -3916), (-3740, 1309, 2788), (1180, 4660, -605)), 1, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0430 : BasePool := (.node gPool1p47_pool47_part_0428
    gPool1p47_pool47_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0431 : BasePool := (.leaf ⟨((-3995, 340,
    -2720), (980, 4667, -856), (2560, -1256, -3917)), 1, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0432 : BasePool := (.leaf ⟨((-4435, 1544,
    -1192), (920, -955, -4660), (-1720, -4492, 581)), 1, 6, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0433 : BasePool := (.node gPool1p47_pool47_part_0431
    gPool1p47_pool47_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0434 : BasePool := (.node gPool1p47_pool47_part_0430
    gPool1p47_pool47_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0435 : BasePool := (.leaf ⟨((-763, -484, -4760), (1316,
    4613, -680), (4600, -1400, -595)), 2, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0436 : BasePool := (.leaf ⟨((4499,
    368, -1760), (-880, -3685, -3020), (-1568, 3124, -3355)), 2, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0437 : BasePool := (.node gPool1p47_pool47_part_0435
    gPool1p47_pool47_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0438 : BasePool := (.leaf ⟨((-3475, 1328, -3104), (-2000,
    2779, 3428), (2720, 3740, -1445)), 2, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0439 : BasePool := (.leaf ⟨((-4709, 1088, 340), (-800,
    -2125, -4280), (-812, -4216, 2245)), 3, 1, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0440 : BasePool := (.node gPool1p47_pool47_part_0438
    gPool1p47_pool47_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0441 : BasePool := (.node gPool1p47_pool47_part_0437
    gPool1p47_pool47_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0442 : BasePool := (.node gPool1p47_pool47_part_0434
    gPool1p47_pool47_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0443 : BasePool := (.node gPool1p47_pool47_part_0427
    gPool1p47_pool47_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0444 : BasePool := (.node gPool1p47_pool47_part_0412
    gPool1p47_pool47_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0445 : BasePool := (.leaf ⟨((-2611, -3848, -1360), (520,
    -1915, 4420), (-4048, 2236,
    1445)), 3, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0446 : BasePool := (.leaf ⟨((4301, 1768, -1360), (-920,
    -1285, -4580), (-2032, 4324, -805)),
    3, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0447 : BasePool := (.node gPool1p47_pool47_part_0445
    gPool1p47_pool47_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0448 : BasePool := (.leaf ⟨((1157, 3076, 3560), (4676,
    -1157, -520), (520, 3560, -3245)),
    3, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0449 : BasePool := (.leaf ⟨((3995, 1360, -2380), (-2608,
    3181, -2560), (844, 3392, 3355)), 3, 1,
    16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0450 : BasePool := (.node gPool1p47_pool47_part_0448
    gPool1p47_pool47_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0451 : BasePool := (.node gPool1p47_pool47_part_0447
    gPool1p47_pool47_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0452 : BasePool := (.leaf ⟨((4403, -1496, -1360), (-1496,
    -4603, 220), (-1360, 220,
    -4645)), 3, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0453 : BasePool := (.leaf ⟨((4589, 1360, 752), (752,
    -3995,
    2636), (1360, -2380, -3995)),
    3, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0454 : BasePool := (.node gPool1p47_pool47_part_0452
    gPool1p47_pool47_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0455 : BasePool := (.leaf ⟨((1955, 2380, 3740), (4316,
    -1955, -1012), (1012, 3740, -2909)),
    3, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0456 : BasePool := (.leaf ⟨((-3995, 80, 2740), (-1904,
    -3565, -2672), (1972, -3280, 2971)), 3, 2,
    17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0457 : BasePool := (.node gPool1p47_pool47_part_0455
    gPool1p47_pool47_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0458 : BasePool := (.node gPool1p47_pool47_part_0454
    gPool1p47_pool47_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0459 : BasePool := (.node gPool1p47_pool47_part_0451
    gPool1p47_pool47_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0460 : BasePool := (.leaf ⟨((-563, -1360, -4616), (2320,
    3995, -1460), (4216,
    -2380, 187)), 3, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0461 : BasePool := (.leaf ⟨((-571, -3860, -2872), (3628,
    -2245, 2296), (-3160, -1880,
    3155)), 3, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0462 : BasePool := (.node gPool1p47_pool47_part_0460
    gPool1p47_pool47_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0463 : BasePool := (.leaf ⟨((3805, -2980, 340), (2740,
    3677,
    1564), (-1220, -1036,
    4573)), 3, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0464 : BasePool := (.leaf ⟨((-4067, 2444, 980), (2044,
    4067,
    -1660), (-1660, -980, -4445)),
    4, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0465 : BasePool := (.node gPool1p47_pool47_part_0463
    gPool1p47_pool47_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0466 : BasePool := (.node gPool1p47_pool47_part_0462
    gPool1p47_pool47_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0467 : BasePool := (.leaf ⟨((-3707, -3076, -520), (-1724,
    2693, -3640), (2600,
    -2600, -3155)), 4, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0468 : BasePool := (.leaf ⟨((-2245, -4280, 340), (-4216,
    2125, -1088), (812, -800,
    -4709)), 4, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0469 : BasePool := (.node gPool1p47_pool47_part_0467
    gPool1p47_pool47_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0470 : BasePool := (.leaf ⟨((2221, 4280, -472), (4072,
    -1915, 1796), (1400, -1220,
    -4475)), 4, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0471 : BasePool := (.leaf ⟨((2075, 1780, 4000), (-4364,
    485,
    2048), (352, -4480, 1811)),
    4, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0472 : BasePool := (.node gPool1p47_pool47_part_0470
    gPool1p47_pool47_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0473 : BasePool := (.node gPool1p47_pool47_part_0469
    gPool1p47_pool47_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0474 : BasePool := (.node gPool1p47_pool47_part_0466
    gPool1p47_pool47_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0475 : BasePool := (.node gPool1p47_pool47_part_0459
    gPool1p47_pool47_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0476 : BasePool := (.leaf ⟨((4573, -1540, -436), (-340,
    355,
    -4820), (1564, 4580, 227)), 4, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0477 : BasePool := (.leaf ⟨((1133, 4480, 1456), (2240,
    805,
    -4220),
    (-4144, 1660, -1883)), 4, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0478 : BasePool := (.node gPool1p47_pool47_part_0476
    gPool1p47_pool47_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0479 : BasePool := (.leaf ⟨((-1309, -4220, -1988), (4012,
    35,
    -2716), (2380, -2380, 3485)), 4, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0480 : BasePool := (.leaf ⟨((-2011, -4352, 700), (4000,
    -2125,
    -1720), (1852, -136, 4475)), 4, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0481 : BasePool := (.node gPool1p47_pool47_part_0479
    gPool1p47_pool47_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0482 : BasePool := (.node gPool1p47_pool47_part_0478
    gPool1p47_pool47_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0483 : BasePool := (.leaf ⟨((-605, -4660, -1180),
    (-2788, 1309, -3740), (3916, 212, -2845)), 4, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0484 : BasePool := (.leaf ⟨((-4795, -140, -680), (-140,
    -4453, 1904), (-680, 1904, 4403)), 4, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0485 : BasePool := (.node gPool1p47_pool47_part_0483
    gPool1p47_pool47_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0486 : BasePool := (.leaf ⟨((805, 4220, 2240), (-1660,
    -1883, 4144), (4480, -1456, 1133)), 4, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0487 : BasePool := (.leaf ⟨((-3707, 3076, 520), (1724,
    2693,
    -3640), (-2600, -2600, -3155)), 1, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0488 : BasePool := (.node gPool1p47_pool47_part_0486
    gPool1p47_pool47_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0489 : BasePool := (.node gPool1p47_pool47_part_0485
    gPool1p47_pool47_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0490 : BasePool := (.node gPool1p47_pool47_part_0482
    gPool1p47_pool47_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0491 : BasePool := (.leaf ⟨((2125, 4000,
    1720), (-4352, 2011, 700), (-136, -1852, 4475)), 1, 4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0492 : BasePool := (.leaf ⟨((3451, -968, -3260),
    (3400, 1075, 3280), (68, -4624, 1445)), 1, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0493 : BasePool := (.node gPool1p47_pool47_part_0491
    gPool1p47_pool47_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0494 : BasePool := (.leaf ⟨((-3875, -2300, -1780),
    (-2452, 989, 4060), (-1564, 4148, -1955)), 2, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0495 : BasePool := (.leaf ⟨((1709, 4088, 1960), (1960,
    -2555, 3620), (4088, -484, -2555)), 2, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0496 : BasePool := (.node gPool1p47_pool47_part_0494
    gPool1p47_pool47_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0497 : BasePool := (.node gPool1p47_pool47_part_0493
    gPool1p47_pool47_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0498 : BasePool := (.leaf ⟨((1459, 2312,
    4000), (-1720, 4165, -1780), (-4288, -884, 2075)), 3, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0499 : BasePool := (.leaf ⟨((-2765, 680, -3920),
    (-1624, 4165, 1868), (3632, 2380, -2149)), 3, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0500 : BasePool := (.node gPool1p47_pool47_part_0498
    gPool1p47_pool47_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0501 : BasePool := (.leaf ⟨((3293, 3076, -1780),
    (-3476, 3293, -740), (740, 1780, 4445)), 3, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0502 : BasePool := (.leaf ⟨((3749, -3068, -80), (2300,
    2725, 3280), (-2032, -2576, 3565)), 4, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0503 : BasePool := (.node gPool1p47_pool47_part_0501
    gPool1p47_pool47_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0504 : BasePool := (.node gPool1p47_pool47_part_0500
    gPool1p47_pool47_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0505 : BasePool := (.node gPool1p47_pool47_part_0497
    gPool1p47_pool47_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0506 : BasePool := (.node gPool1p47_pool47_part_0490
    gPool1p47_pool47_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0507 : BasePool := (.node gPool1p47_pool47_part_0475
    gPool1p47_pool47_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0508 : BasePool := (.node gPool1p47_pool47_part_0444
    gPool1p47_pool47_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0509 : BasePool := (.node gPool1p47_pool47_part_0381
    gPool1p47_pool47_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p47_pool47_part_0510 : BasePool := (.node gPool1p47_pool47_part_0254
    gPool1p47_pool47_part_0509)

/-- Generated certificate root. -/
noncomputable def pool47 : BasePool := gPool1p47_pool47_part_0510

theorem pool47_ok : poolValid 17 19 dirs17 dirs19 pool47 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
