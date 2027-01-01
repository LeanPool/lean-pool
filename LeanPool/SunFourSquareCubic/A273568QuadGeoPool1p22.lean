/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p22 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool22` for the quad geo pool1p22 case. -/
noncomputable abbrev gPool1p22_pool22_part_0000 : BasePool := (.leaf ⟨((-3451, -3332, 680), (68,
    901,
    4760), (-3400, 3400, -595)), 3, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0001 : BasePool := (.leaf ⟨((-4165, -1720, 1780), (680,
    2555, 4060),
    (-2380, 3740, -1955)), 2, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0002 : BasePool := (.node gPool1p22_pool22_part_0000
    gPool1p22_pool22_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0003 : BasePool := (.leaf ⟨((4095, 2310, -1170), (2574,
    -3393,
    2310), (282, -2574, -4095)), 0, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0004 : BasePool := (.leaf ⟨((3231, 2070, 2958), (-3390,
    3105, 1530),
    (-1242, -3090, 3519)), 0, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0005 : BasePool := (.node gPool1p22_pool22_part_0003
    gPool1p22_pool22_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0006 : BasePool := (.node gPool1p22_pool22_part_0002
    gPool1p22_pool22_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0007 : BasePool := (.leaf ⟨((3519, 1530, -2958), (-690,
    4545,
    1530), (3258, -690, 3519)), 0, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0008 : BasePool := (.leaf ⟨((-945, 4590, -1230), (4710,
    1071, 378),
    (630, -1122, -4671)), 0, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0009 : BasePool := (.node gPool1p22_pool22_part_0007
    gPool1p22_pool22_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0010 : BasePool := (.leaf ⟨((-495, 1998, -4386), (-3930,
    2385, 1530),
    (2790, 3714, 1377)), 0, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0011 : BasePool := (.leaf ⟨((-255, -4302, 2214), (1530,
    -2175, -4050), (4590,
    486, 1473)), 0, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0012 : BasePool := (.node gPool1p22_pool22_part_0010
    gPool1p22_pool22_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0013 : BasePool := (.node gPool1p22_pool22_part_0009
    gPool1p22_pool22_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0014 : BasePool := (.node gPool1p22_pool22_part_0006
    gPool1p22_pool22_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0015 : BasePool := (.leaf ⟨((3013, 1684, -3400), (2516,
    2363,
    3400), (2840, -3880, 595)), 2, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0016 : BasePool := (.leaf ⟨((2531, 3908, -1340), (3980,
    -1885, 2020),
    (1108, -2156, -4195)), 2, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0017 : BasePool := (.node gPool1p22_pool22_part_0015
    gPool1p22_pool22_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0018 : BasePool := (.leaf ⟨((3485, -3220, -980), (-3332,
    -3101,
    -1660), (476, 1868, -4445)), 2, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0019 : BasePool := (.leaf ⟨((-3035, -2720, -2620),
    (-3776,
    2125,
    2168), (-68, 3400, -3451)), 2, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0020 : BasePool := (.node gPool1p22_pool22_part_0018
    gPool1p22_pool22_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0021 : BasePool := (.node gPool1p22_pool22_part_0017
    gPool1p22_pool22_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0022 : BasePool := (.leaf ⟨((-2011, -700, -4352),
    (1852, -4475, -136), (-4000, -1720, 2125)), 2, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0023 : BasePool := (.leaf ⟨((2669, 3920, -992), (-2992,
    1115, -3644), (-2720, 2620, 3035)), 2, 3, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0024 : BasePool := (.node gPool1p22_pool22_part_0022
    gPool1p22_pool22_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0025 : BasePool := (.leaf ⟨((-2405, -2000, -3700),
    (-3440, -1517, 3056), (-2420, 4144, -667)), 2, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0026 : BasePool := (.leaf ⟨((-1075, 4688, -584),
    (-2000, 91, 4412), (4280, 1220, 1915)), 2, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0027 : BasePool := (.node gPool1p22_pool22_part_0025
    gPool1p22_pool22_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0028 : BasePool := (.node gPool1p22_pool22_part_0024
    gPool1p22_pool22_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0029 : BasePool := (.node gPool1p22_pool22_part_0021
    gPool1p22_pool22_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0030 : BasePool := (.node gPool1p22_pool22_part_0014
    gPool1p22_pool22_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0031 : BasePool := (.leaf ⟨((-3451, -68, -3400), (-3260,
    1445, 3280), (968, 4624, -1075)), 3, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0032 : BasePool := (.leaf ⟨((-3685, -1580, 2720), (2516,
    -3995, 1088), (1888, 2240, 3859)), 3, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0033 : BasePool := (.node gPool1p22_pool22_part_0031
    gPool1p22_pool22_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0034 : BasePool := (.leaf ⟨((-1075, 3280, -3400), (-4624,
    -1445, 68), (-968, 3260, 3451)), 3, 2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0035 : BasePool := (.leaf ⟨((3293,
    2020, 2924), (-460, 4195, -2380), (-3524, 1340, 3043)), 3, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0036 : BasePool := (.node gPool1p22_pool22_part_0034
    gPool1p22_pool22_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0037 : BasePool := (.node gPool1p22_pool22_part_0033
    gPool1p22_pool22_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0038 : BasePool := (.leaf ⟨((2845, 2180, -3260), (-3700,
    157, -3124), (-1300, 4324, 1757)), 3, 5, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0039 : BasePool := (.leaf ⟨((4525,
    872, -1496), (-200, 4421, 1972), (1720, -1780, 4165)), 3, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0040 : BasePool := (.node gPool1p22_pool22_part_0038
    gPool1p22_pool22_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0041 : BasePool := (.leaf ⟨((-95,
    -2090, 4370), (4750, 817, 494), (-950, 4294, 2033)), 2, 6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0042 : BasePool := (.leaf ⟨((4195, -460, 2380),
    (-140, -4795, -680), (2420, 520, -4165)), 3, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0043 : BasePool := (.node gPool1p22_pool22_part_0041
    gPool1p22_pool22_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0044 : BasePool := (.node gPool1p22_pool22_part_0040
    gPool1p22_pool22_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0045 : BasePool := (.node gPool1p22_pool22_part_0037
    gPool1p22_pool22_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0046 : BasePool := (.leaf ⟨((-3355, 2560, -2380), (1360,
    3995, 2380), (3220, 980, -3485)), 3, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0047 : BasePool := (.leaf ⟨((1729,
    4522, -190), (-4370, 1615, -1330), (-1178, 646, 4655)), 2, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0048 : BasePool := (.node gPool1p22_pool22_part_0046
    gPool1p22_pool22_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0049 : BasePool := (.leaf ⟨((-1309,
    2788, 3740), (-4012, 1309, -2380), (-2380, -3740, 1955)), 3, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0050 : BasePool := (.leaf ⟨((275, -4000,
    -2720), (-2720, 2125, -3400), (4000, 1720, -2125)), 2, 0, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0051 : BasePool := (.node gPool1p22_pool22_part_0049
    gPool1p22_pool22_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0052 : BasePool := (.node gPool1p22_pool22_part_0048
    gPool1p22_pool22_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0053 : BasePool := (.leaf ⟨((-901, -3400, -3332), (-4760,
    595, 680), (-68, 3400, -3451)), 2, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0054 : BasePool := (.leaf ⟨((2725,
    4000, -220), (-3280, 2075, -2900), (-2300, 1780, 3875)), 2, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0055 : BasePool := (.node gPool1p22_pool22_part_0053
    gPool1p22_pool22_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0056 : BasePool := (.leaf ⟨((1521,
    450, 4578), (-2310, -4095, 1170), (3978, -2550, -1071)), 0, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0057 : BasePool := (.leaf ⟨((3105, 198,
    -3714), (-3630, 1215, -2970), (810, 4686, 927)), 0, 6, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0058 : BasePool := (.node gPool1p22_pool22_part_0056
    gPool1p22_pool22_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0059 : BasePool := (.node gPool1p22_pool22_part_0055
    gPool1p22_pool22_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0060 : BasePool := (.node gPool1p22_pool22_part_0052
    gPool1p22_pool22_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0061 : BasePool := (.node gPool1p22_pool22_part_0045
    gPool1p22_pool22_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0062 : BasePool := (.node gPool1p22_pool22_part_0030
    gPool1p22_pool22_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0063 : BasePool := (.leaf ⟨((4335, 306, -2142), (1530,
    -3825, 2550), (-1530, -2958, -3519)), 0, 5,
    0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0064 : BasePool := (.leaf ⟨((805, -4580, -1360), (4220,
    35,
    2380), (-2240, -1580, 3995)), 2, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0065 : BasePool := (.node gPool1p22_pool22_part_0063
    gPool1p22_pool22_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0066 : BasePool := (.leaf ⟨((-1377, -1530, 4386), (4386,
    -1935, 702), (1530, 4170, 1935)), 0, 3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0067 : BasePool := (.leaf ⟨((3105, 1122, 3546), (-1530,
    -3825, 2550), (3390, -2754, -2097)), 0, 5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0068 : BasePool := (.node gPool1p22_pool22_part_0066
    gPool1p22_pool22_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0069 : BasePool := (.node gPool1p22_pool22_part_0065
    gPool1p22_pool22_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0070 : BasePool := (.leaf ⟨((-3825, 2286, -1902), (2550,
    927, -4014), (-1530, -4170, -1935)), 0, 5,
    17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0071 : BasePool := (.leaf ⟨((-4335, 738, 2034), (1530,
    -2175, 4050), (1530, 4266, 1713)), 0, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0072 : BasePool := (.node gPool1p22_pool22_part_0070
    gPool1p22_pool22_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0073 : BasePool := (.leaf ⟨((-805, 3836, 2848), (-4220,
    -1925, 1400), (2240, -2248, 3661)), 2, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0074 : BasePool := (.leaf ⟨((3685, -1228, 2896), (3020,
    2629, -2728), (-880, 3880, 2765)), 3, 5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0075 : BasePool := (.node gPool1p22_pool22_part_0073
    gPool1p22_pool22_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0076 : BasePool := (.node gPool1p22_pool22_part_0072
    gPool1p22_pool22_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0077 : BasePool := (.node gPool1p22_pool22_part_0069
    gPool1p22_pool22_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0078 : BasePool := (.leaf ⟨((2945, 1330, -3610), (3610,
    -2527, 2014), (-1330, -3914,
    -2527)), 3, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0079 : BasePool := (.leaf ⟨((3825, -1122, -2754), (2550,
    -1071, 3978), (-1530, -4590,
    -255)), 0, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0080 : BasePool := (.node gPool1p22_pool22_part_0078
    gPool1p22_pool22_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0081 : BasePool := (.leaf ⟨((-595, 2312, 4216), (680,
    -4165,
    2380), (4760, 884,
    187)), 2, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0082 : BasePool := (.leaf ⟨((595, 680, -4760), (3400,
    -3451,
    -68), (-3400, -3332, -901)), 3,
    5, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0083 : BasePool := (.node gPool1p22_pool22_part_0081
    gPool1p22_pool22_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0084 : BasePool := (.node gPool1p22_pool22_part_0080
    gPool1p22_pool22_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0085 : BasePool := (.leaf ⟨((-4335, 738, -2034), (1530,
    -2175, -4050), (-1530, -4266,
    1713)), 0, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0086 : BasePool := (.leaf ⟨((-255, 2754, 3978), (-810,
    3903,
    -2754), (-4770, -810, 255)),
    0, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0087 : BasePool := (.node gPool1p22_pool22_part_0085
    gPool1p22_pool22_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0088 : BasePool := (.leaf ⟨((845, -320, 4760), (4000,
    -2587,
    -884), (2600, 4084, -187)), 3,
    6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0089 : BasePool := (.leaf ⟨((205, 2840, -3920), (3560,
    -2747, -1804), (-3280, -2804, -2203)), 3, 6, 12,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0090 : BasePool := (.node gPool1p22_pool22_part_0088
    gPool1p22_pool22_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0091 : BasePool := (.node gPool1p22_pool22_part_0087
    gPool1p22_pool22_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0092 : BasePool := (.node gPool1p22_pool22_part_0084
    gPool1p22_pool22_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0093 : BasePool := (.node gPool1p22_pool22_part_0077
    gPool1p22_pool22_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0094 : BasePool := (.leaf ⟨((95, -4750, -950), (2090,
    -817,
    4294), (-4370,
    -494, 2033)), 2, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0095 : BasePool := (.leaf ⟨((-2125, 4216, 1088), (-3400,
    -2363, 2516), (2720, 340,
    3995)), 3, 5, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0096 : BasePool := (.node gPool1p22_pool22_part_0094
    gPool1p22_pool22_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0097 : BasePool := (.leaf ⟨((1115, 3920, 2620), (1120,
    2395,
    -4060), (-4580, 1540,
    -355)), 2, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0098 : BasePool := (.leaf ⟨((-2245, 340, 4280), (-3860,
    1955, -2180), (-1880, -4420,
    -635)), 3, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0099 : BasePool := (.node gPool1p22_pool22_part_0097
    gPool1p22_pool22_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0100 : BasePool := (.node gPool1p22_pool22_part_0096
    gPool1p22_pool22_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0101 : BasePool := (.leaf ⟨((3875, 220, 2900), (-2300,
    -2725, 3280), (1780,
    -4000, -2075)), 3, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0102 : BasePool := (.leaf ⟨((2079, -1122, -4230), (-4122,
    1071, -2310), (1470,
    4590, -495)), 0, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0103 : BasePool := (.node gPool1p22_pool22_part_0101
    gPool1p22_pool22_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0104 : BasePool := (.leaf ⟨((-1377, -714, 4590), (4590,
    -945, 1230), (714,
    4698, 945)), 0, 4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0105 : BasePool := (.leaf ⟨((3379, 472, 3440), (40,
    -4805,
    620), (3472, -404,
    -3355)), 2, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0106 : BasePool := (.node gPool1p22_pool22_part_0104
    gPool1p22_pool22_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0107 : BasePool := (.node gPool1p22_pool22_part_0103
    gPool1p22_pool22_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0108 : BasePool := (.node gPool1p22_pool22_part_0100
    gPool1p22_pool22_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0109 : BasePool := (.leaf ⟨((3485, 980, 3220), (-3332,
    349,
    3500),
    (476, -4732, 925)), 2, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0110 : BasePool := (.leaf ⟨((1955, 3740, 2380), (-4148,
    2461, -460), (-1564,
    -1852, 4195)), 2, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0111 : BasePool := (.node gPool1p22_pool22_part_0109
    gPool1p22_pool22_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0112 : BasePool := (.leaf ⟨((-2309, 2212, -3640), (4060,
    2395, -1120),
    (1288, -3584, -2995)), 2, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0113 : BasePool := (.leaf ⟨((1955, 3740, 2380), (-3860,
    157,
    2924), (2180,
    -3076, 3043)), 2, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0114 : BasePool := (.node gPool1p22_pool22_part_0112
    gPool1p22_pool22_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0115 : BasePool := (.node gPool1p22_pool22_part_0111
    gPool1p22_pool22_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0116 : BasePool := (.leaf ⟨((-3355, -3472, -404), (3440,
    -3379,
    472), (-620, 40, 4805)), 2, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0117 : BasePool := (.leaf ⟨((-35, -2380, -4220), (-4612,
    1309, -700),
    (1484, 4012, -2275)), 3, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0118 : BasePool := (.node gPool1p22_pool22_part_0116
    gPool1p22_pool22_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0119 : BasePool := (.leaf ⟨((-1669, 508, 4520), (-2180,
    -4315, -320),
    (3992, -2144, 1715)), 3, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0120 : BasePool := (.leaf ⟨((1925, -4100, -1720), (1412,
    2341, -4000), (4216,
    1088, 2125)), 3, 1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0121 : BasePool := (.node gPool1p22_pool22_part_0119
    gPool1p22_pool22_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0122 : BasePool := (.node gPool1p22_pool22_part_0118
    gPool1p22_pool22_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0123 : BasePool := (.node gPool1p22_pool22_part_0115
    gPool1p22_pool22_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0124 : BasePool := (.node gPool1p22_pool22_part_0108
    gPool1p22_pool22_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0125 : BasePool := (.node gPool1p22_pool22_part_0093
    gPool1p22_pool22_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0126 : BasePool := (.node gPool1p22_pool22_part_0062
    gPool1p22_pool22_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0127 : BasePool := (.leaf ⟨((-187,
    -116, -4840), (-884, 4763, -80), (4760, 880, -205)), 3, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0128 : BasePool := (.leaf ⟨((1445, 4624, 68),
    (-880, 205, 4760), (4540, -1432, 901)), 3, 6, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0129 : BasePool := (.node gPool1p22_pool22_part_0127
    gPool1p22_pool22_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0130 : BasePool := (.leaf ⟨((2363, -2516, -3400),
    (-1684, 3013, -3400), (3880, 2840, 595)), 3, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0131 : BasePool := (.leaf ⟨((-35, 1580, -4580), (-4804,
    -605, -172), (-628, 4540, 1571)), 3, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0132 : BasePool := (.node gPool1p22_pool22_part_0130
    gPool1p22_pool22_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0133 : BasePool := (.node gPool1p22_pool22_part_0129
    gPool1p22_pool22_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0134 : BasePool := (.leaf ⟨((2363, 2516, 3400),
    (-340, 3995, -2720), (-4216, 1088, 2125)), 2, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0135 : BasePool := (.leaf ⟨((3903, -2754, -810), (810,
    -255, 4770), (-2754, -3978, 255)), 0, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0136 : BasePool := (.node gPool1p22_pool22_part_0134
    gPool1p22_pool22_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0137 : BasePool := (.leaf ⟨((-4475, 1852, -136), (-700,
    -2011, -4352), (-1720, -4000, 2125)), 2, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0138 : BasePool := (.leaf ⟨((-2845, -1180, -3740), (2180,
    3365, -2720), (3260, -3280, -1445)), 2, 0, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0139 : BasePool := (.node gPool1p22_pool22_part_0137
    gPool1p22_pool22_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0140 : BasePool := (.node gPool1p22_pool22_part_0136
    gPool1p22_pool22_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0141 : BasePool := (.node gPool1p22_pool22_part_0133
    gPool1p22_pool22_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0142 : BasePool := (.leaf ⟨((-1615,
    -4294, 1558), (3230, 95, 3610), (-3230, 2242, 2831)), 2, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0143 : BasePool := (.leaf ⟨((-4195, 140,
    -2420), (-2180, -2333, 3644), (-1060, 4244, 2083)), 2, 6, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0144 : BasePool := (.node gPool1p22_pool22_part_0142
    gPool1p22_pool22_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0145 : BasePool := (.leaf ⟨((2915,
    -2684, -2788), (3020, -605, 3740), (-2420, -3988, 1309)), 3, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0146 : BasePool := (.leaf ⟨((4095, -1770,
    1890), (2310, 4095, -1170), (-1170, 1890, 4305)), 0, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0147 : BasePool := (.node gPool1p22_pool22_part_0145
    gPool1p22_pool22_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0148 : BasePool := (.node gPool1p22_pool22_part_0144
    gPool1p22_pool22_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0149 : BasePool := (.leaf ⟨((3365, -2180, 2720), (1180,
    -2845, -3740), (3280, 3260, -1445)), 3, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0150 : BasePool := (.leaf ⟨((4671, -822, -990), (-1278,
    -2529, -3930), (150, 4050, -2655)), 0, 1, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0151 : BasePool := (.node gPool1p22_pool22_part_0149
    gPool1p22_pool22_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0152 : BasePool := (.leaf ⟨((-2655, -3930, -990), (-1278,
    1935, -4254), (3846, -2070, -2097)), 0, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0153 : BasePool := (.leaf ⟨((1071, -4578, -1170), (-3978,
    -1521, 2310), (-2550, 450, -4095)), 0, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0154 : BasePool := (.node gPool1p22_pool22_part_0152
    gPool1p22_pool22_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0155 : BasePool := (.node gPool1p22_pool22_part_0151
    gPool1p22_pool22_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0156 : BasePool := (.node gPool1p22_pool22_part_0148
    gPool1p22_pool22_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0157 : BasePool := (.node gPool1p22_pool22_part_0141
    gPool1p22_pool22_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0158 : BasePool := (.leaf ⟨((-2669, 1360, -3808), (-2992,
    2405, 2956), (2720, 3980, -485)),
    2, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0159 : BasePool := (.leaf ⟨((2405, -3820, -1760), (-1300,
    1253, -4496), (4000, 2704, -403)), 2, 5,
    15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0160 : BasePool := (.node gPool1p22_pool22_part_0158
    gPool1p22_pool22_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0161 : BasePool := (.leaf ⟨((-2555, -2840, -2980), (1720,
    -3923, 2264), (-3740, 136, 3077)), 2,
    6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0162 : BasePool := (.leaf ⟨((3355, 1760, -3020), (1568,
    -4499, -880), (-3124, -368, -3685)), 3, 4, 9,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0163 : BasePool := (.node gPool1p22_pool22_part_0161
    gPool1p22_pool22_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0164 : BasePool := (.node gPool1p22_pool22_part_0160
    gPool1p22_pool22_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0165 : BasePool := (.leaf ⟨((4195, -1340, -2020), (-1108,
    2531, -3980), (2156, 3908, 1885)),
    2, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0166 : BasePool := (.leaf ⟨((3355, 2380, -2560), (3020,
    -187, 3784), (1760, -4216, -1613)), 2, 5,
    3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0167 : BasePool := (.node gPool1p22_pool22_part_0165
    gPool1p22_pool22_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0168 : BasePool := (.leaf ⟨((2405, -3980, -1360), (2956,
    485, 3808), (-2992, -2720, 2669)), 3, 2,
    4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0169 : BasePool := (.leaf ⟨((4435, -1720, -920), (-520,
    -3245, 3560), (-1880, -3160, -3155)), 3, 0, 9,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0170 : BasePool := (.node gPool1p22_pool22_part_0168
    gPool1p22_pool22_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0171 : BasePool := (.node gPool1p22_pool22_part_0167
    gPool1p22_pool22_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0172 : BasePool := (.node gPool1p22_pool22_part_0164
    gPool1p22_pool22_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0173 : BasePool := (.leaf ⟨((-1445, -3260, -3280), (3740,
    -2845, 1180), (-2720,
    -2180, 3365)), 2, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0174 : BasePool := (.leaf ⟨((3475, 2000, 2720), (-2608,
    4069, 340), (-2144, -1708,
    3995)), 4, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0175 : BasePool := (.node gPool1p22_pool22_part_0173
    gPool1p22_pool22_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0176 : BasePool := (.leaf ⟨((1445, 4576, -668), (2720,
    -275,
    4000), (3740, -1568,
    -2651)), 4, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0177 : BasePool := (.leaf ⟨((4165, 2380, -680), (884,
    -187,
    4760), (2312, -4216, -595)),
    1, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0178 : BasePool := (.node gPool1p22_pool22_part_0176
    gPool1p22_pool22_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0179 : BasePool := (.node gPool1p22_pool22_part_0175
    gPool1p22_pool22_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0180 : BasePool := (.leaf ⟨((595, 3400, 3400), (680,
    -3451,
    3332), (4760, 68,
    -901)), 1, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0181 : BasePool := (.leaf ⟨((-1075, -1720, 4400), (200,
    -4525, -1720), (4720, -200, 1075)),
    1, 0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0182 : BasePool := (.node gPool1p22_pool22_part_0180
    gPool1p22_pool22_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0183 : BasePool := (.leaf ⟨((2555, 4060, 680), (3740,
    -1955,
    -2380), (-1720, 1780, -4165)),
    3, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0184 : BasePool := (.leaf ⟨((-1915, 4280, 1220), (3880,
    955,
    2740), (2180, 2060, -3805)), 1, 0, 8,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0185 : BasePool := (.node gPool1p22_pool22_part_0183
    gPool1p22_pool22_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0186 : BasePool := (.node gPool1p22_pool22_part_0182
    gPool1p22_pool22_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0187 : BasePool := (.node gPool1p22_pool22_part_0179
    gPool1p22_pool22_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0188 : BasePool := (.node gPool1p22_pool22_part_0172
    gPool1p22_pool22_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0189 : BasePool := (.node gPool1p22_pool22_part_0157
    gPool1p22_pool22_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0190 : BasePool := (.leaf ⟨((-3155, -1880, 3160), (-920,
    4435, 1720),
    (-3560, 520, -3245)), 1, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0191 : BasePool := (.leaf ⟨((-1377, -4386, 1530), (2790,
    495, 3930), (-3714,
    1998, 2385)), 0, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0192 : BasePool := (.node gPool1p22_pool22_part_0190
    gPool1p22_pool22_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0193 : BasePool := (.leaf ⟨((-605, 4660, 1180), (1460,
    -955,
    4520), (4580,
    920, -1285)), 1, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0194 : BasePool := (.leaf ⟨((4545, -810, 1470), (-1470,
    -3969, 2358), (810, -2658,
    -3969)), 0, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0195 : BasePool := (.node gPool1p22_pool22_part_0193
    gPool1p22_pool22_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0196 : BasePool := (.node gPool1p22_pool22_part_0192
    gPool1p22_pool22_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0197 : BasePool := (.leaf ⟨((-2175, -1206, 4158), (-3150,
    3633, -594),
    (-2970, -2970, -2415)), 0, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0198 : BasePool := (.leaf ⟨((3519, 42, -3330), (-2142,
    -3681, -2310),
    (-2550, 3150, -2655)), 0, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0199 : BasePool := (.node gPool1p22_pool22_part_0197
    gPool1p22_pool22_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0200 : BasePool := (.leaf ⟨((-2079, -4230, -1122), (1470,
    495,
    -4590), (4122, -2310, 1071)), 0, 2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0201 : BasePool := (.leaf ⟨((4545, 1638, -366), (-1470,
    3375, -3150),
    (-810, 3066, 3663)), 0, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0202 : BasePool := (.node gPool1p22_pool22_part_0200
    gPool1p22_pool22_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0203 : BasePool := (.node gPool1p22_pool22_part_0199
    gPool1p22_pool22_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0204 : BasePool := (.node gPool1p22_pool22_part_0196
    gPool1p22_pool22_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0205 : BasePool := (.leaf ⟨((-2125, 2720, -3400),
    (-3904, 485, 2828), (1928, 3980, 1979)), 1, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0206 : BasePool := (.leaf ⟨((-4525, -1720, 200), (1496,
    -4165, -1972), (872, -1780, 4421)), 1, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0207 : BasePool := (.node gPool1p22_pool22_part_0205
    gPool1p22_pool22_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0208 : BasePool := (.leaf ⟨((283, 2320, -4244), (880,
    -4205, -2240), (-4756, -640, -667)), 1, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0209 : BasePool := (.leaf ⟨((1885, 4420, -620), (1972,
    -221,
    4420), (4004, -1972, -1885)), 1, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0210 : BasePool := (.node gPool1p22_pool22_part_0208
    gPool1p22_pool22_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0211 : BasePool := (.node gPool1p22_pool22_part_0207
    gPool1p22_pool22_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0212 : BasePool := (.leaf ⟨((-4525, 200, -1720),
    (1192, -3131, -3500), (-1256, -3692, 2875)), 1, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0213 : BasePool := (.leaf ⟨((-3475, 2144, -2608),
    (-2720, -3995, 340), (-2000, 1708, 4069)), 1, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0214 : BasePool := (.node gPool1p22_pool22_part_0212
    gPool1p22_pool22_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0215 : BasePool := (.leaf ⟨((-2995, 56, -3808),
    (-3080, -2885, 2380), (-2240, 3892, 1819)), 1, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0216 : BasePool := (.leaf ⟨((-4475, 472, -1796),
    (-1400, 2221, 4072), (1220, 4280, -1915)), 1, 6, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0217 : BasePool := (.node gPool1p22_pool22_part_0215
    gPool1p22_pool22_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0218 : BasePool := (.node gPool1p22_pool22_part_0214
    gPool1p22_pool22_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0219 : BasePool := (.node gPool1p22_pool22_part_0211
    gPool1p22_pool22_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0220 : BasePool := (.node gPool1p22_pool22_part_0204
    gPool1p22_pool22_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0221 : BasePool := (.leaf ⟨((-635, -2180, 4280), (1148,
    -4261, -2000), (4664, 752, 1075)), 2, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0222 : BasePool := (.leaf ⟨((-493, 3440, 3376), (-1360,
    -3355, 3220), (4624, -620, 1307)), 2, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0223 : BasePool := (.node gPool1p22_pool22_part_0221
    gPool1p22_pool22_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0224 : BasePool := (.leaf ⟨((3451, 2620, 2168), (-68,
    -3035,
    3776), (3400, -2720, -2125)), 2, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0225 : BasePool := (.leaf ⟨((-2125, -1720, 4000), (4216,
    -1925, 1412), (1088, 4100, 2341)), 2, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0226 : BasePool := (.node gPool1p22_pool22_part_0224
    gPool1p22_pool22_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0227 : BasePool := (.node gPool1p22_pool22_part_0223
    gPool1p22_pool22_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0228 : BasePool := (.leaf ⟨((2555, 3620, 1960), (-4060,
    2597, 496), (-680, -1904, 4403)), 2, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0229 : BasePool := (.leaf ⟨((4445, -740, -1780), (212,
    -4259, 2300), (-1916, -2188, -3875)), 3, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0230 : BasePool := (.node gPool1p22_pool22_part_0228
    gPool1p22_pool22_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0231 : BasePool := (.leaf ⟨((4645, -220, 1360), (1244,
    2725,
    -3808), (-592, 4000, 2669)), 3, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0232 : BasePool := (.leaf ⟨((1075, -3280, 3400), (-2224,
    2725, 3332), (-4168, -2300, -901)), 3, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0233 : BasePool := (.node gPool1p22_pool22_part_0231
    gPool1p22_pool22_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0234 : BasePool := (.node gPool1p22_pool22_part_0230
    gPool1p22_pool22_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0235 : BasePool := (.node gPool1p22_pool22_part_0227
    gPool1p22_pool22_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0236 : BasePool := (.leaf ⟨((-2395, -3920, -1540), (2576,
    -2765, 3032), (-3332, 680, 3451)),
    3, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0237 : BasePool := (.leaf ⟨((-901, 520, -4732), (1768,
    -4435, -824), (-4420, -1880, 635)), 3, 3, 17,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0238 : BasePool := (.node gPool1p22_pool22_part_0236
    gPool1p22_pool22_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0239 : BasePool := (.leaf ⟨((2125, -3400, -2720), (-4216,
    -2363, -340), (-1088, 2516, -3995)), 3, 1,
    0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0240 : BasePool := (.leaf ⟨((5, -4708, 1144), (3740, 731,
    2992), (-3080, 880, 3635)), 2, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0241 : BasePool := (.node gPool1p22_pool22_part_0239
    gPool1p22_pool22_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0242 : BasePool := (.node gPool1p22_pool22_part_0238
    gPool1p22_pool22_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0243 : BasePool := (.leaf ⟨((-2555, -2980, -2840), (-604,
    -3035, 3728), (-4072, 2320, 1229)), 3, 2,
    12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0244 : BasePool := (.leaf ⟨((-3077, -1564, 3400), (3364,
    773, 3400), (-1640, 4520, 595)), 3, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0245 : BasePool := (.node gPool1p22_pool22_part_0243
    gPool1p22_pool22_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0246 : BasePool := (.leaf ⟨((3485, 2380, -2380), (-2380,
    4165, 680), (2380, 680, 4165)), 3, 0, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0247 : BasePool := (.leaf ⟨((-2125, -4000, 1720), (2720,
    275, 4000), (-3400, 2720, 2125)), 2, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0248 : BasePool := (.node gPool1p22_pool22_part_0246
    gPool1p22_pool22_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0249 : BasePool := (.node gPool1p22_pool22_part_0245
    gPool1p22_pool22_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0250 : BasePool := (.node gPool1p22_pool22_part_0242
    gPool1p22_pool22_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0251 : BasePool := (.node gPool1p22_pool22_part_0235
    gPool1p22_pool22_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0252 : BasePool := (.node gPool1p22_pool22_part_0220
    gPool1p22_pool22_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0253 : BasePool := (.node gPool1p22_pool22_part_0189
    gPool1p22_pool22_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0254 : BasePool := (.node gPool1p22_pool22_part_0126
    gPool1p22_pool22_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0255 : BasePool := (.leaf ⟨((1925, 2248, 3836), (1400,
    3661,
    -2848), (-4220, 2240, 805)), 3, 6, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0256 : BasePool := (.leaf ⟨((-3043, 3076, 2180), (2924,
    157,
    3860),
    (2380, 3740, -1955)), 3, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0257 : BasePool := (.node gPool1p22_pool22_part_0255
    gPool1p22_pool22_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0258 : BasePool := (.leaf ⟨((-4301, -1768, 1360), (-1768,
    901,
    -4420), (1360, -4420, -1445)), 3, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0259 : BasePool := (.leaf ⟨((1615, 1330, -4370), (-3230,
    -2945,
    -2090), (-3230, 3610, -95)), 1, 0, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0260 : BasePool := (.node gPool1p22_pool22_part_0258
    gPool1p22_pool22_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0261 : BasePool := (.node gPool1p22_pool22_part_0257
    gPool1p22_pool22_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0262 : BasePool := (.leaf ⟨((1565, 1220, -4420), (220,
    4645, 1360), (4580, -640, 1445)), 1, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0263 : BasePool := (.leaf ⟨((3105, 3510, -1230), (1794,
    -2817,
    -3510), (-3258, 1794, -3105)), 0, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0264 : BasePool := (.node gPool1p22_pool22_part_0262
    gPool1p22_pool22_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0265 : BasePool := (.leaf ⟨((-275, 4000, -2720), (-4832,
    -101, 340), (224, 2732, 3995)), 1, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0266 : BasePool := (.leaf ⟨((-2989, -680, 3752), (2248,
    -4165,
    1036), (3080, 2380, 2885)), 3, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0267 : BasePool := (.node gPool1p22_pool22_part_0265
    gPool1p22_pool22_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0268 : BasePool := (.node gPool1p22_pool22_part_0264
    gPool1p22_pool22_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0269 : BasePool := (.node gPool1p22_pool22_part_0261
    gPool1p22_pool22_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0270 : BasePool := (.leaf ⟨((3997, 2060, 1804),
    (2620, -3805, -1460), (796, 2180, -4253)), 3, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0271 : BasePool := (.leaf ⟨((-2033, 4294, -950), (-494,
    817, 4750), (4370, 2090, 95)), 1, 4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0272 : BasePool := (.node gPool1p22_pool22_part_0270
    gPool1p22_pool22_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0273 : BasePool := (.leaf ⟨((495, -1470, 4590), (-690,
    4545,
    1530), (-4770, -810, 255)), 0, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0274 : BasePool := (.leaf ⟨((3553, 3230, 646), (-950, 95,
    4750), (3154,
    -3610, 703)), 3, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0275 : BasePool := (.node gPool1p22_pool22_part_0273
    gPool1p22_pool22_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0276 : BasePool := (.node gPool1p22_pool22_part_0272
    gPool1p22_pool22_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0277 : BasePool := (.leaf ⟨((495, 690, -4770), (1470,
    4545,
    810),
    (4590, -1530, 255)), 0, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0278 : BasePool := (.leaf ⟨((-2405, 4000, -1300), (-2000,
    -2405, -3700),
    (-3700, -1300, 2845)), 2, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0279 : BasePool := (.node gPool1p22_pool22_part_0277
    gPool1p22_pool22_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0280 : BasePool := (.leaf ⟨((-4645, -880, 1060), (-320,
    4315, 2180),
    (-1340, 2020, -4195)), 2, 0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0281 : BasePool := (.leaf ⟨((595, 1640, -4520), (-4760,
    845,
    -320), (680,
    4480, 1715)), 3, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0282 : BasePool := (.node gPool1p22_pool22_part_0280
    gPool1p22_pool22_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0283 : BasePool := (.node gPool1p22_pool22_part_0279
    gPool1p22_pool22_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0284 : BasePool := (.node gPool1p22_pool22_part_0276
    gPool1p22_pool22_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0285 : BasePool := (.node gPool1p22_pool22_part_0269
    gPool1p22_pool22_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0286 : BasePool := (.leaf ⟨((-205, -4840, -80),
    (3560, -205, 3280), (-3280, 80, 3565)), 2, 0, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0287 : BasePool := (.leaf ⟨((-1285, 4580, -920), (1180,
    -605, -4660), (-4520, -1460, -955)), 2, 0, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0288 : BasePool := (.node gPool1p22_pool22_part_0286
    gPool1p22_pool22_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0289 : BasePool := (.leaf ⟨((2245, -3860, 1880),
    (340, -1955, -4420), (4280, 2180, -635)), 2, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0290 : BasePool := (.leaf ⟨((-3355, -2560, -2380),
    (-1360, 3995, -2380), (3220, -980, -3485)), 1, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0291 : BasePool := (.node gPool1p22_pool22_part_0289
    gPool1p22_pool22_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0292 : BasePool := (.node gPool1p22_pool22_part_0288
    gPool1p22_pool22_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0293 : BasePool := (.leaf ⟨((3365,
    2720, 2180), (3280, -1445, -3260), (-1180, 3740, -2845)), 1, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0294 : BasePool := (.leaf ⟨((-3035,
    -2720, 2620), (2320, -3995, -1460), (2980, 340, 3805)), 1, 0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0295 : BasePool := (.node gPool1p22_pool22_part_0293
    gPool1p22_pool22_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0296 : BasePool := (.leaf ⟨((-2245,
    -340, 4280), (3860, 1955, 2180), (-1880, 4420, -635)), 1, 0, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0297 : BasePool := (.leaf ⟨((1115, -2620,
    3920), (4580, -355, -1540), (1120, 4060, 2395)), 1, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0298 : BasePool := (.node gPool1p22_pool22_part_0296
    gPool1p22_pool22_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0299 : BasePool := (.node gPool1p22_pool22_part_0295
    gPool1p22_pool22_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0300 : BasePool := (.node gPool1p22_pool22_part_0292
    gPool1p22_pool22_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0301 : BasePool := (.leaf ⟨((1075, 4720, -200), (4400,
    -1075, -1720), (-1720, 200, -4525)), 1, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0302 : BasePool := (.leaf ⟨((-3245, 520, 3560), (-1720,
    -4435, -920), (3160, -1880, 3155)), 2, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0303 : BasePool := (.node gPool1p22_pool22_part_0301
    gPool1p22_pool22_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0304 : BasePool := (.leaf ⟨((35, -2380, 4220), (1580,
    3995,
    2240), (-4580, 1360, 805)), 1, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0305 : BasePool := (.leaf ⟨((-955,
    920, -4660), (-4520, 1285, 1180), (1460, 4580, 605)), 1, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0306 : BasePool := (.node gPool1p22_pool22_part_0304
    gPool1p22_pool22_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0307 : BasePool := (.node gPool1p22_pool22_part_0303
    gPool1p22_pool22_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0308 : BasePool := (.leaf ⟨((-4645, 320, 1340), (-880,
    -4315, -2020), (1060, -2180, 4195)), 1, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0309 : BasePool := (.leaf ⟨((-2405, -4160, -620), (-1360,
    1445, -4420), (3980, -2020, -1885)), 1, 0, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0310 : BasePool := (.node gPool1p22_pool22_part_0308
    gPool1p22_pool22_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0311 : BasePool := (.leaf ⟨((3995, 2720, -340), (2320,
    -3035, 2980), (1460, -2620, -3805)), 1, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0312 : BasePool := (.leaf ⟨((-4165, -520, 2420), (680,
    -4795, 140), (2380, 460, 4195)), 1, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0313 : BasePool := (.node gPool1p22_pool22_part_0311
    gPool1p22_pool22_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0314 : BasePool := (.node gPool1p22_pool22_part_0310
    gPool1p22_pool22_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0315 : BasePool := (.node gPool1p22_pool22_part_0307
    gPool1p22_pool22_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0316 : BasePool := (.node gPool1p22_pool22_part_0300
    gPool1p22_pool22_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0317 : BasePool := (.node gPool1p22_pool22_part_0285
    gPool1p22_pool22_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0318 : BasePool := (.leaf ⟨((-1551, -18, 4590), (4518,
    849,
    1530), (-810, 4770,
    -255)), 0, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0319 : BasePool := (.leaf ⟨((-1377, 714, -4590), (-3150,
    3375, 1470), (3414, 3402, -495)),
    0, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0320 : BasePool := (.node gPool1p22_pool22_part_0318
    gPool1p22_pool22_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0321 : BasePool := (.leaf ⟨((609, 4662, 1170), (4338,
    -1041,
    1890), (2070, 810, -4305)), 0,
    1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0322 : BasePool := (.leaf ⟨((2385, -1530, 3930), (-3714,
    1377, 2790), (-1998, -4386, -495)), 0, 4, 3,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0323 : BasePool := (.node gPool1p22_pool22_part_0321
    gPool1p22_pool22_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0324 : BasePool := (.node gPool1p22_pool22_part_0320
    gPool1p22_pool22_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0325 : BasePool := (.leaf ⟨((-495, -2790, 3930), (4386,
    1377, 1530), (-1998, 3714, 2385)), 0,
    4, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0326 : BasePool := (.leaf ⟨((495, -2310, 4230), (-126,
    -4257, -2310), (4818, 126, -495)), 0, 4, 12,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0327 : BasePool := (.node gPool1p22_pool22_part_0325
    gPool1p22_pool22_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0328 : BasePool := (.leaf ⟨((3875, 2300, -1780), (-220,
    -2725, -4000), (-2900, 3280, -2075)), 1, 0,
    5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0329 : BasePool := (.leaf ⟨((-2075, 3280, -2900), (4000,
    2725, 220), (1780, -2300, -3875)), 1, 0, 11,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0330 : BasePool := (.node gPool1p22_pool22_part_0328
    gPool1p22_pool22_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0331 : BasePool := (.node gPool1p22_pool22_part_0327
    gPool1p22_pool22_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0332 : BasePool := (.node gPool1p22_pool22_part_0324
    gPool1p22_pool22_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0333 : BasePool := (.leaf ⟨((-2725, 2300, -3280), (-220,
    3875, 2900), (4000, 1780,
    -2075)), 1, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0334 : BasePool := (.leaf ⟨((4765, 620, -620), (620,
    -4805,
    -40), (-620, -40, -4805)), 3,
    0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0335 : BasePool := (.node gPool1p22_pool22_part_0333
    gPool1p22_pool22_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0336 : BasePool := (.leaf ⟨((-1551, -4518, -810), (-18,
    -849, 4770), (-4590, 1530, 255)), 0,
    1, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0337 : BasePool := (.leaf ⟨((801, -4770, -282), (-3930,
    -495, -2790), (2718, 690, -3951)), 0, 2, 5,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0338 : BasePool := (.node gPool1p22_pool22_part_0336
    gPool1p22_pool22_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0339 : BasePool := (.node gPool1p22_pool22_part_0335
    gPool1p22_pool22_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0340 : BasePool := (.leaf ⟨((-4095, -1770, 1890), (-2322,
    945, -4146), (1146, -4410, -1647)),
    0, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0341 : BasePool := (.leaf ⟨((-81, -4050, 2658), (150,
    2655,
    4050), (-4842, 150, 81)), 0, 3, 13,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0342 : BasePool := (.node gPool1p22_pool22_part_0340
    gPool1p22_pool22_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0343 : BasePool := (.leaf ⟨((-1377, -4590, -714), (-714,
    945, -4698), (4590, -1230, -945)), 0, 3,
    17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0344 : BasePool := (.leaf ⟨((-609, -4338, 2070), (-4662,
    1041, 810), (-1170, -1890, -4305)), 0, 4, 13,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0345 : BasePool := (.node gPool1p22_pool22_part_0343
    gPool1p22_pool22_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0346 : BasePool := (.node gPool1p22_pool22_part_0342
    gPool1p22_pool22_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0347 : BasePool := (.node gPool1p22_pool22_part_0339
    gPool1p22_pool22_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0348 : BasePool := (.node gPool1p22_pool22_part_0332
    gPool1p22_pool22_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0349 : BasePool := (.leaf ⟨((-255, 4590, -1530), (-2214,
    -1473, -4050),
    (-4302, 486, 2175)), 0, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0350 : BasePool := (.leaf ⟨((-2655, -2550, 3150), (-3330,
    3519, 42), (-2310,
    -2142, -3681)), 0, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0351 : BasePool := (.node gPool1p22_pool22_part_0349
    gPool1p22_pool22_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0352 : BasePool := (.leaf ⟨((-495, 4386, 1998), (2790,
    -1377, 3714), (3930,
    1530, -2385)), 0, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0353 : BasePool := (.leaf ⟨((-2175, 3654, 2322), (3150,
    -447, 3654), (2970, 3150,
    -2175)), 0, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0354 : BasePool := (.node gPool1p22_pool22_part_0352
    gPool1p22_pool22_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0355 : BasePool := (.node gPool1p22_pool22_part_0351
    gPool1p22_pool22_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0356 : BasePool := (.leaf ⟨((-2145, -990, 4230), (4230,
    -1551, 1782),
    (990, 4482, 1551)), 0, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0357 : BasePool := (.leaf ⟨((-1935, -702, 4386), (4170,
    -1935, 1530), (1530,
    4386, 1377)), 0, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0358 : BasePool := (.node gPool1p22_pool22_part_0356
    gPool1p22_pool22_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0359 : BasePool := (.leaf ⟨((2655, -150, -4050), (-4050,
    81,
    -2658), (150,
    4842, -81)), 0, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0360 : BasePool := (.leaf ⟨((-4335, -2034, -738), (-1530,
    1713, 4266), (-1530, 4050,
    -2175)), 0, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0361 : BasePool := (.node gPool1p22_pool22_part_0359
    gPool1p22_pool22_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0362 : BasePool := (.node gPool1p22_pool22_part_0358
    gPool1p22_pool22_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0363 : BasePool := (.node gPool1p22_pool22_part_0355
    gPool1p22_pool22_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0364 : BasePool := (.leaf ⟨((1935, -2070, 3930), (-2418,
    3105,
    2826), (-3726, -3090, 207)), 0, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0365 : BasePool := (.leaf ⟨((2511, -3630, -1998), (-3510,
    -3105,
    1230), (-2202, 810, -4239)), 0, 3, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0366 : BasePool := (.node gPool1p22_pool22_part_0364
    gPool1p22_pool22_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0367 : BasePool := (.leaf ⟨((-849, 4770, -18), (1530,
    255,
    -4590), (-4518, -810, -1551)), 0, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0368 : BasePool := (.leaf ⟨((3201, 3582, -630), (-1818,
    849,
    -4410), (-3150, 3150, 1905)), 0, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0369 : BasePool := (.node gPool1p22_pool22_part_0367
    gPool1p22_pool22_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0370 : BasePool := (.node gPool1p22_pool22_part_0366
    gPool1p22_pool22_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0371 : BasePool := (.leaf ⟨((2385, 3582, 2226),
    (4170, -2385, -630), (630, 2226, -4257)), 0, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0372 : BasePool := (.leaf ⟨((945, -2934, 3738), (3390,
    3087, 1566), (-3330, 2310, 2655)), 0, 5, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0373 : BasePool := (.node gPool1p22_pool22_part_0371
    gPool1p22_pool22_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0374 : BasePool := (.leaf ⟨((-3299, -3332, -1220),
    (-340, 1955, -4420), (3532, -2924, -1565)), 1, 1, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0375 : BasePool := (.leaf ⟨((-227, 1564, -4580), (-436,
    -4573, -1540), (-4820, 340, 355)), 1, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0376 : BasePool := (.node gPool1p22_pool22_part_0374
    gPool1p22_pool22_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0377 : BasePool := (.node gPool1p22_pool22_part_0373
    gPool1p22_pool22_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0378 : BasePool := (.node gPool1p22_pool22_part_0370
    gPool1p22_pool22_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0379 : BasePool := (.node gPool1p22_pool22_part_0363
    gPool1p22_pool22_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0380 : BasePool := (.node gPool1p22_pool22_part_0348
    gPool1p22_pool22_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0381 : BasePool := (.node gPool1p22_pool22_part_0317
    gPool1p22_pool22_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0382 : BasePool := (.leaf ⟨((3259, 3112, 1780), (-1640,
    -845, 4480), (3188, -3616, 485)), 1, 1, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0383 : BasePool := (.leaf ⟨((3661, 2848, -1400), (-2240,
    805, -4220), (-2248, 3836, 1925)), 1, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0384 : BasePool := (.node gPool1p22_pool22_part_0382
    gPool1p22_pool22_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0385 : BasePool := (.leaf ⟨((205, -3560, 3280), (-2968,
    2501, 2900), (-3824, -2132, -2075)), 1, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0386 : BasePool := (.leaf ⟨((1157, 4676, -520), (3076,
    -1157, -3560), (-3560, 520, -3245)), 1, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0387 : BasePool := (.node gPool1p22_pool22_part_0385
    gPool1p22_pool22_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0388 : BasePool := (.node gPool1p22_pool22_part_0384
    gPool1p22_pool22_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0389 : BasePool := (.leaf ⟨((-59, -212, 4840), (-4820,
    -485,
    -80), (488, -4816, -205)), 1, 1, 12,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0390 : BasePool := (.leaf ⟨((-4531, -640, 1592), (992,
    -4645, 956), (1400, 1220, 4475)), 1, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0391 : BasePool := (.node gPool1p22_pool22_part_0389
    gPool1p22_pool22_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0392 : BasePool := (.leaf ⟨((-2597, -1220, 3904), (1220,
    -4645, -640), (3904, 640, 2797)), 1, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0393 : BasePool := (.leaf ⟨((-4475, -1220, -1400), (1796,
    -1915, -4072), (472, -4280, 2221)), 1, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0394 : BasePool := (.node gPool1p22_pool22_part_0392
    gPool1p22_pool22_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0395 : BasePool := (.node gPool1p22_pool22_part_0391
    gPool1p22_pool22_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0396 : BasePool := (.node gPool1p22_pool22_part_0388
    gPool1p22_pool22_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0397 : BasePool := (.leaf ⟨((1819, 4480, -308), (3808,
    -1715, -2456), (-2380, 680, -4165)),
    1, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0398 : BasePool := (.leaf ⟨((-571, -2872, 3860), (-3160,
    3155, 1880), (-3628, -2296, -2245)), 1,
    4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0399 : BasePool := (.node gPool1p22_pool22_part_0397
    gPool1p22_pool22_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0400 : BasePool := (.leaf ⟨((-2461, -3652, -2020), (2740,
    355, -3980), (3148, -3164, 1885)),
    1, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0401 : BasePool := (.leaf ⟨((2669, -2992, 2720), (-3920,
    -1115, 2620), (-992, -3644, -3035)), 1, 4,
    11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0402 : BasePool := (.node gPool1p22_pool22_part_0400
    gPool1p22_pool22_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0403 : BasePool := (.node gPool1p22_pool22_part_0399
    gPool1p22_pool22_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0404 : BasePool := (.leaf ⟨((-1669, 3992, 2180), (-4520,
    -1715, -320), (508, -2144,
    4315)), 1, 4, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0405 : BasePool := (.leaf ⟨((4741, 712, 700), (-920,
    4435,
    1720), (-388, -1816, 4475)), 1,
    4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0406 : BasePool := (.node gPool1p22_pool22_part_0404
    gPool1p22_pool22_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0407 : BasePool := (.leaf ⟨((4445, 740, -1780), (-212,
    -4259, -2300), (-1916, 2188, -3875)),
    1, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0408 : BasePool := (.leaf ⟨((-187, 4616, 1460), (-4216,
    563,
    -2320), (-2380, -1360, 3995)), 1, 4,
    17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0409 : BasePool := (.node gPool1p22_pool22_part_0407
    gPool1p22_pool22_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0410 : BasePool := (.node gPool1p22_pool22_part_0406
    gPool1p22_pool22_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0411 : BasePool := (.node gPool1p22_pool22_part_0403
    gPool1p22_pool22_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0412 : BasePool := (.node gPool1p22_pool22_part_0396
    gPool1p22_pool22_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0413 : BasePool := (.leaf ⟨((-2275, -3796, -1972),
    (-1220,
    -1565, 4420),
    (-4100, 2572, -221)), 1, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0414 : BasePool := (.leaf ⟨((2845, 1180, -3740), (-1300,
    4643, 476), (3700,
    724, 3043)), 1, 6, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0415 : BasePool := (.node gPool1p22_pool22_part_0413
    gPool1p22_pool22_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0416 : BasePool := (.leaf ⟨((-1285, -4324, -1768), (4580,
    -805, -1360), (920,
    -2032, 4301)), 1, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0417 : BasePool := (.leaf ⟨((-1115, 4336, 1852), (-3920,
    205, -2840), (-2620, -2152,
    3461)), 1, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0418 : BasePool := (.node gPool1p22_pool22_part_0416
    gPool1p22_pool22_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0419 : BasePool := (.node gPool1p22_pool22_part_0415
    gPool1p22_pool22_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0420 : BasePool := (.leaf ⟨((205, 4816, -488), (-80,
    -485,
    -4820), (-4840,
    212, 59)), 1, 6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0421 : BasePool := (.leaf ⟨((-4435, -1816, -712), (-1720,
    4475, -700), (920, -388,
    -4741)), 1, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0422 : BasePool := (.node gPool1p22_pool22_part_0420
    gPool1p22_pool22_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0423 : BasePool := (.leaf ⟨((2845, -3188, 2284), (3260,
    3491, 812), (-2180, 1060,
    4195)), 1, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0424 : BasePool := (.leaf ⟨((-3491, -3188, -1060),
    (-3260,
    2845, 2180), (-812, 2284,
    -4195)), 2, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0425 : BasePool := (.node gPool1p22_pool22_part_0423
    gPool1p22_pool22_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0426 : BasePool := (.node gPool1p22_pool22_part_0422
    gPool1p22_pool22_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0427 : BasePool := (.node gPool1p22_pool22_part_0419
    gPool1p22_pool22_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0428 : BasePool := (.leaf ⟨((-3451, -2968, 1660), (-680,
    -1715,
    -4480), (3332, -3424, 805)), 2, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0429 : BasePool := (.leaf ⟨((1819, 2380, -3808), (308,
    -4165, -2456),
    (-4480, 680, -1715)), 2, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0430 : BasePool := (.node gPool1p22_pool22_part_0428
    gPool1p22_pool22_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0431 : BasePool := (.leaf ⟨((-2053, 3740, 2296), (2020,
    -1445, 4160),
    (3896, 2720, -947)), 2, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0432 : BasePool := (.leaf ⟨((773, -3400, 3364), (-4520,
    595,
    1640), (-1564,
    -3400, -3077)), 2, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0433 : BasePool := (.node gPool1p22_pool22_part_0431
    gPool1p22_pool22_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0434 : BasePool := (.node gPool1p22_pool22_part_0430
    gPool1p22_pool22_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0435 : BasePool := (.leaf ⟨((-2483, -4160, 56), (4000,
    -2405,
    -1300), (1144, -620, 4667)), 2, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0436 : BasePool := (.leaf ⟨((1669, -4520, -508), (3992,
    1715, -2144),
    (2180, 320, 4315)), 2, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0437 : BasePool := (.node gPool1p22_pool22_part_0435
    gPool1p22_pool22_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0438 : BasePool := (.leaf ⟨((3565, -80, -3280), (-1904,
    -3995, -1972),
    (-2672, 2740, -2971)), 2, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0439 : BasePool := (.leaf ⟨((-1115, -4580, -1120),
    (-1564,
    1445, -4352),
    (4448, -640, -1811)), 2, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0440 : BasePool := (.node gPool1p22_pool22_part_0438
    gPool1p22_pool22_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0441 : BasePool := (.node gPool1p22_pool22_part_0437
    gPool1p22_pool22_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0442 : BasePool := (.node gPool1p22_pool22_part_0434
    gPool1p22_pool22_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0443 : BasePool := (.node gPool1p22_pool22_part_0427
    gPool1p22_pool22_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0444 : BasePool := (.node gPool1p22_pool22_part_0412
    gPool1p22_pool22_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0445 : BasePool := (.leaf ⟨((-187,
    1460, -4616), (-2380, 3995, 1360), (4216, 2320, 563)), 2, 2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0446 : BasePool := (.leaf ⟨((3995, 2720,
    340), (2144, -3475, 2608), (1708, -2000, -4069)), 2, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0447 : BasePool := (.node gPool1p22_pool22_part_0445
    gPool1p22_pool22_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0448 : BasePool := (.leaf ⟨((4525, 1720,
    200), (-1496, 4165, -1972), (-872, 1780, 4421)), 2, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0449 : BasePool := (.leaf ⟨((3875, -220, -2900),
    (-2804, -1565, -3628), (-772, 4580, -1379)), 2, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0450 : BasePool := (.node gPool1p22_pool22_part_0448
    gPool1p22_pool22_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0451 : BasePool := (.node gPool1p22_pool22_part_0447
    gPool1p22_pool22_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0452 : BasePool := (.leaf ⟨((-667,
    -640, 4756), (2240, 4205, 880), (-4244, 2320, -283)), 2, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0453 : BasePool := (.leaf ⟨((581, 140,
    -4808), (692, -4795, -56), (-4760, -680, -595)), 2, 3, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0454 : BasePool := (.node gPool1p22_pool22_part_0452
    gPool1p22_pool22_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0455 : BasePool := (.leaf ⟨((1477, 4564,
    680), (364, -827, 4760), (4600, -1400, -595)), 2, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0456 : BasePool := (.leaf ⟨((-1507, 476, -4580),
    (-3476, 3043, 1460), (3020, 3740, -605)), 2, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0457 : BasePool := (.node gPool1p22_pool22_part_0455
    gPool1p22_pool22_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0458 : BasePool := (.node gPool1p22_pool22_part_0454
    gPool1p22_pool22_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0459 : BasePool := (.node gPool1p22_pool22_part_0451
    gPool1p22_pool22_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0460 : BasePool := (.leaf ⟨((-1075, -3400, 3280), (4168,
    901, 2300), (-2224, 3332, 2725)), 2, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0461 : BasePool := (.leaf ⟨((-173,
    -1736, 4520), (2264, -4027, -1460), (4280, 2060, 955)), 2, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0462 : BasePool := (.node gPool1p22_pool22_part_0460
    gPool1p22_pool22_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0463 : BasePool := (.leaf ⟨((-35,
    2980, -3820), (-4748, 739, 620), (964, 3748, 2915)), 2, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0464 : BasePool := (.leaf ⟨((-1915, -3880,
    -2180), (-1592, -1619, 4280), (-4156, 2408, -635)), 2, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0465 : BasePool := (.node gPool1p22_pool22_part_0463
    gPool1p22_pool22_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0466 : BasePool := (.node gPool1p22_pool22_part_0462
    gPool1p22_pool22_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0467 : BasePool := (.leaf ⟨((-4387, -1684, 1180), (1316,
    -163, 4660), (-1580, 4540, 605)), 2, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0468 : BasePool := (.leaf ⟨((2893,
    -224, -3880), (-3776, -1307, -2740), (-920, 4660, -955)), 2, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0469 : BasePool := (.node gPool1p22_pool22_part_0467
    gPool1p22_pool22_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0470 : BasePool := (.leaf ⟨((1019, 1208, -4580), (-520,
    4685, 1120), (4708, 256, 1115)), 2, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0471 : BasePool := (.leaf ⟨((-3077,
    3736, -220), (-136, 173, 4840), (3740, 3080, -5)), 2, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0472 : BasePool := (.node gPool1p22_pool22_part_0470
    gPool1p22_pool22_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0473 : BasePool := (.node gPool1p22_pool22_part_0469
    gPool1p22_pool22_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0474 : BasePool := (.node gPool1p22_pool22_part_0466
    gPool1p22_pool22_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0475 : BasePool := (.node gPool1p22_pool22_part_0459
    gPool1p22_pool22_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0476 : BasePool := (.leaf ⟨((-1925, 2536, -3652), (-1720,
    3245, 3160), (4100, 2552, -389)), 2, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0477 : BasePool := (.leaf ⟨((635, -4156, -2408), (-2180,
    1915, -3880), (4280, 1592, -1619)), 2, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0478 : BasePool := (.node gPool1p22_pool22_part_0476
    gPool1p22_pool22_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0479 : BasePool := (.leaf ⟨((3475, -32, -3376), (-800,
    4699,
    -868), (3280, 1180, 3365)), 2, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0480 : BasePool := (.leaf ⟨((1955, 4148, 1564), (4060,
    -989,
    -2452), (-1780, 2300, -3875)), 2, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0481 : BasePool := (.node gPool1p22_pool22_part_0479
    gPool1p22_pool22_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0482 : BasePool := (.node gPool1p22_pool22_part_0478
    gPool1p22_pool22_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0483 : BasePool := (.leaf ⟨((2405, 3476, 2368), (-620,
    -2405, 4160), (4160, -2368, -749)), 2, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0484 : BasePool := (.leaf ⟨((1955, 2180, -3860), (-2380,
    -3043, -2924), (-3740, 3076, -157)), 2, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0485 : BasePool := (.node gPool1p22_pool22_part_0483
    gPool1p22_pool22_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0486 : BasePool := (.leaf ⟨((635, 1148, -4664), (-2180,
    4261, 752), (4280, 2000, 1075)), 2, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0487 : BasePool := (.leaf ⟨((205, 2152, -4336), (-2840,
    -3461, -1852), (-3920, 2620, 1115)), 2, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0488 : BasePool := (.node gPool1p22_pool22_part_0486
    gPool1p22_pool22_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0489 : BasePool := (.node gPool1p22_pool22_part_0485
    gPool1p22_pool22_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0490 : BasePool := (.node gPool1p22_pool22_part_0482
    gPool1p22_pool22_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0491 : BasePool := (.leaf ⟨((-4435, -712, 1816), (920,
    -4741, 388), (1720, 700, 4475)), 2,
    6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0492 : BasePool := (.leaf ⟨((-485, -3188, -3616), (-1780,
    -3259, 3112), (-4480, 1640, -845)), 2, 6,
    12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0493 : BasePool := (.node gPool1p22_pool22_part_0491
    gPool1p22_pool22_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0494 : BasePool := (.leaf ⟨((2845, 1300, -3700), (3260,
    1757, 3124), (2180, -4324, 157)), 2, 6,
    15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0495 : BasePool := (.leaf ⟨((3995, 1580, -2240), (340,
    3643,
    3176), (2720, -2776, 2893)), 2, 6, 17,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0496 : BasePool := (.node gPool1p22_pool22_part_0494
    gPool1p22_pool22_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0497 : BasePool := (.node gPool1p22_pool22_part_0493
    gPool1p22_pool22_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0498 : BasePool := (.leaf ⟨((-763, -2984, 3740), (-1384,
    3763, 2720), (-4580, -640, -1445)),
    3, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0499 : BasePool := (.leaf ⟨((-2083, -4244, -1060),
    (-3644,
    2333, -2180), (2420, -140, -4195)), 3, 1,
    7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0500 : BasePool := (.node gPool1p22_pool22_part_0498
    gPool1p22_pool22_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0501 : BasePool := (.leaf ⟨((-2587, 4084, 320), (-884,
    -187,
    -4760), (-4000, -2600, 845)), 3, 1,
    9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0502 : BasePool := (.leaf ⟨((901, 68, -4760), (1340,
    4645,
    320), (4568, -1376, 845)), 3, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0503 : BasePool := (.node gPool1p22_pool22_part_0501
    gPool1p22_pool22_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0504 : BasePool := (.node gPool1p22_pool22_part_0500
    gPool1p22_pool22_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0505 : BasePool := (.node gPool1p22_pool22_part_0497
    gPool1p22_pool22_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0506 : BasePool := (.node gPool1p22_pool22_part_0490
    gPool1p22_pool22_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0507 : BasePool := (.node gPool1p22_pool22_part_0475
    gPool1p22_pool22_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0508 : BasePool := (.node gPool1p22_pool22_part_0444
    gPool1p22_pool22_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0509 : BasePool := (.node gPool1p22_pool22_part_0381
    gPool1p22_pool22_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p22_pool22_part_0510 : BasePool := (.node gPool1p22_pool22_part_0254
    gPool1p22_pool22_part_0509)

/-- Generated certificate root. -/
noncomputable def pool22 : BasePool := gPool1p22_pool22_part_0510

theorem pool22_ok : poolValid 17 19 dirs17 dirs19 pool22 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
