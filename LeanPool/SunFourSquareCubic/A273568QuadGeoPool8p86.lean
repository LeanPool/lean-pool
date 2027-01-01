/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p86 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool86` for the quad geo pool8p86 case. -/
noncomputable abbrev gPool8p86_pool86_part_0000 : BasePool := (.leaf ⟨((-9043, 3980, -1576), (1460,
    -595, -9880), (-4024, -9160, -43)), 1, 3, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0001 : BasePool := (.leaf ⟨((-2885, -20, 9580), (9404,
    -1915,
    2828), (1828, 9820, 571)), 1, 3, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0002 : BasePool := (.node gPool8p86_pool86_part_0000
    gPool8p86_pool86_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0003 : BasePool := (.leaf ⟨((-5387, -6920, 4816), (4360,
    2605,
    8620), (-7216, 6740, 1613)), 1, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0004 : BasePool := (.leaf ⟨((-2773, -6520, 7064), (7400,
    3245, 5900),
    (-6136, 6860, 3923)), 1, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0005 : BasePool := (.node gPool8p86_pool86_part_0003
    gPool8p86_pool86_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0006 : BasePool := (.node gPool8p86_pool86_part_0002
    gPool8p86_pool86_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0007 : BasePool := (.leaf ⟨((-6635, 496, -7472), (7120,
    -2675, -6500), (-2320, -9628, 1421)), 1, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0008 : BasePool := (.leaf ⟨((4085, 2264, -8848), (7720,
    -6035,
    2020), (-4880, -7652, -4211)), 1, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0009 : BasePool := (.node gPool8p86_pool86_part_0007
    gPool8p86_pool86_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0010 : BasePool := (.leaf ⟨((-3205, -6196, 7172), (580,
    -7685, -6380), (9460, -1628, 2821)), 1, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0011 : BasePool := (.leaf ⟨((-245, 2608, -9656), (6640,
    -7181, -2108), (-7480, -6460, -1555)), 1, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0012 : BasePool := (.node gPool8p86_pool86_part_0010
    gPool8p86_pool86_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0013 : BasePool := (.node gPool8p86_pool86_part_0009
    gPool8p86_pool86_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0014 : BasePool := (.node gPool8p86_pool86_part_0006
    gPool8p86_pool86_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0015 : BasePool := (.leaf ⟨((-2005,
    200, 9800), (6040, -7853, 1396), (7720, 6196, 1453)), 1, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0016 : BasePool := (.leaf ⟨((-5075, -2552,
    8236), (200, -9589, -2848), (8620, -1280, 4915)), 1, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0017 : BasePool := (.node gPool8p86_pool86_part_0015
    gPool8p86_pool86_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0018 : BasePool := (.leaf ⟨((-5645,
    -2864, -7748), (-80, -9365, 3520), (-8260, 2048, 5261)), 1, 6, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0019 : BasePool := (.leaf ⟨((7445, 608,
    6656), (-4960, 7181, 4892), (-4480, -6940, 5645)), 1, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0020 : BasePool := (.node gPool8p86_pool86_part_0018
    gPool8p86_pool86_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0021 : BasePool := (.node gPool8p86_pool86_part_0017
    gPool8p86_pool86_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0022 : BasePool := (.leaf ⟨((5845, -2312, -7784), (-1960,
    -9709, 1412), (-7880, 700, -6125)), 1, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0023 : BasePool := (.leaf ⟨((-4045, -6796, 6128), (1420,
    -7085, -6920), (9040, -1928, 3829)), 1, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0024 : BasePool := (.node gPool8p86_pool86_part_0022
    gPool8p86_pool86_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0025 : BasePool := (.leaf ⟨((8005, 4060, 4420), (5900,
    -3973, -7036), (-1100, 8236, -5573)), 1, 6, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0026 : BasePool := (.leaf ⟨((5125, -8396, 1828), (-5380,
    -4795, -6940), (6700, 2572, -6971)), 1, 6, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0027 : BasePool := (.node gPool8p86_pool86_part_0025
    gPool8p86_pool86_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0028 : BasePool := (.node gPool8p86_pool86_part_0024
    gPool8p86_pool86_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0029 : BasePool := (.node gPool8p86_pool86_part_0021
    gPool8p86_pool86_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0030 : BasePool := (.node gPool8p86_pool86_part_0014
    gPool8p86_pool86_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0031 : BasePool := (.leaf ⟨((-1555, -9220, 3560), (9020,
    -2797, -3304), (4040, 2696, 8747)),
    1, 6, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0032 : BasePool := (.leaf ⟨((5621, 5528, 6160), (280,
    7315,
    -6820), (-8272, 4004, 3955)), 2, 1, 6,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0033 : BasePool := (.node gPool8p86_pool86_part_0031
    gPool8p86_pool86_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0034 : BasePool := (.leaf ⟨((4717, -7844, 4040), (5156,
    -1267, -8480), (7160, 6080, 3445)), 2, 1, 9,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0035 : BasePool := (.leaf ⟨((3475, -200, 9380), (-1112,
    -9941, 200), (9316, -1112, -3475)), 2, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0036 : BasePool := (.node gPool8p86_pool86_part_0034
    gPool8p86_pool86_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0037 : BasePool := (.node gPool8p86_pool86_part_0033
    gPool8p86_pool86_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0038 : BasePool := (.leaf ⟨((-725, 5800, 8120), (8968,
    3949,
    -2020), (-4376, 7132, -5485)), 2, 1,
    18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0039 : BasePool := (.leaf ⟨((365, 9320, -3620), (9992,
    -469,
    -200), (-356, -3608, -9325)), 2, 1, 20,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0040 : BasePool := (.node gPool8p86_pool86_part_0038
    gPool8p86_pool86_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0041 : BasePool := (.leaf ⟨((-3973, -580, -9164), (8620,
    3205, -3940), (3164, -9460, -773)), 2, 2,
    2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0042 : BasePool := (.leaf ⟨((-6443, 7480, -1624), (-680,
    1555, 9860), (7624, 6460, -493)), 2, 2, 6,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0043 : BasePool := (.node gPool8p86_pool86_part_0041
    gPool8p86_pool86_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0044 : BasePool := (.node gPool8p86_pool86_part_0040
    gPool8p86_pool86_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0045 : BasePool := (.node gPool8p86_pool86_part_0037
    gPool8p86_pool86_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0046 : BasePool := (.leaf ⟨((-4757, -1760, 8624), (-8800,
    755, -4700), (176, -9820,
    -1907)), 2, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0047 : BasePool := (.leaf ⟨((-4235, -5120, -7480),
    (-3616,
    8525, -3788), (8312, 1100,
    -5459)), 2, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0048 : BasePool := (.node gPool8p86_pool86_part_0046
    gPool8p86_pool86_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0049 : BasePool := (.leaf ⟨((-6149, 7540, -2332), (-1732,
    1595, 9724), (7700,
    6380, 325)), 2, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0050 : BasePool := (.leaf ⟨((-2885, 8620, -4180), (-5764,
    1925, 7948), (7652, 4700,
    4411)), 2, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0051 : BasePool := (.node gPool8p86_pool86_part_0049
    gPool8p86_pool86_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0052 : BasePool := (.node gPool8p86_pool86_part_0048
    gPool8p86_pool86_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0053 : BasePool := (.leaf ⟨((7547, 2180, 6196), (1460,
    8645,
    -4820),
    (-6404, 4540, 6203)), 2, 2, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0054 : BasePool := (.leaf ⟨((2059, 5800, -7888), (-5288,
    -6125, -5884),
    (-8240, 5380, 1805)), 2, 2, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0055 : BasePool := (.node gPool8p86_pool86_part_0053
    gPool8p86_pool86_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0056 : BasePool := (.leaf ⟨((-5165, -5720, 6380), (-8536,
    4085,
    -3248), (-748, -7120, -6989)), 2, 2, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0057 : BasePool := (.leaf ⟨((965, -5380, 8380), (4684,
    7675,
    4388),
    (-8788, 3500, 3259)), 2, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0058 : BasePool := (.node gPool8p86_pool86_part_0056
    gPool8p86_pool86_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0059 : BasePool := (.node gPool8p86_pool86_part_0055
    gPool8p86_pool86_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0060 : BasePool := (.node gPool8p86_pool86_part_0052
    gPool8p86_pool86_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0061 : BasePool := (.node gPool8p86_pool86_part_0045
    gPool8p86_pool86_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0062 : BasePool := (.node gPool8p86_pool86_part_0030
    gPool8p86_pool86_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0063 : BasePool := (.leaf ⟨((7163,
    980, 6916), (-4060, 8645, 2980), (-5684, -4940, 6587)), 2, 3, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0064 : BasePool := (.leaf ⟨((6293, 3440,
    6976), (2320, -9395, 2540), (7424, 20, -6707)), 2, 3, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0065 : BasePool := (.node gPool8p86_pool86_part_0063
    gPool8p86_pool86_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0066 : BasePool := (.leaf ⟨((5125, 5380,
    -6700), (8396, -4795, 2572), (-1828, -6940, -6971)), 2, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0067 : BasePool := (.leaf ⟨((8491, -4760,
    2312), (-2312, 595, 9716), (-4760, -8780, -595)), 2, 3, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0068 : BasePool := (.node gPool8p86_pool86_part_0066
    gPool8p86_pool86_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0069 : BasePool := (.node gPool8p86_pool86_part_0065
    gPool8p86_pool86_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0070 : BasePool := (.leaf ⟨((-7853, 6040, -1396), (200,
    -2005, -9800), (-6196, -7720, 1453)), 2, 3, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0071 : BasePool := (.leaf ⟨((7085, 5288, 4684), (4280,
    -8491, 3112), (5620, -200, -8275)), 2, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0072 : BasePool := (.node gPool8p86_pool86_part_0070
    gPool8p86_pool86_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0073 : BasePool := (.leaf ⟨((245, 2000, -9800), (-5840,
    7987, 1484), (8120, 5684, 1363)), 2, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0074 : BasePool := (.leaf ⟨((-3205,
    -3940, 8620), (9460, -773, 3164), (-580, 9164, 3973)), 2, 6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0075 : BasePool := (.node gPool8p86_pool86_part_0073
    gPool8p86_pool86_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0076 : BasePool := (.node gPool8p86_pool86_part_0072
    gPool8p86_pool86_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0077 : BasePool := (.node gPool8p86_pool86_part_0069
    gPool8p86_pool86_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0078 : BasePool := (.leaf ⟨((4885, 3424, -8032), (-2080,
    9395, 2740), (8480, 332, 5299)), 2, 6, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0079 : BasePool := (.leaf ⟨((4045, -6560, 6380), (-1760,
    -7403, -6496), (8980, 1504, -4147)), 2, 6, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0080 : BasePool := (.node gPool8p86_pool86_part_0078
    gPool8p86_pool86_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0081 : BasePool := (.leaf ⟨((-365, -4388, 8984), (-7580,
    -5741, -3112), (6520, -6920, -3115)), 2, 6, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0082 : BasePool := (.leaf ⟨((395, 9176, -3968), (-8680,
    2285, 4420), (4960, 3268, 8051)), 2, 6, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0083 : BasePool := (.node gPool8p86_pool86_part_0081
    gPool8p86_pool86_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0084 : BasePool := (.node gPool8p86_pool86_part_0080
    gPool8p86_pool86_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0085 : BasePool := (.leaf ⟨((-2285, -8680, 4420), (568,
    -4651, -8840), (9724, -1768, 1555)), 3, 1, 11,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0086 : BasePool := (.leaf ⟨((-4843, -7424, 4640), (-2176,
    6157, 7580), (-8480, 2660, -4595)), 3, 1, 12,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0087 : BasePool := (.node gPool8p86_pool86_part_0085
    gPool8p86_pool86_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0088 : BasePool := (.leaf ⟨((-4883, 2456, 8380), (8456,
    -1067, 5240), (2180, 9640, -1555)), 3, 1,
    13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0089 : BasePool := (.leaf ⟨((8819, 892, 4640), (2180,
    -9485,
    -2320), (4192, 3056, -8555)), 3, 1, 15,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0090 : BasePool := (.node gPool8p86_pool86_part_0088
    gPool8p86_pool86_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0091 : BasePool := (.node gPool8p86_pool86_part_0087
    gPool8p86_pool86_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0092 : BasePool := (.node gPool8p86_pool86_part_0084
    gPool8p86_pool86_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0093 : BasePool := (.node gPool8p86_pool86_part_0077
    gPool8p86_pool86_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0094 : BasePool := (.leaf ⟨((-1861, -8660, 4652), (-452,
    4805, 8764), (-9820,
    1420, -1285)), 3, 2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0095 : BasePool := (.leaf ⟨((4147, 1940, 8896), (6380,
    6355,
    -4360), (-6496, 7480,
    1397)), 3, 2, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0096 : BasePool := (.node gPool8p86_pool86_part_0094
    gPool8p86_pool86_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0097 : BasePool := (.leaf ⟨((-3245, 8180, -4760), (-8756,
    -685, 4792), (3592, 5720,
    7381)), 3, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0098 : BasePool := (.leaf ⟨((-725, 1880, -9800), (3016,
    -9325, -2012), (-9512, -3100,
    109)), 3, 2, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0099 : BasePool := (.node gPool8p86_pool86_part_0097
    gPool8p86_pool86_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0100 : BasePool := (.node gPool8p86_pool86_part_0096
    gPool8p86_pool86_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0101 : BasePool := (.leaf ⟨((-6955, -680, 7160), (56,
    -9965,
    -892), (7192,
    -580, 6931)), 3, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0102 : BasePool := (.leaf ⟨((-1363, -9800, 1484), (8120,
    -245, 5840), (-5684, 2000,
    7987)), 3, 3, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0103 : BasePool := (.node gPool8p86_pool86_part_0101
    gPool8p86_pool86_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0104 : BasePool := (.leaf ⟨((-109, 3100, 9512), (2012,
    9325,
    -3016), (-9800, 1880,
    -725)), 3, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0105 : BasePool := (.leaf ⟨((-8077, -1280, -5764),
    (-1760,
    9845, 280), (5636, 1240, -8173)),
    3, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0106 : BasePool := (.node gPool8p86_pool86_part_0104
    gPool8p86_pool86_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0107 : BasePool := (.node gPool8p86_pool86_part_0103
    gPool8p86_pool86_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0108 : BasePool := (.node gPool8p86_pool86_part_0100
    gPool8p86_pool86_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0109 : BasePool := (.leaf ⟨((-3661, -8180, 4448), (7052,
    685, 7064), (-6080,
    5720, 5515)), 3, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0110 : BasePool := (.leaf ⟨((-8459, 3440, -4088), (3088,
    9395, 1516), (4360, 20,
    -9005)), 3, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0111 : BasePool := (.node gPool8p86_pool86_part_0109
    gPool8p86_pool86_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0112 : BasePool := (.leaf ⟨((4525, -2380, -8600), (4276,
    -7885, 4432), (-7832,
    -5680, -2549)), 3, 3, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0113 : BasePool := (.leaf ⟨((5125, -8380, 1900), (2036,
    -965, -9748), (8348, 5380,
    1211)), 3, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0114 : BasePool := (.node gPool8p86_pool86_part_0112
    gPool8p86_pool86_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0115 : BasePool := (.node gPool8p86_pool86_part_0111
    gPool8p86_pool86_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0116 : BasePool := (.leaf ⟨((9901, -1420, 232), (332,
    685,
    -9976), (1400,
    9880, 725)), 3, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0117 : BasePool := (.leaf ⟨((-2885, -8620, 4180), (5764,
    1925, 7948), (-7652, 4700,
    4411)), 3, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0118 : BasePool := (.node gPool8p86_pool86_part_0116
    gPool8p86_pool86_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0119 : BasePool := (.leaf ⟨((5837, 400, -8116), (-6640,
    5995, -4480), (4684, 8000,
    3763)), 3, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0120 : BasePool := (.leaf ⟨((2387, 3700, 8984), (9460,
    -2995, -1280), (2216, 8800,
    -4213)), 3, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0121 : BasePool := (.node gPool8p86_pool86_part_0119
    gPool8p86_pool86_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0122 : BasePool := (.node gPool8p86_pool86_part_0118
    gPool8p86_pool86_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0123 : BasePool := (.node gPool8p86_pool86_part_0115
    gPool8p86_pool86_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0124 : BasePool := (.node gPool8p86_pool86_part_0108
    gPool8p86_pool86_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0125 : BasePool := (.node gPool8p86_pool86_part_0093
    gPool8p86_pool86_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0126 : BasePool := (.node gPool8p86_pool86_part_0062
    gPool8p86_pool86_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0127 : BasePool := (.leaf ⟨((5075, -7880,
    3500), (-8584, -4235, 2912), (-812, -4480, -8909)), 3, 3, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0128 : BasePool := (.leaf ⟨((-325, -6380,
    7700), (-484, -7685, -6388), (9988, -580, -59)), 3, 3, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0129 : BasePool := (.node gPool8p86_pool86_part_0127
    gPool8p86_pool86_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0130 : BasePool := (.leaf ⟨((9205, 2384,
    3112), (-2320, 9715, -580), (-3160, -188, 9491)), 3, 5, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0131 : BasePool := (.leaf ⟨((3115, -9496, 472),
    (-6920, -2605, -6740), (6520, 1772, -7379)), 3, 5, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0132 : BasePool := (.node gPool8p86_pool86_part_0130
    gPool8p86_pool86_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0133 : BasePool := (.node gPool8p86_pool86_part_0129
    gPool8p86_pool86_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0134 : BasePool := (.leaf ⟨((6835,
    5228, 5104), (-620, 7379, -6728), (-7280, 4280, 5365)), 3, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0135 : BasePool := (.leaf ⟨((-1285, -4652,
    -8764), (-9820, 1861, 452), (1420, 8660, -4805)), 3, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0136 : BasePool := (.node gPool8p86_pool86_part_0134
    gPool8p86_pool86_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0137 : BasePool := (.leaf ⟨((1595, 580,
    9860), (-7540, 6523, 836), (-6380, -7564, 1477)), 3, 6, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0138 : BasePool := (.leaf ⟨((365, 8488, -5284),
    (-6280, 4309, 6488), (7780, 3080, 5485)), 3, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0139 : BasePool := (.node gPool8p86_pool86_part_0137
    gPool8p86_pool86_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0140 : BasePool := (.node gPool8p86_pool86_part_0136
    gPool8p86_pool86_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0141 : BasePool := (.node gPool8p86_pool86_part_0133
    gPool8p86_pool86_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0142 : BasePool := (.leaf ⟨((-2197, 5104, 8320), (9104,
    4147, -140), (-3520, 7540, -5555)), 4, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0143 : BasePool := (.leaf ⟨((-595, -1460, 9880), (9908,
    -1331, 400), (1256, 9808, 1525)), 4, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0144 : BasePool := (.node gPool8p86_pool86_part_0142
    gPool8p86_pool86_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0145 : BasePool := (.leaf ⟨((-6733, -944, -7340), (3056,
    8683, -3920), (6740, -4880, -5555)), 4, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0146 : BasePool := (.leaf ⟨((-2603, 3896, 8840), (9304,
    -1453, 3380), (2600, 9100, -3245)), 4, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0147 : BasePool := (.node gPool8p86_pool86_part_0145
    gPool8p86_pool86_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0148 : BasePool := (.node gPool8p86_pool86_part_0144
    gPool8p86_pool86_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0149 : BasePool := (.leaf ⟨((-5075, 620, 8600), (8236,
    -2605, 5048), (2552, 9640, 811)), 4, 2, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0150 : BasePool := (.leaf ⟨((2675, 5380, -8000), (-1796,
    8435, 5072), (9472, 80, 3221)), 4, 2, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0151 : BasePool := (.node gPool8p86_pool86_part_0149
    gPool8p86_pool86_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0152 : BasePool := (.leaf ⟨((-6061, 7540, -2552), (7948,
    5555, -2464), (-440, -3520, -9355)), 4, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0153 : BasePool := (.leaf ⟨((235, 1280, 9920), (-8704,
    4915,
    -428), (-4928, -8620, 1229)), 4, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0154 : BasePool := (.node gPool8p86_pool86_part_0152
    gPool8p86_pool86_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0155 : BasePool := (.node gPool8p86_pool86_part_0151
    gPool8p86_pool86_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0156 : BasePool := (.node gPool8p86_pool86_part_0148
    gPool8p86_pool86_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0157 : BasePool := (.node gPool8p86_pool86_part_0141
    gPool8p86_pool86_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0158 : BasePool := (.leaf ⟨((9101, -3440, 2332), (-2768,
    -9205, -2776), (3100, 1880,
    -9325)), 4, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0159 : BasePool := (.leaf ⟨((7987, 2000, 5684), (-5840,
    245,
    8120), (1484, -9800, 1363)),
    4, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0160 : BasePool := (.node gPool8p86_pool86_part_0158
    gPool8p86_pool86_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0161 : BasePool := (.leaf ⟨((-7685, -3364, -5452), (4820,
    -8645, -1460), (-4220, -3748,
    8261)), 4, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0162 : BasePool := (.leaf ⟨((-4165, -1844, 8908), (1180,
    9605, 2540), (-9020, 2108, -3781)),
    4, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0163 : BasePool := (.node gPool8p86_pool86_part_0161
    gPool8p86_pool86_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0164 : BasePool := (.node gPool8p86_pool86_part_0160
    gPool8p86_pool86_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0165 : BasePool := (.leaf ⟨((-8435, 4256, -3292), (-4480,
    -2165, 8680), (2980,
    8792, 3731)), 4, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0166 : BasePool := (.leaf ⟨((1165, -3004, -9472), (5180,
    -7955, 3160), (-8480,
    -5272, 629)), 4, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0167 : BasePool := (.node gPool8p86_pool86_part_0165
    gPool8p86_pool86_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0168 : BasePool := (.leaf ⟨((8845, -3364, 3248), (-2780,
    1805, 9440), (-3760,
    -9248, 661)), 4, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0169 : BasePool := (.leaf ⟨((4915, -6196, 6128), (-7220,
    -6835, -1120), (4880,
    -3872, -7829)), 4, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0170 : BasePool := (.node gPool8p86_pool86_part_0168
    gPool8p86_pool86_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0171 : BasePool := (.node gPool8p86_pool86_part_0167
    gPool8p86_pool86_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0172 : BasePool := (.node gPool8p86_pool86_part_0164
    gPool8p86_pool86_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0173 : BasePool := (.leaf ⟨((2125, 1676, 9632), (-5620,
    8275, -200), (-8000, -5368, 2699)), 4, 6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0174 : BasePool := (.leaf ⟨((5845, 2312, 7784), (1960,
    -9709,
    1412), (7880, 700, -6125)), 4, 6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0175 : BasePool := (.node gPool8p86_pool86_part_0173
    gPool8p86_pool86_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0176 : BasePool := (.leaf ⟨((2005, 5720, -7960), (-200,
    8147,
    5804), (9800, -1004, 1747)), 4, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0177 : BasePool := (.leaf ⟨((6395, -2204, 7372), (-7220,
    1595, 6740),
    (-2660, -9628, -571)), 4, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0178 : BasePool := (.node gPool8p86_pool86_part_0176
    gPool8p86_pool86_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0179 : BasePool := (.node gPool8p86_pool86_part_0175
    gPool8p86_pool86_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0180 : BasePool := (.leaf ⟨((-2605, -1772, 9496), (-6740,
    7379, -472), (-6920, -6520, -3115)), 4, 6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0181 : BasePool := (.leaf ⟨((5125, -8572, 596), (-6700,
    -4421, -5972), (5380, 2660, -8005)), 4, 6, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0182 : BasePool := (.node gPool8p86_pool86_part_0180
    gPool8p86_pool86_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0183 : BasePool := (.leaf ⟨((-7795, 2752, -5636),
    (-1760, -9589, -2248), (-6020, -760, 7955)), 4, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0184 : BasePool := (.leaf ⟨((-9005, 20, -4360),
    (-3500, 5933, 7256), (2600, 8056, -5333)), 4, 6, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0185 : BasePool := (.node gPool8p86_pool86_part_0183
    gPool8p86_pool86_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0186 : BasePool := (.node gPool8p86_pool86_part_0182
    gPool8p86_pool86_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0187 : BasePool := (.node gPool8p86_pool86_part_0179
    gPool8p86_pool86_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0188 : BasePool := (.node gPool8p86_pool86_part_0172
    gPool8p86_pool86_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0189 : BasePool := (.node gPool8p86_pool86_part_0157
    gPool8p86_pool86_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0190 : BasePool := (.leaf ⟨((-2765, -8848, 3764), (-3920,
    -2539, -8848), (8780, -3920, -2765)), 4, 6, 21,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0191 : BasePool := (.leaf ⟨((595, -4168, -9076), (9160,
    3851, -1168), (3980, -8240, 4045)), 4, 6, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0192 : BasePool := (.node gPool8p86_pool86_part_0190
    gPool8p86_pool86_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0193 : BasePool := (.leaf ⟨((-3445, -6080, -7160), (8480,
    1267, -5156), (4040, -7844, 4717)), 4, 6, 24,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0194 : BasePool := (.leaf ⟨((-8855, 3910, 2530), (3910,
    3289, 8602), (2530, 8602, -4439)), 1, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0195 : BasePool := (.node gPool8p86_pool86_part_0193
    gPool8p86_pool86_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0196 : BasePool := (.node gPool8p86_pool86_part_0192
    gPool8p86_pool86_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0197 : BasePool := (.leaf ⟨((5995, 400, 8000), (-400,
    9995,
    -200), (-8000, -200, 6005)), 2, 0, 10,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0198 : BasePool := (.leaf ⟨((-7403, 6496, -1760), (1504,
    4147, 8980), (6560, 6380, -4045)), 1, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0199 : BasePool := (.node gPool8p86_pool86_part_0197
    gPool8p86_pool86_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0200 : BasePool := (.leaf ⟨((-773, 3940, -9164), (-9460,
    -3205, -580), (-3164, 8620, 3973)), 1, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0201 : BasePool := (.leaf ⟨((-2765, -8780, -3920),
    (-3764,
    -2765, 8848), (-8848, 3920, -2539)), 1, 2, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0202 : BasePool := (.node gPool8p86_pool86_part_0200
    gPool8p86_pool86_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0203 : BasePool := (.node gPool8p86_pool86_part_0199
    gPool8p86_pool86_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0204 : BasePool := (.node gPool8p86_pool86_part_0196
    gPool8p86_pool86_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0205 : BasePool := (.leaf ⟨((-5555, -4880, -6740),
    (-8144,
    1525, 5608), (-1708, 8600,
    -4819)), 1, 2, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0206 : BasePool := (.leaf ⟨((595, -4940, 8680), (8780,
    4403,
    1904), (-4760, 7504, 4597)),
    1, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0207 : BasePool := (.node gPool8p86_pool86_part_0205
    gPool8p86_pool86_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0208 : BasePool := (.leaf ⟨((-1067, -8456, 5240), (-2456,
    -4883, -8380), (9640, -2180,
    -1555)), 2, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0209 : BasePool := (.leaf ⟨((8435, 80, 5380), (5072,
    3221,
    -8000), (-1796, 9472, 2675)),
    2, 1, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0210 : BasePool := (.node gPool8p86_pool86_part_0208
    gPool8p86_pool86_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0211 : BasePool := (.node gPool8p86_pool86_part_0207
    gPool8p86_pool86_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0212 : BasePool := (.leaf ⟨((629, -8128, 5800), (6560,
    -4045, -6380), (7528, 4204,
    5075)), 2, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0213 : BasePool := (.leaf ⟨((-6349, -5332, -5600), (2900,
    5075, -8120), (7168, -6776,
    -1675)), 2, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0214 : BasePool := (.node gPool8p86_pool86_part_0212
    gPool8p86_pool86_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0215 : BasePool := (.leaf ⟨((403, -8996, -4360), (4004,
    -3853, 8320), (-9160,
    -2080, 3445)), 2, 1, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0216 : BasePool := (.leaf ⟨((-8845, -4060, 2320), (-4388,
    5491, -7120), (1616,
    -7312, -6635)), 2, 1, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0217 : BasePool := (.node gPool8p86_pool86_part_0215
    gPool8p86_pool86_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0218 : BasePool := (.node gPool8p86_pool86_part_0214
    gPool8p86_pool86_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0219 : BasePool := (.node gPool8p86_pool86_part_0211
    gPool8p86_pool86_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0220 : BasePool := (.node gPool8p86_pool86_part_0204
    gPool8p86_pool86_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0221 : BasePool := (.leaf ⟨((-7381, 5720, 3592),
    (4792, 685, 8756), (4760, 8180, -3245)), 2, 2, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0222 : BasePool := (.leaf ⟨((6379, 4480, 6272), (6272,
    1715, -7604), (-4480, 8780, -1715)), 2, 2, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0223 : BasePool := (.node gPool8p86_pool86_part_0221
    gPool8p86_pool86_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0224 : BasePool := (.leaf ⟨((-5965, -3520, -7220),
    (-2176, 9365, -2768), (7732, -80, -6349)), 2, 2, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0225 : BasePool := (.leaf ⟨((8315, -2780, 4820), (2092,
    -6469, -7340), (5156, 7108, -4795)), 3, 1, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0226 : BasePool := (.node gPool8p86_pool86_part_0224
    gPool8p86_pool86_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0227 : BasePool := (.node gPool8p86_pool86_part_0223
    gPool8p86_pool86_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0228 : BasePool := (.leaf ⟨((4883, -8456,
    -2180), (-2456, 1067, -9640), (8380, 5240, -1555)), 4, 1, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0229 : BasePool := (.leaf ⟨((8845, -4540,
    -1120), (4292, 6931, 5800), (-1856, -5608, 8075)), 4, 1, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0230 : BasePool := (.node gPool8p86_pool86_part_0228
    gPool8p86_pool86_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0231 : BasePool := (.leaf ⟨((2059,
    4880, -8488), (-7888, 5965, 1516), (5800, 6380, 5075)), 4, 2, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0232 : BasePool := (.leaf ⟨((-2605, -6740,
    -6920), (8620, 1613, -4816), (4360, -7216, 5387)), 4, 5, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0233 : BasePool := (.node gPool8p86_pool86_part_0231
    gPool8p86_pool86_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0234 : BasePool := (.node gPool8p86_pool86_part_0230
    gPool8p86_pool86_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0235 : BasePool := (.node gPool8p86_pool86_part_0227
    gPool8p86_pool86_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0236 : BasePool := (.leaf ⟨((-6635, -496, 7472), (-7120,
    -2675, -6500), (2320, -9628, 1421)), 4, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0237 : BasePool := (.leaf ⟨((4165, -8780, 2380), (-8932,
    -3451, 2900), (-1724, -3332, -9275)), 1, 1, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0238 : BasePool := (.node gPool8p86_pool86_part_0236
    gPool8p86_pool86_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0239 : BasePool := (.leaf ⟨((-9211, 1100, -3748), (1252,
    9925, -164), (3700, -620, -9275)), 1, 2, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0240 : BasePool := (.leaf ⟨((-6989, 2048, -6860), (4640,
    -6005, -6520), (-5452, -7736, 3245)), 3, 1, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0241 : BasePool := (.node gPool8p86_pool86_part_0239
    gPool8p86_pool86_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0242 : BasePool := (.node gPool8p86_pool86_part_0238
    gPool8p86_pool86_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0243 : BasePool := (.leaf ⟨((5675, -1400, 8120), (-3752,
    8339, 4060), (-7336, -5348, 4205)), 3, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0244 : BasePool := (.leaf ⟨((-755, 1520, -9860), (-5104,
    -8555, -928), (-8572, 4960, 1421)), 3, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0245 : BasePool := (.node gPool8p86_pool86_part_0243
    gPool8p86_pool86_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0246 : BasePool := (.leaf ⟨((2363, -9716, 340), (9316,
    2363,
    2780), (-2780, -340, 9605)), 4, 1, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0247 : BasePool := (.leaf ⟨((-4235, 5120, -7480), (8992,
    1331, -4180), (-1144, -8492, -5165)), 4, 1, 24,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0248 : BasePool := (.node gPool8p86_pool86_part_0246
    gPool8p86_pool86_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0249 : BasePool := (.node gPool8p86_pool86_part_0245
    gPool8p86_pool86_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0250 : BasePool := (.node gPool8p86_pool86_part_0242
    gPool8p86_pool86_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0251 : BasePool := (.node gPool8p86_pool86_part_0235
    gPool8p86_pool86_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0252 : BasePool := (.node gPool8p86_pool86_part_0220
    gPool8p86_pool86_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0253 : BasePool := (.node gPool8p86_pool86_part_0189
    gPool8p86_pool86_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0254 : BasePool := (.node gPool8p86_pool86_part_0126
    gPool8p86_pool86_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0255 : BasePool := (.leaf ⟨((-2995, 2320, -9260),
    (8336, 5365, -1352), (4652, -8120, -3539)), 4, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0256 : BasePool := (.leaf ⟨((-9605, 2108, 1844),
    (-2540, -3781, -8908), (-1180, -9020, 4165)), 4, 5, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0257 : BasePool := (.node gPool8p86_pool86_part_0255
    gPool8p86_pool86_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0258 : BasePool := (.leaf ⟨((7445, -1280,
    6560), (4480, 8243, -3476), (-4960, 5524, 6707)), 3, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0259 : BasePool := (.leaf ⟨((-8203, 4696, 3280),
    (4904, 2797, 8260), (2960, 8380, -4595)), 4, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0260 : BasePool := (.node gPool8p86_pool86_part_0258
    gPool8p86_pool86_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0261 : BasePool := (.node gPool8p86_pool86_part_0257
    gPool8p86_pool86_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0262 : BasePool := (.leaf ⟨((7675, 6356,
    -892), (-3620, 5435, 7580), (5300, -5492, 6469)), 4, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0263 : BasePool := (.leaf ⟨((8005, 4060, 4420),
    (2660, 4205, -8680), (-5380, 8120, 2285)), 1, 0, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0264 : BasePool := (.node gPool8p86_pool86_part_0262
    gPool8p86_pool86_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0265 : BasePool := (.leaf ⟨((725, 1400, 9880),
    (-8120, -5675, 1400), (5800, -8120, 725)), 2, 0, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0266 : BasePool := (.leaf ⟨((-729, -2430, 9678), (90,
    -9705, -2430), (9978, -90, 729)), 0, 2, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0267 : BasePool := (.node gPool8p86_pool86_part_0265
    gPool8p86_pool86_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0268 : BasePool := (.node gPool8p86_pool86_part_0264
    gPool8p86_pool86_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0269 : BasePool := (.node gPool8p86_pool86_part_0261
    gPool8p86_pool86_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0270 : BasePool := (.leaf ⟨((-2285,
    -4292, -8744), (-5380, -6931, 4808), (-8120, 5800, -725)), 1, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0271 : BasePool := (.leaf ⟨((5125, 8380,
    -1900), (-2036, -965, -9748), (-8348, 5380, 1211)), 2, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0272 : BasePool := (.node gPool8p86_pool86_part_0270
    gPool8p86_pool86_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0273 : BasePool := (.leaf ⟨((-2675,
    928, 9596), (-8000, -5771, -1672), (5380, -8120, 2285)), 2, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0274 : BasePool := (.leaf ⟨((-1595, 7540,
    6380), (9820, 517, 1844), (1060, 6556, -7483)), 2, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0275 : BasePool := (.node gPool8p86_pool86_part_0273
    gPool8p86_pool86_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0276 : BasePool := (.node gPool8p86_pool86_part_0272
    gPool8p86_pool86_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0277 : BasePool := (.leaf ⟨((-725,
    3016, 9512), (1880, -9325, 3100), (9800, 2012, 109)), 2, 6, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0278 : BasePool := (.leaf ⟨((-3445, 8480,
    -4040), (-6080, 1267, 7844), (7160, 5156, 4717)), 2, 6, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0279 : BasePool := (.node gPool8p86_pool86_part_0277
    gPool8p86_pool86_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0280 : BasePool := (.leaf ⟨((-5075, 200,
    8620), (7192, -5419, 4360), (4756, 8408, 2605)), 3, 1, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0281 : BasePool := (.leaf ⟨((-8315, -1420, 5380),
    (668, 9349, 3500), (-5524, 3268, -7675)), 3, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0282 : BasePool := (.node gPool8p86_pool86_part_0280
    gPool8p86_pool86_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0283 : BasePool := (.node gPool8p86_pool86_part_0279
    gPool8p86_pool86_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0284 : BasePool := (.node gPool8p86_pool86_part_0276
    gPool8p86_pool86_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0285 : BasePool := (.node gPool8p86_pool86_part_0269
    gPool8p86_pool86_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0286 : BasePool := (.leaf ⟨((-7675, -5300, 3620), (-892,
    6469, 7580), (-6356, 5492, -5435)), 3, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0287 : BasePool := (.leaf ⟨((5365, -3016, 7888), (-7480,
    -6035, 2780), (3920, -7388, -5491)), 3, 6, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0288 : BasePool := (.node gPool8p86_pool86_part_0286
    gPool8p86_pool86_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0289 : BasePool := (.leaf ⟨((-5387, 6920, -4816), (-4360,
    2605, 8620), (7216, 6740, 1613)), 4, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0290 : BasePool := (.leaf ⟨((235, -8704, 4928), (1280,
    4915,
    8620), (-9920, 428, 1229)), 4, 5, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0291 : BasePool := (.node gPool8p86_pool86_part_0289
    gPool8p86_pool86_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0292 : BasePool := (.node gPool8p86_pool86_part_0288
    gPool8p86_pool86_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0293 : BasePool := (.leaf ⟨((-2285, 4292, 8744), (5380,
    -6931, 4808), (8120, 5800, -725)), 4, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0294 : BasePool := (.leaf ⟨((-2675, -8000, 5380), (-928,
    5771, 8120), (-9596, 1672, -2285)), 1, 1, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0295 : BasePool := (.node gPool8p86_pool86_part_0293
    gPool8p86_pool86_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0296 : BasePool := (.leaf ⟨((9275, -3700, 620), (-892,
    -3781, -9220), (3644, 8492, -3835)), 1, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0297 : BasePool := (.leaf ⟨((-7955, -4484, -4088), (4220,
    755, -9040), (4360, -8912, 1291)), 1, 6, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0298 : BasePool := (.node gPool8p86_pool86_part_0296
    gPool8p86_pool86_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0299 : BasePool := (.node gPool8p86_pool86_part_0295
    gPool8p86_pool86_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0300 : BasePool := (.node gPool8p86_pool86_part_0292
    gPool8p86_pool86_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0301 : BasePool := (.leaf ⟨((-4235, 8992, 1144), (5120,
    1331, 8492), (7480, 4180, -5165)),
    1, 6, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0302 : BasePool := (.leaf ⟨((2125, 3028, 9296), (-6700,
    7379, -872), (-7120, -6040, 3595)), 2, 6,
    3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0303 : BasePool := (.node gPool8p86_pool86_part_0301
    gPool8p86_pool86_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0304 : BasePool := (.leaf ⟨((-661, -3248, 9440), (-3760,
    8845, 2780), (-9248, -3364, -1805)), 3,
    1, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0305 : BasePool := (.leaf ⟨((-1595, 7540, 6380), (-6740,
    -5555, 4880), (7220, -3520, 5965)), 2, 0, 14,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0306 : BasePool := (.node gPool8p86_pool86_part_0304
    gPool8p86_pool86_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0307 : BasePool := (.node gPool8p86_pool86_part_0303
    gPool8p86_pool86_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0308 : BasePool := (.leaf ⟨((8635, -4364, 2548), (-2780,
    -8315, -4820), (4220, 3452,
    -8389)), 1, 5, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0309 : BasePool := (.leaf ⟨((-3115, 4088, -8584), (-8680,
    -4909, 812), (-3880, 7700,
    5075)), 1, 6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0310 : BasePool := (.node gPool8p86_pool86_part_0308
    gPool8p86_pool86_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0311 : BasePool := (.leaf ⟨((-2675, 9472, -1796), (-8000,
    -3221, -5072), (-5380,
    80, 8435)), 1, 6, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0312 : BasePool := (.leaf ⟨((8645, 2324, -4468), (-2980,
    -4795, -8260), (-4060, 8468,
    -3451)), 1, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0313 : BasePool := (.node gPool8p86_pool86_part_0311
    gPool8p86_pool86_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0314 : BasePool := (.node gPool8p86_pool86_part_0310
    gPool8p86_pool86_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0315 : BasePool := (.node gPool8p86_pool86_part_0307
    gPool8p86_pool86_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0316 : BasePool := (.node gPool8p86_pool86_part_0300
    gPool8p86_pool86_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0317 : BasePool := (.node gPool8p86_pool86_part_0285
    gPool8p86_pool86_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0318 : BasePool := (.leaf ⟨((8725, -3248, 3664),
    (400, -6989, -7148), (4880, 6380, -5965)), 1, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0319 : BasePool := (.leaf ⟨((-3255, -9450, 450), (-5310,
    1431, -8358), (7830, -2958, -5481)), 0, 6, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0320 : BasePool := (.node gPool8p86_pool86_part_0318
    gPool8p86_pool86_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0321 : BasePool := (.leaf ⟨((1165, -6944, 7108),
    (9920, 395, -1240), (580, 7192, 6931)), 1, 5, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0322 : BasePool := (.leaf ⟨((-9005, -20, 4360), (3500,
    5933, 7256), (-2600, 8056, -5333)), 1, 6, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0323 : BasePool := (.node gPool8p86_pool86_part_0321
    gPool8p86_pool86_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0324 : BasePool := (.node gPool8p86_pool86_part_0320
    gPool8p86_pool86_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0325 : BasePool := (.leaf ⟨((-4805, -6332,
    6076), (6740, -7099, -2068), (5620, 3100, 7675)), 1, 6, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0326 : BasePool := (.leaf ⟨((-2675, -928, -9596),
    (8000, -5771, -1672), (-5380, -8120, 2285)), 3, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0327 : BasePool := (.node gPool8p86_pool86_part_0325
    gPool8p86_pool86_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0328 : BasePool := (.leaf ⟨((8005, -4060,
    -4420), (-5900, -3973, -7036), (1100, 8236, -5573)), 4, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0329 : BasePool := (.leaf ⟨((-4805, 6332,
    -6076), (-6740, -7099, -2068), (-5620, 3100, 7675)), 4, 6, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0330 : BasePool := (.node gPool8p86_pool86_part_0328
    gPool8p86_pool86_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0331 : BasePool := (.node gPool8p86_pool86_part_0327
    gPool8p86_pool86_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0332 : BasePool := (.node gPool8p86_pool86_part_0324
    gPool8p86_pool86_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0333 : BasePool := (.leaf ⟨((-1555, 9220, -3560), (-9020,
    -2797, -3304), (-4040, 2696, 8747)), 4, 6, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0334 : BasePool := (.leaf ⟨((-3255, 9450, -450), (5310,
    1431, -8358), (-7830, -2958, -5481)), 0, 6, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0335 : BasePool := (.node gPool8p86_pool86_part_0333
    gPool8p86_pool86_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0336 : BasePool := (.leaf ⟨((-7795, -2752, 5636), (1760,
    -9589, -2248), (6020, -760, 7955)), 1, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0337 : BasePool := (.leaf ⟨((-1805, 5380, -8240), (9220,
    3853, 496), (3440, -7504, -5653)), 1, 6, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0338 : BasePool := (.node gPool8p86_pool86_part_0336
    gPool8p86_pool86_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0339 : BasePool := (.node gPool8p86_pool86_part_0335
    gPool8p86_pool86_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0340 : BasePool := (.leaf ⟨((5125, 8572, -596), (6700,
    -4421, -5972), (-5380, 2660, -8005)), 1, 6,
    16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0341 : BasePool := (.leaf ⟨((-755, 9820, 1760), (-9764,
    -365, -2152), (-2048, -1880, 9611)), 2, 2, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0342 : BasePool := (.node gPool8p86_pool86_part_0340
    gPool8p86_pool86_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0343 : BasePool := (.leaf ⟨((6667, -4760, 5744), (7400,
    3245, -5900), (944, 8180, 5683)), 2, 3, 8,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0344 : BasePool := (.leaf ⟨((2885, -4180, 8620), (7676,
    6395, 532), (-5732, 6460, 5051)), 2, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0345 : BasePool := (.node gPool8p86_pool86_part_0343
    gPool8p86_pool86_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0346 : BasePool := (.node gPool8p86_pool86_part_0342
    gPool8p86_pool86_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0347 : BasePool := (.node gPool8p86_pool86_part_0339
    gPool8p86_pool86_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0348 : BasePool := (.node gPool8p86_pool86_part_0332
    gPool8p86_pool86_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0349 : BasePool := (.leaf ⟨((-6149, -7540, 2332), (1732,
    1595, 9724), (-7700, 6380,
    325)), 3, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0350 : BasePool := (.leaf ⟨((205, -1120, 9940), (-1120,
    9877, 1136), (-9940, -1136, 77)), 3,
    5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0351 : BasePool := (.node gPool8p86_pool86_part_0349
    gPool8p86_pool86_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0352 : BasePool := (.leaf ⟨((4045, 6560, -6380), (1760,
    -7403, -6496), (-8980, 1504, -4147)),
    3, 6, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0353 : BasePool := (.leaf ⟨((-7283, -1660, 6656), (-5380,
    7405, -4040), (-4256, -6520, -6283)), 4,
    2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0354 : BasePool := (.node gPool8p86_pool86_part_0352
    gPool8p86_pool86_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0355 : BasePool := (.node gPool8p86_pool86_part_0351
    gPool8p86_pool86_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0356 : BasePool := (.leaf ⟨((1165, 6944, -7108), (-9920,
    395, -1240), (-580, 7192,
    6931)), 4, 5, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0357 : BasePool := (.leaf ⟨((-3595, -9008, -2456), (-560,
    -2419, 9692), (-9320, 3620,
    365)), 4, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0358 : BasePool := (.node gPool8p86_pool86_part_0356
    gPool8p86_pool86_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0359 : BasePool := (.leaf ⟨((-955, 6460, -7580), (6860,
    5947, 4204), (7220, -4796,
    -4997)), 4, 6, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0360 : BasePool := (.leaf ⟨((-3725, 4880, 7900), (9104,
    3595, 2072), (-1828, 7960,
    -5779)), 3, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0361 : BasePool := (.node gPool8p86_pool86_part_0359
    gPool8p86_pool86_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0362 : BasePool := (.node gPool8p86_pool86_part_0358
    gPool8p86_pool86_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0363 : BasePool := (.node gPool8p86_pool86_part_0355
    gPool8p86_pool86_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0364 : BasePool := (.leaf ⟨((9995, 304, 328), (80, -8435,
    5380),
    (440, -5372, -8429)), 4, 6, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0365 : BasePool := (.leaf ⟨((1925, 9716, 1412), (-9380,
    2245, -2660),
    (-2900, -812, 9541)), 1, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0366 : BasePool := (.node gPool8p86_pool86_part_0364
    gPool8p86_pool86_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0367 : BasePool := (.leaf ⟨((-1861, 8180, 5452), (8452,
    4165, -3364),
    (-5020, 3980, -7685)), 2, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0368 : BasePool := (.leaf ⟨((-365, 4388, -8984), (7580,
    -5741, -3112),
    (-6520, -6920, -3115)), 3, 6, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0369 : BasePool := (.node gPool8p86_pool86_part_0367
    gPool8p86_pool86_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0370 : BasePool := (.node gPool8p86_pool86_part_0366
    gPool8p86_pool86_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0371 : BasePool := (.leaf ⟨((5911, 598, -8050), (7498,
    3289, 5750), (2990, -9430, 1495)), 2, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0372 : BasePool := (.leaf ⟨((3955, -9020, -1760), (6820,
    4165,
    -6020), (6160, 1180, 7795)), 1, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0373 : BasePool := (.node gPool8p86_pool86_part_0371
    gPool8p86_pool86_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0374 : BasePool := (.leaf ⟨((365, -1880, -9820), (-6520,
    7405, -1660), (7580, 6460, -955)), 3, 0, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0375 : BasePool := (.leaf ⟨((-7641, 4662, 4470), (-3762,
    -8841,
    2790), (5250, 450, 8505)), 0, 1, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0376 : BasePool := (.node gPool8p86_pool86_part_0374
    gPool8p86_pool86_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0377 : BasePool := (.node gPool8p86_pool86_part_0373
    gPool8p86_pool86_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0378 : BasePool := (.node gPool8p86_pool86_part_0370
    gPool8p86_pool86_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0379 : BasePool := (.node gPool8p86_pool86_part_0363
    gPool8p86_pool86_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0380 : BasePool := (.node gPool8p86_pool86_part_0348
    gPool8p86_pool86_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0381 : BasePool := (.node gPool8p86_pool86_part_0317
    gPool8p86_pool86_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0382 : BasePool := (.leaf ⟨((-2199, 6570, -7218), (7470,
    5895, 3090), (6282, -4710, -6201)), 0, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0383 : BasePool := (.leaf ⟨((9495, -2094, -2358), (-2010,
    -9783, 594), (-2430, -90, -9705)), 0, 6, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0384 : BasePool := (.node gPool8p86_pool86_part_0382
    gPool8p86_pool86_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0385 : BasePool := (.leaf ⟨((-2885, -4180, -8620), (20,
    -9005, 4360), (-9580, 1240, 2605)), 4, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0386 : BasePool := (.leaf ⟨((8075, -5800, -1120), (-3352,
    -6061, 7220), (-4864, -5452, -6835)), 1, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0387 : BasePool := (.node gPool8p86_pool86_part_0385
    gPool8p86_pool86_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0388 : BasePool := (.node gPool8p86_pool86_part_0384
    gPool8p86_pool86_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0389 : BasePool := (.leaf ⟨((6125, -5800, -5380), (-4168,
    -8149, 4040), (-6724, -232, -7405)), 1, 1, 6,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0390 : BasePool := (.leaf ⟨((9779, -928, -1900), (1760,
    8555, 4880), (1172, -5104, 8525)), 1, 1, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0391 : BasePool := (.node gPool8p86_pool86_part_0389
    gPool8p86_pool86_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0392 : BasePool := (.leaf ⟨((-1267, -5056, 8540), (9056,
    2933, 3080), (-4060, 8120, 4205)), 1, 1, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0393 : BasePool := (.leaf ⟨((5075, 200, -8620), (2552,
    -9589, 1280), (-8236, -2848, -4915)), 1, 1, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0394 : BasePool := (.node gPool8p86_pool86_part_0392
    gPool8p86_pool86_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0395 : BasePool := (.node gPool8p86_pool86_part_0391
    gPool8p86_pool86_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0396 : BasePool := (.node gPool8p86_pool86_part_0388
    gPool8p86_pool86_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0397 : BasePool := (.leaf ⟨((661, 3760, -9248), (3248,
    -8845, -3364), (-9440, -2780,
    -1805)), 1, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0398 : BasePool := (.leaf ⟨((-6989, -4640, 5452), (-6752,
    6805, -2864), (-2380, -5680,
    -7885)), 1, 3, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0399 : BasePool := (.node gPool8p86_pool86_part_0397
    gPool8p86_pool86_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0400 : BasePool := (.leaf ⟨((-5933, -3500, -7256), (20,
    9005, -4360), (8056,
    -2600, -5333)), 1, 3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0401 : BasePool := (.leaf ⟨((-7483, 6380, 1844), (-1060,
    1595, -9820), (-6556,
    -7540, -517)), 1, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0402 : BasePool := (.node gPool8p86_pool86_part_0400
    gPool8p86_pool86_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0403 : BasePool := (.node gPool8p86_pool86_part_0399
    gPool8p86_pool86_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0404 : BasePool := (.leaf ⟨((-4757, -1760, -8624),
    (-8800,
    755,
    4700), (-176, 9820, -1907)), 1, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0405 : BasePool := (.leaf ⟨((-5261, 2080, -8252), (6752,
    -4885,
    -5536), (-5180, -8480, 1165)), 1, 3, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0406 : BasePool := (.node gPool8p86_pool86_part_0404
    gPool8p86_pool86_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0407 : BasePool := (.leaf ⟨((2933, -640, -9544), (-9440,
    -1805, -2780), (-1544, 9820, -1133)), 1, 3, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0408 : BasePool := (.leaf ⟨((-5741, 5800, 5788), (-6712,
    725, -7384), (-4700, -8120, 3475)), 1, 3, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0409 : BasePool := (.node gPool8p86_pool86_part_0407
    gPool8p86_pool86_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0410 : BasePool := (.node gPool8p86_pool86_part_0406
    gPool8p86_pool86_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0411 : BasePool := (.node gPool8p86_pool86_part_0403
    gPool8p86_pool86_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0412 : BasePool := (.node gPool8p86_pool86_part_0396
    gPool8p86_pool86_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0413 : BasePool := (.leaf ⟨((389, -5452, -8380), (-9860,
    -1595, 580), (-1652, 8236, -5435)), 1, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0414 : BasePool := (.leaf ⟨((6971, -1828, -6940), (6700,
    5125, 5380), (2572, -8396, 4795)), 1, 4, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0415 : BasePool := (.node gPool8p86_pool86_part_0413
    gPool8p86_pool86_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0416 : BasePool := (.leaf ⟨((-3853, -496, -9220), (-7504,
    -5653, 3440), (-5380, 8240, 1805)), 1, 4, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0417 : BasePool := (.leaf ⟨((-2555, -7292, -6356),
    (-6860,
    -3269, 6508), (-6820, 6020, -4165)), 1, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0418 : BasePool := (.node gPool8p86_pool86_part_0416
    gPool8p86_pool86_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0419 : BasePool := (.node gPool8p86_pool86_part_0415
    gPool8p86_pool86_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0420 : BasePool := (.leaf ⟨((-1675, -4984, -8512),
    (-8120,
    -4205, 4060), (-5600, 7588, -3341)), 1,
    5, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0421 : BasePool := (.leaf ⟨((5075, -1624, 8468), (3880,
    9205, -560), (-7700, 3568, 5299)), 1, 5, 16,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0422 : BasePool := (.node gPool8p86_pool86_part_0420
    gPool8p86_pool86_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0423 : BasePool := (.leaf ⟨((3245, -9160, -2380), (9400,
    2827, 1936), (-1100, -2864, 9523)), 1, 5,
    17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0424 : BasePool := (.leaf ⟨((-2605, -1240, -9580),
    (-4280,
    -8747, 2296), (-8660, 4696, 1747)), 1, 6, 8,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0425 : BasePool := (.node gPool8p86_pool86_part_0423
    gPool8p86_pool86_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0426 : BasePool := (.node gPool8p86_pool86_part_0422
    gPool8p86_pool86_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0427 : BasePool := (.node gPool8p86_pool86_part_0419
    gPool8p86_pool86_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0428 : BasePool := (.leaf ⟨((1925, 2900, -9380), (-8932,
    -3451, -2900), (-4076,
    8932, 1925)), 2, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0429 : BasePool := (.leaf ⟨((9101, -2332, -3440), (3100,
    9325, 1880), (2768, -2776,
    9205)), 2, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0430 : BasePool := (.node gPool8p86_pool86_part_0428
    gPool8p86_pool86_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0431 : BasePool := (.leaf ⟨((3277, -9164, -2320), (2764,
    3277, -9040), (9040, 2320,
    3605)), 2, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0432 : BasePool := (.leaf ⟨((-1907, -176, -9820), (-8624,
    -4757, 1760), (-4700, 8800, 755)),
    2, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0433 : BasePool := (.node gPool8p86_pool86_part_0431
    gPool8p86_pool86_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0434 : BasePool := (.node gPool8p86_pool86_part_0430
    gPool8p86_pool86_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0435 : BasePool := (.leaf ⟨((77, 1136, 9940), (1136,
    -9877,
    1120), (9940, 1120,
    -205)), 2, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0436 : BasePool := (.leaf ⟨((3221, -9472, -80), (8000,
    2675,
    5380), (-5072, -1796, 8435)),
    2, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0437 : BasePool := (.node gPool8p86_pool86_part_0435
    gPool8p86_pool86_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0438 : BasePool := (.leaf ⟨((1709, 3212, -9320), (-5300,
    8275, 1880), (8312, 4616, 3115)),
    2, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0439 : BasePool := (.leaf ⟨((8525, 1100, -5120), (3788,
    5459, 7480), (3616, -8312, 4235)), 2, 1,
    14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0440 : BasePool := (.node gPool8p86_pool86_part_0438
    gPool8p86_pool86_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0441 : BasePool := (.node gPool8p86_pool86_part_0437
    gPool8p86_pool86_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0442 : BasePool := (.node gPool8p86_pool86_part_0434
    gPool8p86_pool86_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0443 : BasePool := (.node gPool8p86_pool86_part_0427
    gPool8p86_pool86_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0444 : BasePool := (.node gPool8p86_pool86_part_0412
    gPool8p86_pool86_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0445 : BasePool := (.leaf ⟨((4235, 7880, 4480), (392,
    4781,
    -8780), (-9056, 3892, 1715)), 2, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0446 : BasePool := (.leaf ⟨((-2797, -4696, 8380), (4904,
    -8203,
    -2960), (8260, 3280, 4595)), 2, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0447 : BasePool := (.node gPool8p86_pool86_part_0445
    gPool8p86_pool86_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0448 : BasePool := (.leaf ⟨((-2989, 4148, -8600), (7220,
    -4915, -4880), (-6248, -7664, -1525)), 2, 1, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0449 : BasePool := (.leaf ⟨((2125, 5620, 8000), (-9716,
    2125, 1088), (-1088, -8000, 5909)), 2, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0450 : BasePool := (.node gPool8p86_pool86_part_0448
    gPool8p86_pool86_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0451 : BasePool := (.node gPool8p86_pool86_part_0447
    gPool8p86_pool86_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0452 : BasePool := (.leaf ⟨((1805, 2780,
    -9440), (3364, 8845, 3248), (9248, -3760, 661)), 2, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0453 : BasePool := (.leaf ⟨((-4805, 5620, 6740),
    (-6076, -7675, 2068), (6332, -3100, 7099)), 2, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0454 : BasePool := (.node gPool8p86_pool86_part_0452
    gPool8p86_pool86_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0455 : BasePool := (.leaf ⟨((9037, -1760,
    -3916), (1760, -6805, 7120), (-3916, -7120, -5837)), 2, 3, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0456 : BasePool := (.leaf ⟨((-8723, 4840,
    764), (-4360, -6955, -5720), (-2236, -5320, 8173)), 2, 3, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0457 : BasePool := (.node gPool8p86_pool86_part_0455
    gPool8p86_pool86_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0458 : BasePool := (.node gPool8p86_pool86_part_0454
    gPool8p86_pool86_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0459 : BasePool := (.node gPool8p86_pool86_part_0451
    gPool8p86_pool86_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0460 : BasePool := (.leaf ⟨((7469, -5992, -2900), (1400,
    5675, -8120), (6508, 5656, 5075)), 2, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0461 : BasePool := (.leaf ⟨((-7669, 2192, 6040), (2320,
    9715, -580), (-5992, 956, -7955)), 2, 4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0462 : BasePool := (.node gPool8p86_pool86_part_0460
    gPool8p86_pool86_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0463 : BasePool := (.leaf ⟨((1133, -9544, -2780), (-1544,
    -2933, 9440), (-9820, -640, -1805)), 2, 4, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0464 : BasePool := (.leaf ⟨((-4883, -956, -8680), (-8644,
    -883, 4960), (-1240, 9920, -395)), 2, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0465 : BasePool := (.node gPool8p86_pool86_part_0463
    gPool8p86_pool86_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0466 : BasePool := (.node gPool8p86_pool86_part_0462
    gPool8p86_pool86_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0467 : BasePool := (.leaf ⟨((-1453, -6196, 7720), (1396,
    -7853, -6040), (9800, 200, 2005)), 2, 4, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0468 : BasePool := (.leaf ⟨((-9395, -944, 3308), (2320,
    5365, 8120), (-2540, 8392, -4819)), 2, 5, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0469 : BasePool := (.node gPool8p86_pool86_part_0467
    gPool8p86_pool86_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0470 : BasePool := (.leaf ⟨((5965, -7148, -3664), (6380,
    6989, -3248), (4880, -400, 8725)), 2, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0471 : BasePool := (.leaf ⟨((-2245, -8260, -5180), (9100,
    133, -4156), (3500, -5644, 7483)), 2, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0472 : BasePool := (.node gPool8p86_pool86_part_0470
    gPool8p86_pool86_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0473 : BasePool := (.node gPool8p86_pool86_part_0469
    gPool8p86_pool86_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0474 : BasePool := (.node gPool8p86_pool86_part_0466
    gPool8p86_pool86_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0475 : BasePool := (.node gPool8p86_pool86_part_0459
    gPool8p86_pool86_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0476 : BasePool := (.leaf ⟨((-3955, -6160, 6820), (-6160,
    -3733, -6944), (6820, -6944,
    -2317)), 2, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0477 : BasePool := (.leaf ⟨((-3835, -6028, -7004),
    (-2180,
    -6779, 7028), (-8980, 4220,
    1285)), 2, 5, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0478 : BasePool := (.node gPool8p86_pool86_part_0476
    gPool8p86_pool86_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0479 : BasePool := (.leaf ⟨((-9485, 892, 3056), (-2180,
    -8819, -4192), (2320,
    -4640, 8555)), 2, 5, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0480 : BasePool := (.leaf ⟨((-3955, 836, -9152), (-9020,
    1555, 4040), (1760, 9848,
    139)), 2, 5, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0481 : BasePool := (.node gPool8p86_pool86_part_0479
    gPool8p86_pool86_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0482 : BasePool := (.node gPool8p86_pool86_part_0478
    gPool8p86_pool86_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0483 : BasePool := (.leaf ⟨((-4165, -3364, 8452), (-3980,
    -7685, -5020),
    (8180, -5452, 1861)), 2, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0484 : BasePool := (.leaf ⟨((8645, -4732, -1724), (4940,
    7301, 4732), (-980,
    -4940, 8645)), 2, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0485 : BasePool := (.node gPool8p86_pool86_part_0483
    gPool8p86_pool86_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0486 : BasePool := (.leaf ⟨((8845, 2320, -4060), (-2960,
    -3947, -8704),
    (-3620, 8896, -2803)), 2, 6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0487 : BasePool := (.leaf ⟨((-3115, -1624, -9368), (7880,
    5075, -3500),
    (5320, -8468, -301)), 2, 6, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0488 : BasePool := (.node gPool8p86_pool86_part_0486
    gPool8p86_pool86_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0489 : BasePool := (.node gPool8p86_pool86_part_0485
    gPool8p86_pool86_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0490 : BasePool := (.node gPool8p86_pool86_part_0482
    gPool8p86_pool86_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0491 : BasePool := (.leaf ⟨((2675, -496, 9628),
    (7120, -6635, -2320), (6500, 7472, -1421)), 2, 6, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0492 : BasePool := (.leaf ⟨((-5365, 3632, 7624), (2320,
    -8051, 5468), (8120, 4700, 3475)), 2, 6, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0493 : BasePool := (.node gPool8p86_pool86_part_0491
    gPool8p86_pool86_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0494 : BasePool := (.leaf ⟨((-1805, -6404, 7472),
    (9220, 1555, 3560), (-3440, 7528, 5621)), 2, 6, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0495 : BasePool := (.leaf ⟨((-6395, -4180, 6460), (7676,
    -2885, 5732), (-532, 8620, 5051)), 3, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0496 : BasePool := (.node gPool8p86_pool86_part_0494
    gPool8p86_pool86_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0497 : BasePool := (.node gPool8p86_pool86_part_0493
    gPool8p86_pool86_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0498 : BasePool := (.leaf ⟨((9709, -1960, -1412),
    (-2312, -5845, -7784), (700, 7880, -6125)), 3, 3, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0499 : BasePool := (.leaf ⟨((-469, -200, 9992), (-3608,
    -9325, -356), (9320, -3620, 365)), 3, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0500 : BasePool := (.node gPool8p86_pool86_part_0498
    gPool8p86_pool86_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0501 : BasePool := (.leaf ⟨((-1165, -9380, -3280),
    (3676, -3475, 8632), (-9232, -200, 3851)), 3, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0502 : BasePool := (.leaf ⟨((1939, 2660, 9448), (5852,
    -8045, 1064), (7880, 5320, -3115)), 3, 3, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0503 : BasePool := (.node gPool8p86_pool86_part_0501
    gPool8p86_pool86_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0504 : BasePool := (.node gPool8p86_pool86_part_0500
    gPool8p86_pool86_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0505 : BasePool := (.node gPool8p86_pool86_part_0497
    gPool8p86_pool86_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0506 : BasePool := (.node gPool8p86_pool86_part_0490
    gPool8p86_pool86_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0507 : BasePool := (.node gPool8p86_pool86_part_0475
    gPool8p86_pool86_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0508 : BasePool := (.node gPool8p86_pool86_part_0444
    gPool8p86_pool86_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0509 : BasePool := (.node gPool8p86_pool86_part_0381
    gPool8p86_pool86_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p86_pool86_part_0510 : BasePool := (.node gPool8p86_pool86_part_0254
    gPool8p86_pool86_part_0509)

/-- Generated certificate root. -/
noncomputable def pool86 : BasePool := gPool8p86_pool86_part_0510

theorem pool86_ok : poolValid 23 29 dirs23 dirs29 pool86 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
