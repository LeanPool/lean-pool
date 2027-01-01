/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p87 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool87` for the quad geo pool8p87 case. -/
noncomputable abbrev gPool8p87_pool87_part_0000 : BasePool := (.leaf ⟨((2827, -5680, -7736), (4880,
    7795, -3940), (8264, -2660, 4973)), 3, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0001 : BasePool := (.leaf ⟨((2363, 340, 9716), (-2780,
    9605,
    340), (-9316, -2780, 2363)), 3, 3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0002 : BasePool := (.node gPool8p87_pool87_part_0000
    gPool8p87_pool87_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0003 : BasePool := (.leaf ⟨((4795, 140, -8780), (548,
    -9989,
    140), (-8764, -548, -4795)), 3, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0004 : BasePool := (.leaf ⟨((7483, -5644, -3500), (4156,
    -133, 9100),
    (-5180, -8260, 2245)), 3, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0005 : BasePool := (.node gPool8p87_pool87_part_0003
    gPool8p87_pool87_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0006 : BasePool := (.node gPool8p87_pool87_part_0002
    gPool8p87_pool87_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0007 : BasePool := (.leaf ⟨((-755, 2048, -9764), (-1760,
    9611, 2152), (9820, 1880, -365)), 3, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0008 : BasePool := (.leaf ⟨((-8917, -1256, 4360), (3256,
    -8467,
    4220), (3160, 5180, 7955)), 4, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0009 : BasePool := (.node gPool8p87_pool87_part_0007
    gPool8p87_pool87_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0010 : BasePool := (.leaf ⟨((-8275, -200, 5620), (5368,
    2699,
    8000), (-1676, 9632, -2125)), 4, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0011 : BasePool := (.leaf ⟨((6989, -7148, 400), (-6380,
    -5965, 4880),
    (-3248, -3664, -8725)), 4, 1, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0012 : BasePool := (.node gPool8p87_pool87_part_0010
    gPool8p87_pool87_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0013 : BasePool := (.node gPool8p87_pool87_part_0009
    gPool8p87_pool87_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0014 : BasePool := (.node gPool8p87_pool87_part_0006
    gPool8p87_pool87_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0015 : BasePool := (.leaf ⟨((13, -316, -10000),
    (7484, 6637, -200), (6640, -7480, 245)), 4, 1, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0016 : BasePool := (.leaf ⟨((-9715, 1180, 2080), (-1508,
    3731, -9160), (-1856, -9208, -3445)), 4, 1, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0017 : BasePool := (.node gPool8p87_pool87_part_0015
    gPool8p87_pool87_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0018 : BasePool := (.leaf ⟨((6931, -892, 7160),
    (-580, -9965, -680), (7192, 56, -6955)), 4, 1, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0019 : BasePool := (.leaf ⟨((-3595, 6040, 7120), (-872,
    7379, -6700), (-9296, -3028, -2125)), 4, 1, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0020 : BasePool := (.node gPool8p87_pool87_part_0018
    gPool8p87_pool87_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0021 : BasePool := (.node gPool8p87_pool87_part_0017
    gPool8p87_pool87_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0022 : BasePool := (.leaf ⟨((1285, 4220,
    -8980), (-7028, 6779, 2180), (7004, 6028, 3835)), 4, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0023 : BasePool := (.leaf ⟨((-2411, 9248, 2960),
    (-4000, -3725, 8380), (8848, 836, 4595)), 4, 4, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0024 : BasePool := (.node gPool8p87_pool87_part_0022
    gPool8p87_pool87_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0025 : BasePool := (.leaf ⟨((9019, 1508, -4060),
    (-3380, 8315, -4420), (2708, 5356, 8005)), 4, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0026 : BasePool := (.leaf ⟨((-4165, -3980, -8180),
    (7172, -6971, -260), (-5596, -5972, 5755)), 4, 4, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0027 : BasePool := (.node gPool8p87_pool87_part_0025
    gPool8p87_pool87_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0028 : BasePool := (.node gPool8p87_pool87_part_0024
    gPool8p87_pool87_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0029 : BasePool := (.node gPool8p87_pool87_part_0021
    gPool8p87_pool87_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0030 : BasePool := (.node gPool8p87_pool87_part_0014
    gPool8p87_pool87_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0031 : BasePool := (.leaf ⟨((-3571, -2372, 9040), (580,
    -9715, -2320), (9328, -304, 3605)), 4, 4, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0032 : BasePool := (.leaf ⟨((5125, 6500, -5620), (-2132,
    7301, 6500), (8324, -2132, 5125)), 4, 4, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0033 : BasePool := (.node gPool8p87_pool87_part_0031
    gPool8p87_pool87_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0034 : BasePool := (.leaf ⟨((-2605, -8660, -4280), (9580,
    -1747, -2296), (1240, -4696, 8747)), 4, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0035 : BasePool := (.leaf ⟨((4205, -2660, 8680), (-4060,
    -9107, -824), (8120, -3176, -4907)), 4, 6, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0036 : BasePool := (.node gPool8p87_pool87_part_0034
    gPool8p87_pool87_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0037 : BasePool := (.node gPool8p87_pool87_part_0033
    gPool8p87_pool87_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0038 : BasePool := (.leaf ⟨((-4805, -7780, -4060),
    (-5620,
    -827, 8236), (-6740, 6236, -3973)), 4,
    6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0039 : BasePool := (.leaf ⟨((-3245, -3688, -8716),
    (-9160,
    3541, 1912), (2380, 8600, -4525)), 4, 6, 11,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0040 : BasePool := (.node gPool8p87_pool87_part_0038
    gPool8p87_pool87_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0041 : BasePool := (.leaf ⟨((-1305, -7830, 6090), (-9810,
    1929, 378), (-1470, -5922, -7929)), 0, 6,
    20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0042 : BasePool := (.leaf ⟨((-7405, 6728, -4), (5240,
    5771,
    6272), (4220, 4640, -7795)), 1, 6, 14,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0043 : BasePool := (.node gPool8p87_pool87_part_0041
    gPool8p87_pool87_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0044 : BasePool := (.node gPool8p87_pool87_part_0040
    gPool8p87_pool87_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0045 : BasePool := (.node gPool8p87_pool87_part_0037
    gPool8p87_pool87_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0046 : BasePool := (.leaf ⟨((4085, -304, -9128), (-4880,
    -8525, -1900), (-7720, 5228,
    -3629)), 2, 6, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0047 : BasePool := (.leaf ⟨((-5075, 8236, 2552), (-620,
    2605, -9640), (-8600, -5048,
    -811)), 2, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0048 : BasePool := (.node gPool8p87_pool87_part_0046
    gPool8p87_pool87_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0049 : BasePool := (.leaf ⟨((5645, 6560, 5020), (4480,
    2677,
    -8536), (-6940, 7064,
    -1427)), 2, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0050 : BasePool := (.leaf ⟨((-245, 10000, 200), (-9040,
    -307, 4276), (4280, -76, 9043)),
    2, 6, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0051 : BasePool := (.node gPool8p87_pool87_part_0049
    gPool8p87_pool87_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0052 : BasePool := (.node gPool8p87_pool87_part_0048
    gPool8p87_pool87_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0053 : BasePool := (.leaf ⟨((5755, -5116, -6388), (1420,
    8315, -5380), (8060,
    2188, 5509)), 4, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0054 : BasePool := (.leaf ⟨((-903, -9846, -1530), (450,
    -1575, 9870), (-9954, 822,
    585)), 0, 4, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0055 : BasePool := (.node gPool8p87_pool87_part_0053
    gPool8p87_pool87_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0056 : BasePool := (.leaf ⟨((-6489, -2202, 7290), (7602,
    -2439, 6030), (450, 9450,
    3255)), 0, 1, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0057 : BasePool := (.leaf ⟨((4651, 1768, 8680), (-8840,
    1555, 4420), (-568, -9724, 2285)),
    1, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0058 : BasePool := (.node gPool8p87_pool87_part_0056
    gPool8p87_pool87_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0059 : BasePool := (.node gPool8p87_pool87_part_0055
    gPool8p87_pool87_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0060 : BasePool := (.node gPool8p87_pool87_part_0052
    gPool8p87_pool87_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0061 : BasePool := (.node gPool8p87_pool87_part_0045
    gPool8p87_pool87_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0062 : BasePool := (.node gPool8p87_pool87_part_0030
    gPool8p87_pool87_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0063 : BasePool := (.leaf ⟨((5299, 8032, 2740), (8480,
    -4885, -2080), (-332, 3424, -9395)), 1, 1, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0064 : BasePool := (.leaf ⟨((4805, -1420, 8660), (8764,
    1285,
    -4652), (-452, 9820, 1861)), 1, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0065 : BasePool := (.node gPool8p87_pool87_part_0063
    gPool8p87_pool87_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0066 : BasePool := (.leaf ⟨((-4973, 3940, -7736), (2660,
    -7795, -5680), (-8264, -4880, 2827)), 1, 3, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0067 : BasePool := (.leaf ⟨((7571, -1828, -6280), (-4060,
    -8845, -2320), (-5128, 4304, -7435)), 1, 4, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0068 : BasePool := (.node gPool8p87_pool87_part_0066
    gPool8p87_pool87_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0069 : BasePool := (.node gPool8p87_pool87_part_0065
    gPool8p87_pool87_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0070 : BasePool := (.leaf ⟨((-7795, -3940,
    4880), (2660, 4973, 8264), (-5680, 7736, -2827)), 1, 5, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0071 : BasePool := (.leaf ⟨((-245, 9040, -4280),
    (-10000, -307, -76), (-200, 4276, 9043)), 1, 5, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0072 : BasePool := (.node gPool8p87_pool87_part_0070
    gPool8p87_pool87_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0073 : BasePool := (.leaf ⟨((3475, -1112, 9316),
    (200, 9941, 1112), (-9380, -200, 3475)), 1, 6, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0074 : BasePool := (.leaf ⟨((-6835, 620, -7280), (5228,
    7379, -4280), (5104, -6728, -5365)), 2, 1, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0075 : BasePool := (.node gPool8p87_pool87_part_0073
    gPool8p87_pool87_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0076 : BasePool := (.node gPool8p87_pool87_part_0072
    gPool8p87_pool87_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0077 : BasePool := (.node gPool8p87_pool87_part_0069
    gPool8p87_pool87_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0078 : BasePool := (.leaf ⟨((-4987,
    -4684, 7300), (-2884, 8837, 3700), (-8180, -260, -5755)), 2, 4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0079 : BasePool := (.leaf ⟨((-5261,
    -8252, -2080), (-5180, 1165, 8480), (-6752, 5536, -4885)), 2, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0080 : BasePool := (.node gPool8p87_pool87_part_0078
    gPool8p87_pool87_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0081 : BasePool := (.leaf ⟨((-4205, 4060, 8120), (-2660,
    -9107, 3176), (8680, -824, 4907)), 2, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0082 : BasePool := (.leaf ⟨((7675, 3268, -5524), (-3500,
    9349, 668), (5380, 1420, 8315)), 2, 6, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0083 : BasePool := (.node gPool8p87_pool87_part_0081
    gPool8p87_pool87_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0084 : BasePool := (.node gPool8p87_pool87_part_0080
    gPool8p87_pool87_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0085 : BasePool := (.leaf ⟨((-685, 9880, -1420), (9976,
    725,
    232), (332, -1400, -9901)), 3, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0086 : BasePool := (.leaf ⟨((3835, 3644, -8492), (-620,
    9275, 3700), (9220, -892, 3781)), 3, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0087 : BasePool := (.node gPool8p87_pool87_part_0085
    gPool8p87_pool87_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0088 : BasePool := (.leaf ⟨((8627, -2036, -4640), (1036,
    9677, -2320), (4960, 1520, 8555)), 4, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0089 : BasePool := (.leaf ⟨((517,
    1844, -9820), (-6556, 7483, 1060), (7540, 6380, 1595)), 4, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0090 : BasePool := (.node gPool8p87_pool87_part_0088
    gPool8p87_pool87_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0091 : BasePool := (.node gPool8p87_pool87_part_0087
    gPool8p87_pool87_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0092 : BasePool := (.node gPool8p87_pool87_part_0084
    gPool8p87_pool87_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0093 : BasePool := (.node gPool8p87_pool87_part_0077
    gPool8p87_pool87_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0094 : BasePool := (.leaf ⟨((-7675, -284, 6412), (-5620,
    5125, -6500), (-3100, -8588, -4091)), 4,
    6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0095 : BasePool := (.leaf ⟨((8809, -4738, 230), (-4462,
    -8441, -2990), (1610, 2530, -9545)), 4, 1, 0,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0096 : BasePool := (.node gPool8p87_pool87_part_0094
    gPool8p87_pool87_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0097 : BasePool := (.leaf ⟨((-585, 9870, 1530), (9786,
    873,
    -1890), (-1998, 1386, -9705)), 0, 1, 5,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0098 : BasePool := (.leaf ⟨((4089, 8802, -2430), (4698,
    -4311, -7710), (-7830, 2010, -5895)), 0, 1, 20,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0099 : BasePool := (.node gPool8p87_pool87_part_0097
    gPool8p87_pool87_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0100 : BasePool := (.node gPool8p87_pool87_part_0096
    gPool8p87_pool87_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0101 : BasePool := (.leaf ⟨((-7157, 1624, 6800), (6824,
    -493, 7300), (1520, 9860, -755)), 2,
    1, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0102 : BasePool := (.leaf ⟨((7337, -3634, 5750), (6670,
    2185, -7130), (1334, 9062, 4025)), 1, 1, 0,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0103 : BasePool := (.node gPool8p87_pool87_part_0101
    gPool8p87_pool87_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0104 : BasePool := (.leaf ⟨((1285, 4220, -8980), (9820,
    755,
    1760), (1420, -9040, -4045)), 4, 0, 11,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0105 : BasePool := (.leaf ⟨((493, 1624, -9860), (7624,
    -6443, -680), (-6460, -7480, -1555)), 1, 1, 20,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0106 : BasePool := (.node gPool8p87_pool87_part_0104
    gPool8p87_pool87_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0107 : BasePool := (.node gPool8p87_pool87_part_0103
    gPool8p87_pool87_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0108 : BasePool := (.node gPool8p87_pool87_part_0100
    gPool8p87_pool87_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0109 : BasePool := (.leaf ⟨((5755, -2540, 7780), (7300,
    5893, -3476), (-3700, 7676,
    5243)), 1, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0110 : BasePool := (.leaf ⟨((9901, -332, 1400), (1420,
    685,
    -9880), (232, 9976, 725)), 2,
    1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0111 : BasePool := (.node gPool8p87_pool87_part_0109
    gPool8p87_pool87_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0112 : BasePool := (.leaf ⟨((6203, -6196, -4820), (6404,
    7547, -1460), (4540, -2180, 8645)),
    2, 1, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0113 : BasePool := (.leaf ⟨((-6899, 7168, -1060), (-1280,
    235, 9920), (7132, 6976, 755)), 2, 1, 18,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0114 : BasePool := (.node gPool8p87_pool87_part_0112
    gPool8p87_pool87_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0115 : BasePool := (.node gPool8p87_pool87_part_0111
    gPool8p87_pool87_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0116 : BasePool := (.leaf ⟨((3451, 8468, -4060), (-8260,
    4795, 2980), (4468, 2324, 8645)),
    4, 1, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0117 : BasePool := (.leaf ⟨((8315, 4820, -2780), (-1420,
    -2995, -9440), (-5380, 8240, -1805)), 2,
    0, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0118 : BasePool := (.node gPool8p87_pool87_part_0116
    gPool8p87_pool87_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0119 : BasePool := (.leaf ⟨((-8275, -5620, -200), (-5300,
    7675, 3620), (-1880, 3100, -9325)),
    2, 0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0120 : BasePool := (.leaf ⟨((1613, -4816, -8620), (7216,
    -5387, 4360), (-6740, -6920, 2605)), 1, 1,
    7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0121 : BasePool := (.node gPool8p87_pool87_part_0119
    gPool8p87_pool87_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0122 : BasePool := (.node gPool8p87_pool87_part_0118
    gPool8p87_pool87_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0123 : BasePool := (.node gPool8p87_pool87_part_0115
    gPool8p87_pool87_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0124 : BasePool := (.node gPool8p87_pool87_part_0108
    gPool8p87_pool87_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0125 : BasePool := (.node gPool8p87_pool87_part_0093
    gPool8p87_pool87_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0126 : BasePool := (.node gPool8p87_pool87_part_0062
    gPool8p87_pool87_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0127 : BasePool := (.leaf ⟨((-3115, -9448, 1064), (7880,
    -1939, 5852), (-5320, 2660, 8045)), 1, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0128 : BasePool := (.leaf ⟨((-9395, -3440, 20), (-3088,
    8459,
    4360), (-1516, 4088, -9005)), 2, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0129 : BasePool := (.node gPool8p87_pool87_part_0127
    gPool8p87_pool87_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0130 : BasePool := (.leaf ⟨((-1555, 1768, 9724), (-8840,
    -4651, -568), (4420, -8680, 2285)), 4, 5, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0131 : BasePool := (.leaf ⟨((-3205, 580, 9460), (-8620,
    3973,
    -3164), (-3940, -9164, -773)), 4, 6, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0132 : BasePool := (.node gPool8p87_pool87_part_0130
    gPool8p87_pool87_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0133 : BasePool := (.node gPool8p87_pool87_part_0129
    gPool8p87_pool87_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0134 : BasePool := (.leaf ⟨((-6835, 620, 7280),
    (5228, 7379, 4280), (-5104, 6728, -5365)), 1, 1, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0135 : BasePool := (.leaf ⟨((8845, -3364, 3248), (3620,
    9325, -200), (-2960, 1352, 9461)), 4, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0136 : BasePool := (.node gPool8p87_pool87_part_0134
    gPool8p87_pool87_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0137 : BasePool := (.leaf ⟨((-1595, -6380, 7540),
    (7220, -5965, -3520), (6740, 4880, 5555)), 1, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0138 : BasePool := (.leaf ⟨((-6345, 162, 7734), (-5130,
    -7575, -4050), (5790, -6534, 4887)), 0, 6, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0139 : BasePool := (.node gPool8p87_pool87_part_0137
    gPool8p87_pool87_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0140 : BasePool := (.node gPool8p87_pool87_part_0136
    gPool8p87_pool87_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0141 : BasePool := (.node gPool8p87_pool87_part_0133
    gPool8p87_pool87_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0142 : BasePool := (.leaf ⟨((7829,
    -5872, -2080), (-6160, -7795, -1180), (-928, 2204, -9715)), 1, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0143 : BasePool := (.leaf ⟨((-7501,
    -3532, 5600), (-5300, 8275, -1880), (-3968, -4376, -8075)), 1, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0144 : BasePool := (.node gPool8p87_pool87_part_0142
    gPool8p87_pool87_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0145 : BasePool := (.leaf ⟨((-9275, -164, 3748), (-620,
    9925, -1100), (-3700, -1252, -9211)), 1, 5, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0146 : BasePool := (.leaf ⟨((1595, 2204, -9628), (-7220,
    -6395, -2660), (-6740, 7372, 571)), 1, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0147 : BasePool := (.node gPool8p87_pool87_part_0145
    gPool8p87_pool87_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0148 : BasePool := (.node gPool8p87_pool87_part_0144
    gPool8p87_pool87_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0149 : BasePool := (.leaf ⟨((-4525, -4276, 7832), (2380,
    7885, 5680), (-8600, 4432, -2549)), 1, 5, 23,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0150 : BasePool := (.leaf ⟨((1547, -304, 9880), (-304,
    -9997, -260), (9880, -260, -1555)), 2, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0151 : BasePool := (.node gPool8p87_pool87_part_0149
    gPool8p87_pool87_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0152 : BasePool := (.leaf ⟨((-595, 4940, 8680), (-7028,
    5971, -3880), (-7096, -6328, 3115)), 2, 1, 20,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0153 : BasePool := (.leaf ⟨((-7795, 6272, 4), (-4640,
    -5771,
    6728), (4220, 5240, 7405)), 2, 6, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0154 : BasePool := (.node gPool8p87_pool87_part_0152
    gPool8p87_pool87_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0155 : BasePool := (.node gPool8p87_pool87_part_0151
    gPool8p87_pool87_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0156 : BasePool := (.node gPool8p87_pool87_part_0148
    gPool8p87_pool87_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0157 : BasePool := (.node gPool8p87_pool87_part_0141
    gPool8p87_pool87_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0158 : BasePool := (.leaf ⟨((-2995, 4652, -8336), (-9260,
    -3539, 1352), (-2320, 8120,
    5365)), 2, 6, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0159 : BasePool := (.leaf ⟨((-2821, -7172, 6380), (9460,
    -3205, 580), (1628, 6196, 7685)),
    3, 4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0160 : BasePool := (.node gPool8p87_pool87_part_0158
    gPool8p87_pool87_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0161 : BasePool := (.leaf ⟨((-1555, -7748, 6136), (-8060,
    4589, 3752), (-5720, -4360,
    -6955)), 4, 5, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0162 : BasePool := (.leaf ⟨((-9605, -2764, 452), (-2780,
    9605, -340), (-340, -452,
    -9989)), 4, 6, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0163 : BasePool := (.node gPool8p87_pool87_part_0161
    gPool8p87_pool87_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0164 : BasePool := (.node gPool8p87_pool87_part_0160
    gPool8p87_pool87_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0165 : BasePool := (.leaf ⟨((-7795, 5788, 2416), (-2660,
    -6541, 7088),
    (5680, 4880, 6635)), 4, 6, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0166 : BasePool := (.leaf ⟨((9515, -280, 3080), (-2632,
    4499, 8540), (-1624,
    -8932, 4205)), 1, 1, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0167 : BasePool := (.node gPool8p87_pool87_part_0165
    gPool8p87_pool87_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0168 : BasePool := (.leaf ⟨((-5771, 928, -8120), (-4640,
    -8555, 2320),
    (-6728, 5104, 5365)), 1, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0169 : BasePool := (.leaf ⟨((3245, -7540, 5720), (7540,
    -1595, -6380), (5720,
    6380, 5165)), 1, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0170 : BasePool := (.node gPool8p87_pool87_part_0168
    gPool8p87_pool87_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0171 : BasePool := (.node gPool8p87_pool87_part_0167
    gPool8p87_pool87_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0172 : BasePool := (.node gPool8p87_pool87_part_0164
    gPool8p87_pool87_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0173 : BasePool := (.leaf ⟨((-1555, -9640, 2180), (3560,
    -2605, -8980), (9220, -620, 3835)), 1, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0174 : BasePool := (.leaf ⟨((-245, -4280, -9040), (8120,
    -5365,
    2320), (-5840, -7280, 3605)), 2, 0, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0175 : BasePool := (.node gPool8p87_pool87_part_0173
    gPool8p87_pool87_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0176 : BasePool := (.leaf ⟨((-5193, -3090, -7974), (7626,
    -5895, -2682), (-3870, -7470, 5415)), 0, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0177 : BasePool := (.leaf ⟨((5895, -2430, -7710), (4122,
    -7305, 5454), (-6954, -6390, -3303)), 0, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0178 : BasePool := (.node gPool8p87_pool87_part_0176
    gPool8p87_pool87_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0179 : BasePool := (.node gPool8p87_pool87_part_0175
    gPool8p87_pool87_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0180 : BasePool := (.leaf ⟨((-1287, -3630,
    -9234), (-5034, -7785, 3762), (-8550, 5130, -825)), 0, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0181 : BasePool := (.leaf ⟨((-3225, 5166,
    -7938), (-9450, -2313, 2334), (-630, 8250, 5625)), 0, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0182 : BasePool := (.node gPool8p87_pool87_part_0180
    gPool8p87_pool87_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0183 : BasePool := (.leaf ⟨((9101, 3440,
    -2332), (2768, -9205, -2776), (-3100, 1880, -9325)), 1, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0184 : BasePool := (.leaf ⟨((235, -1280,
    -9920), (8704, 4915, -428), (4928, -8620, 1229)), 1, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0185 : BasePool := (.node gPool8p87_pool87_part_0183
    gPool8p87_pool87_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0186 : BasePool := (.node gPool8p87_pool87_part_0182
    gPool8p87_pool87_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0187 : BasePool := (.node gPool8p87_pool87_part_0179
    gPool8p87_pool87_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0188 : BasePool := (.node gPool8p87_pool87_part_0172
    gPool8p87_pool87_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0189 : BasePool := (.node gPool8p87_pool87_part_0157
    gPool8p87_pool87_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0190 : BasePool := (.leaf ⟨((-6061, -7540, 2552), (-7948,
    5555, -2464), (440, -3520, -9355)), 1, 2,
    8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0191 : BasePool := (.leaf ⟨((7987, -2000, -5684), (5840,
    245, 8120), (-1484, -9800, 1363)), 1, 2, 11,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0192 : BasePool := (.node gPool8p87_pool87_part_0190
    gPool8p87_pool87_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0193 : BasePool := (.leaf ⟨((-5075, -620, -8600), (-8236,
    -2605, 5048), (-2552, 9640, 811)), 1, 3, 2,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0194 : BasePool := (.leaf ⟨((2675, -5380, 8000), (1796,
    8435, 5072), (-9472, 80, 3221)), 1, 3, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0195 : BasePool := (.node gPool8p87_pool87_part_0193
    gPool8p87_pool87_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0196 : BasePool := (.node gPool8p87_pool87_part_0192
    gPool8p87_pool87_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0197 : BasePool := (.leaf ⟨((-6733, 944, 7340), (-3056,
    8683, -3920), (-6740, -4880, -5555)), 1, 4,
    13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0198 : BasePool := (.leaf ⟨((-2197, -5104, -8320),
    (-9104,
    4147, -140), (3520, 7540, -5555)), 1, 4, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0199 : BasePool := (.node gPool8p87_pool87_part_0197
    gPool8p87_pool87_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0200 : BasePool := (.leaf ⟨((-595, 1460, -9880), (-9908,
    -1331, 400), (-1256, 9808, 1525)), 1, 4, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0201 : BasePool := (.leaf ⟨((-7685, 3364, 5452), (-4820,
    -8645, -1460), (4220, -3748, 8261)), 1, 5, 4,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0202 : BasePool := (.node gPool8p87_pool87_part_0200
    gPool8p87_pool87_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0203 : BasePool := (.node gPool8p87_pool87_part_0199
    gPool8p87_pool87_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0204 : BasePool := (.node gPool8p87_pool87_part_0196
    gPool8p87_pool87_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0205 : BasePool := (.leaf ⟨((-4165, 1844, -8908), (-1180,
    9605, 2540), (9020, 2108,
    -3781)), 1, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0206 : BasePool := (.leaf ⟨((-8435, -4256, 3292), (4480,
    -2165, 8680), (-2980, 8792,
    3731)), 1, 5, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0207 : BasePool := (.node gPool8p87_pool87_part_0205
    gPool8p87_pool87_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0208 : BasePool := (.leaf ⟨((1165, 3004, 9472), (-5180,
    -7955, 3160), (8480,
    -5272, 629)), 1, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0209 : BasePool := (.leaf ⟨((8845, 3364, -3248), (2780,
    1805, 9440), (3760, -9248,
    661)), 1, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0210 : BasePool := (.node gPool8p87_pool87_part_0208
    gPool8p87_pool87_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0211 : BasePool := (.node gPool8p87_pool87_part_0207
    gPool8p87_pool87_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0212 : BasePool := (.leaf ⟨((2125, -1676, -9632), (5620,
    8275, -200),
    (8000, -5368, 2699)), 1, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0213 : BasePool := (.leaf ⟨((4915, 6196, -6128), (7220,
    -6835, -1120), (-4880,
    -3872, -7829)), 1, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0214 : BasePool := (.node gPool8p87_pool87_part_0212
    gPool8p87_pool87_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0215 : BasePool := (.leaf ⟨((2005, -5720, 7960), (200,
    8147,
    5804), (-9800,
    -1004, 1747)), 1, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0216 : BasePool := (.leaf ⟨((6395, 2204, -7372), (7220,
    1595, 6740), (2660, -9628,
    -571)), 1, 6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0217 : BasePool := (.node gPool8p87_pool87_part_0215
    gPool8p87_pool87_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0218 : BasePool := (.node gPool8p87_pool87_part_0214
    gPool8p87_pool87_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0219 : BasePool := (.node gPool8p87_pool87_part_0211
    gPool8p87_pool87_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0220 : BasePool := (.node gPool8p87_pool87_part_0204
    gPool8p87_pool87_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0221 : BasePool := (.leaf ⟨((-2605, 1772, -9496), (6740,
    7379, -472), (6920, -6520, -3115)), 1, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0222 : BasePool := (.leaf ⟨((-3445, 6080, 7160), (-8480,
    1267,
    -5156), (-4040, -7844, 4717)), 1, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0223 : BasePool := (.node gPool8p87_pool87_part_0221
    gPool8p87_pool87_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0224 : BasePool := (.leaf ⟨((-2765, 8848, -3764), (3920,
    -2539, -8848), (-8780, -3920, -2765)), 1, 6, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0225 : BasePool := (.leaf ⟨((595, 4168, 9076), (-9160,
    3851, -1168), (-3980, -8240, 4045)), 1, 6, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0226 : BasePool := (.node gPool8p87_pool87_part_0224
    gPool8p87_pool87_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0227 : BasePool := (.node gPool8p87_pool87_part_0223
    gPool8p87_pool87_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0228 : BasePool := (.leaf ⟨((-3661, 8180,
    -4448), (-7052, 685, 7064), (6080, 5720, 5515)), 2, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0229 : BasePool := (.leaf ⟨((-8077, 1280, 5764),
    (1760, 9845, 280), (-5636, 1240, -8173)), 2, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0230 : BasePool := (.node gPool8p87_pool87_part_0228
    gPool8p87_pool87_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0231 : BasePool := (.leaf ⟨((4525, 2380, 8600),
    (-4276, -7885, 4432), (7832, -5680, -2549)), 2, 2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0232 : BasePool := (.leaf ⟨((-8459, -3440, 4088),
    (-3088, 9395, 1516), (-4360, 20, -9005)), 2, 2, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0233 : BasePool := (.node gPool8p87_pool87_part_0231
    gPool8p87_pool87_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0234 : BasePool := (.node gPool8p87_pool87_part_0230
    gPool8p87_pool87_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0235 : BasePool := (.node gPool8p87_pool87_part_0227
    gPool8p87_pool87_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0236 : BasePool := (.leaf ⟨((-109, -3100, -9512), (-2012,
    9325, -3016), (9800, 1880, -725)), 2, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0237 : BasePool := (.leaf ⟨((-1363, 9800, -1484), (-8120,
    -245, 5840), (5684, 2000, 7987)), 2, 2, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0238 : BasePool := (.node gPool8p87_pool87_part_0236
    gPool8p87_pool87_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0239 : BasePool := (.leaf ⟨((9901, 1420, -232), (-332,
    685,
    -9976), (-1400, 9880, 725)), 2, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0240 : BasePool := (.leaf ⟨((2387,
    -3700, -8984), (-9460, -2995, -1280), (-2216, 8800, -4213)), 2, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0241 : BasePool := (.node gPool8p87_pool87_part_0239
    gPool8p87_pool87_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0242 : BasePool := (.node gPool8p87_pool87_part_0238
    gPool8p87_pool87_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0243 : BasePool := (.leaf ⟨((5075, 7880, -3500), (8584,
    -4235, 2912), (812, -4480, -8909)), 2, 2, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0244 : BasePool := (.leaf ⟨((-325, 6380, -7700), (484,
    -7685, -6388), (-9988, -580, -59)), 2, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0245 : BasePool := (.node gPool8p87_pool87_part_0243
    gPool8p87_pool87_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0246 : BasePool := (.leaf ⟨((-1861, 8660, -4652), (452,
    4805, 8764), (9820, 1420, -1285)), 2, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0247 : BasePool := (.leaf ⟨((-725,
    -1880, 9800), (-3016, -9325, -2012), (9512, -3100, 109)), 2, 3, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0248 : BasePool := (.node gPool8p87_pool87_part_0246
    gPool8p87_pool87_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0249 : BasePool := (.node gPool8p87_pool87_part_0245
    gPool8p87_pool87_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0250 : BasePool := (.node gPool8p87_pool87_part_0242
    gPool8p87_pool87_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0251 : BasePool := (.node gPool8p87_pool87_part_0235
    gPool8p87_pool87_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0252 : BasePool := (.node gPool8p87_pool87_part_0220
    gPool8p87_pool87_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0253 : BasePool := (.node gPool8p87_pool87_part_0189
    gPool8p87_pool87_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0254 : BasePool := (.node gPool8p87_pool87_part_0126
    gPool8p87_pool87_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0255 : BasePool := (.leaf ⟨((-3245, -8180, 4760), (8756,
    -685, 4792), (-3592,
    5720, 7381)), 2, 3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0256 : BasePool := (.leaf ⟨((4147, -1940, -8896), (-6380,
    6355, -4360), (6496, 7480,
    1397)), 2, 3, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0257 : BasePool := (.node gPool8p87_pool87_part_0255
    gPool8p87_pool87_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0258 : BasePool := (.leaf ⟨((-6955, 680, -7160), (-56,
    -9965, -892), (-7192, -580,
    6931)), 2, 3, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0259 : BasePool := (.leaf ⟨((-4843, 7424, -4640), (2176,
    6157, 7580), (8480, 2660,
    -4595)), 2, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0260 : BasePool := (.node gPool8p87_pool87_part_0258
    gPool8p87_pool87_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0261 : BasePool := (.node gPool8p87_pool87_part_0257
    gPool8p87_pool87_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0262 : BasePool := (.leaf ⟨((-2285, 8680, -4420), (-568,
    -4651, -8840),
    (-9724, -1768, 1555)), 2, 4, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0263 : BasePool := (.leaf ⟨((8819, -892, -4640), (-2180,
    -9485, -2320),
    (-4192, 3056, -8555)), 2, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0264 : BasePool := (.node gPool8p87_pool87_part_0262
    gPool8p87_pool87_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0265 : BasePool := (.leaf ⟨((-4883, -2456, -8380),
    (-8456,
    -1067,
    5240), (-2180, 9640, -1555)), 2, 4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0266 : BasePool := (.leaf ⟨((3115, 9496, -472), (6920,
    -2605, -6740),
    (-6520, 1772, -7379)), 2, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0267 : BasePool := (.node gPool8p87_pool87_part_0265
    gPool8p87_pool87_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0268 : BasePool := (.node gPool8p87_pool87_part_0264
    gPool8p87_pool87_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0269 : BasePool := (.node gPool8p87_pool87_part_0261
    gPool8p87_pool87_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0270 : BasePool := (.leaf ⟨((9205, -2384, -3112),
    (2320, 9715, -580), (3160, -188, 9491)), 2, 5, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0271 : BasePool := (.leaf ⟨((6835, -5228, -5104), (620,
    7379, -6728), (7280, 4280, 5365)), 2, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0272 : BasePool := (.node gPool8p87_pool87_part_0270
    gPool8p87_pool87_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0273 : BasePool := (.leaf ⟨((365, -8488, 5284), (6280,
    4309, 6488), (-7780, 3080, 5485)), 2, 6, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0274 : BasePool := (.leaf ⟨((7163, -980, -6916), (4060,
    8645,
    2980), (5684, -4940, 6587)), 3, 2, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0275 : BasePool := (.node gPool8p87_pool87_part_0273
    gPool8p87_pool87_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0276 : BasePool := (.node gPool8p87_pool87_part_0272
    gPool8p87_pool87_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0277 : BasePool := (.leaf ⟨((965, 5380, -8380),
    (-4684, 7675, 4388), (8788, 3500, 3259)), 3, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0278 : BasePool := (.leaf ⟨((6293, -3440, -6976), (-2320,
    -9395, 2540), (-7424, 20, -6707)), 3, 2, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0279 : BasePool := (.node gPool8p87_pool87_part_0277
    gPool8p87_pool87_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0280 : BasePool := (.leaf ⟨((-7853, -6040, 1396),
    (-200, -2005, -9800), (6196, -7720, 1453)), 3, 2, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0281 : BasePool := (.leaf ⟨((8491, 4760, -2312),
    (2312, 595, 9716), (4760, -8780, -595)), 3, 2, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0282 : BasePool := (.node gPool8p87_pool87_part_0280
    gPool8p87_pool87_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0283 : BasePool := (.node gPool8p87_pool87_part_0279
    gPool8p87_pool87_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0284 : BasePool := (.node gPool8p87_pool87_part_0276
    gPool8p87_pool87_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0285 : BasePool := (.node gPool8p87_pool87_part_0269
    gPool8p87_pool87_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0286 : BasePool := (.leaf ⟨((-4757, 1760, -8624), (8800,
    755, -4700), (-176, -9820, -1907)), 3, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0287 : BasePool := (.leaf ⟨((-4235, 5120, 7480), (3616,
    8525, -3788), (-8312, 1100, -5459)), 3, 3, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0288 : BasePool := (.node gPool8p87_pool87_part_0286
    gPool8p87_pool87_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0289 : BasePool := (.leaf ⟨((-6443, -7480, 1624), (680,
    1555, 9860), (-7624, 6460, -493)), 3, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0290 : BasePool := (.leaf ⟨((-3973, 580, 9164), (-8620,
    3205, -3940), (-3164, -9460, -773)), 3, 3, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0291 : BasePool := (.node gPool8p87_pool87_part_0289
    gPool8p87_pool87_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0292 : BasePool := (.node gPool8p87_pool87_part_0288
    gPool8p87_pool87_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0293 : BasePool := (.leaf ⟨((-5165, 5720, -6380), (8536,
    4085, -3248), (748, -7120, -6989)), 3, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0294 : BasePool := (.leaf ⟨((2059, -5800, 7888), (5288,
    -6125, -5884), (8240, 5380, 1805)), 3, 3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0295 : BasePool := (.node gPool8p87_pool87_part_0293
    gPool8p87_pool87_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0296 : BasePool := (.leaf ⟨((7547, -2180, -6196), (-1460,
    8645, -4820), (6404, 4540, 6203)), 3, 3, 21,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0297 : BasePool := (.leaf ⟨((5621, -5528, -6160), (-280,
    7315, -6820), (8272, 4004, 3955)), 3, 4, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0298 : BasePool := (.node gPool8p87_pool87_part_0296
    gPool8p87_pool87_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0299 : BasePool := (.node gPool8p87_pool87_part_0295
    gPool8p87_pool87_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0300 : BasePool := (.node gPool8p87_pool87_part_0292
    gPool8p87_pool87_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0301 : BasePool := (.leaf ⟨((4717, 7844, -4040), (-5156,
    -1267, -8480), (-7160, 6080,
    3445)), 3, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0302 : BasePool := (.leaf ⟨((365, -9320, 3620), (-9992,
    -469, -200), (356, -3608, -9325)),
    3, 4, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0303 : BasePool := (.node gPool8p87_pool87_part_0301
    gPool8p87_pool87_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0304 : BasePool := (.leaf ⟨((-725, -5800, -8120), (-8968,
    3949, -2020), (4376, 7132,
    -5485)), 3, 4, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0305 : BasePool := (.leaf ⟨((3475, 200, -9380), (1112,
    -9941, 200), (-9316, -1112,
    -3475)), 3, 4, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0306 : BasePool := (.node gPool8p87_pool87_part_0304
    gPool8p87_pool87_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0307 : BasePool := (.node gPool8p87_pool87_part_0303
    gPool8p87_pool87_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0308 : BasePool := (.leaf ⟨((7085, -5288, -4684), (-4280,
    -8491, 3112),
    (-5620, -200, -8275)), 3, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0309 : BasePool := (.leaf ⟨((4885, -3424, 8032), (2080,
    9395, 2740), (-8480,
    332, 5299)), 3, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0310 : BasePool := (.node gPool8p87_pool87_part_0308
    gPool8p87_pool87_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0311 : BasePool := (.leaf ⟨((-3205, 3940, -8620), (-9460,
    -773, 3164), (580,
    9164, 3973)), 3, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0312 : BasePool := (.leaf ⟨((395, -9176, 3968), (8680,
    2285,
    4420), (-4960, 3268,
    8051)), 3, 6, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0313 : BasePool := (.node gPool8p87_pool87_part_0311
    gPool8p87_pool87_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0314 : BasePool := (.node gPool8p87_pool87_part_0310
    gPool8p87_pool87_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0315 : BasePool := (.node gPool8p87_pool87_part_0307
    gPool8p87_pool87_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0316 : BasePool := (.node gPool8p87_pool87_part_0300
    gPool8p87_pool87_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0317 : BasePool := (.node gPool8p87_pool87_part_0285
    gPool8p87_pool87_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0318 : BasePool := (.leaf ⟨((-2885, 20, -9580),
    (-9404, -1915, 2828), (-1828, 9820, 571)), 4, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0319 : BasePool := (.leaf ⟨((-9043, -3980, 1576),
    (-1460, -595, -9880), (4024, -9160, -43)), 4, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0320 : BasePool := (.node gPool8p87_pool87_part_0318
    gPool8p87_pool87_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0321 : BasePool := (.leaf ⟨((-2773, 6520,
    -7064), (-7400, 3245, 5900), (6136, 6860, 3923)), 4, 2, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0322 : BasePool := (.leaf ⟨((-7181, -6940, 608),
    (-4892, 5645, 6656), (-4960, 4480, -7445)), 4, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0323 : BasePool := (.node gPool8p87_pool87_part_0321
    gPool8p87_pool87_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0324 : BasePool := (.node gPool8p87_pool87_part_0320
    gPool8p87_pool87_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0325 : BasePool := (.leaf ⟨((7885,
    -2380, -5680), (4276, -4525, 7832), (-4432, -8600, -2549)), 4, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0326 : BasePool := (.leaf ⟨((8341,
    -640, -5488), (-5312, 1805, -8284), (1520, 9820, 1165)), 4, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0327 : BasePool := (.node gPool8p87_pool87_part_0325
    gPool8p87_pool87_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0328 : BasePool := (.leaf ⟨((4717,
    4040, 7844), (-7160, -3445, 6080), (5156, -8480, 1267)), 4, 3, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0329 : BasePool := (.leaf ⟨((8693, 3760,
    -3224), (-2320, 8845, 4060), (4376, -2780, 8557)), 4, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0330 : BasePool := (.node gPool8p87_pool87_part_0328
    gPool8p87_pool87_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0331 : BasePool := (.node gPool8p87_pool87_part_0327
    gPool8p87_pool87_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0332 : BasePool := (.node gPool8p87_pool87_part_0324
    gPool8p87_pool87_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0333 : BasePool := (.leaf ⟨((1915, -9220, 3380), (5876,
    3835, 7132), (-7868, 620, 6149)), 4, 3, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0334 : BasePool := (.leaf ⟨((1613, -6740, 7216), (8620,
    -2605, -4360), (4816, 6920, 5387)), 4, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0335 : BasePool := (.node gPool8p87_pool87_part_0333
    gPool8p87_pool87_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0336 : BasePool := (.leaf ⟨((2797, -8260, 4904), (8380,
    4595, 2960), (-4696, 3280, 8203)), 4, 3, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0337 : BasePool := (.leaf ⟨((-6035, 2780, -7480), (7388,
    5491, -3920), (3016, -7888, -5365)), 4, 4, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0338 : BasePool := (.node gPool8p87_pool87_part_0336
    gPool8p87_pool87_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0339 : BasePool := (.node gPool8p87_pool87_part_0335
    gPool8p87_pool87_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0340 : BasePool := (.leaf ⟨((4819, 3308, 8120), (2540,
    -9395, 2320), (8392, 944, -5365)), 4, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0341 : BasePool := (.leaf ⟨((7955, 4360, -4220), (-4088,
    -1291, -9040), (-4484, 8912, 755)), 4, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0342 : BasePool := (.node gPool8p87_pool87_part_0340
    gPool8p87_pool87_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0343 : BasePool := (.leaf ⟨((-6835, -7220, 1120), (5452,
    -6061, -5800), (4864, -3352, 8075)), 4, 4, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0344 : BasePool := (.leaf ⟨((77, -1136, 9940), (-1136,
    -9877, -1120), (9940, -1120, -205)), 4, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0345 : BasePool := (.node gPool8p87_pool87_part_0343
    gPool8p87_pool87_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0346 : BasePool := (.node gPool8p87_pool87_part_0342
    gPool8p87_pool87_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0347 : BasePool := (.node gPool8p87_pool87_part_0339
    gPool8p87_pool87_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0348 : BasePool := (.node gPool8p87_pool87_part_0332
    gPool8p87_pool87_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0349 : BasePool := (.leaf ⟨((3643, 6476, -6700), (4676,
    -7493, -4700), (-8060, -1420,
    -5755)), 4, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0350 : BasePool := (.leaf ⟨((3923, 6136, -6860), (-7064,
    -2773, -6520), (-5900, 7400,
    3245)), 4, 4, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0351 : BasePool := (.node gPool8p87_pool87_part_0349
    gPool8p87_pool87_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0352 : BasePool := (.leaf ⟨((3323, 9436, -140), (4564,
    -1477, 8780), (8260, -2980,
    -4795)), 4, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0353 : BasePool := (.leaf ⟨((-8645, -4540, 2180), (52,
    -4411, -8980), (5036, -7748,
    3835)), 4, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0354 : BasePool := (.node gPool8p87_pool87_part_0352
    gPool8p87_pool87_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0355 : BasePool := (.node gPool8p87_pool87_part_0351
    gPool8p87_pool87_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0356 : BasePool := (.leaf ⟨((-1453, -3896, 9100), (9304,
    2603, 2600),
    (-3380, 8840, 3245)), 4, 4, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0357 : BasePool := (.leaf ⟨((-2005, -200, -9800), (-6040,
    -7853, 1396),
    (-7720, 6196, 1453)), 4, 5, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0358 : BasePool := (.node gPool8p87_pool87_part_0356
    gPool8p87_pool87_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0359 : BasePool := (.leaf ⟨((4085, -2264, 8848), (-7720,
    -6035,
    2020), (4880, -7652, -4211)), 4, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0360 : BasePool := (.leaf ⟨((-3205, 6196, -7172), (-580,
    -7685,
    -6380), (-9460, -1628, 2821)), 4, 5, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0361 : BasePool := (.node gPool8p87_pool87_part_0359
    gPool8p87_pool87_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0362 : BasePool := (.node gPool8p87_pool87_part_0358
    gPool8p87_pool87_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0363 : BasePool := (.node gPool8p87_pool87_part_0355
    gPool8p87_pool87_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0364 : BasePool := (.leaf ⟨((7445, -608,
    -6656), (4960, 7181, 4892), (4480, -6940, 5645)), 4, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0365 : BasePool := (.leaf ⟨((-5075, 2552, -8236),
    (-200, -9589, -2848), (-8620, -1280, 4915)), 4, 6, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0366 : BasePool := (.node gPool8p87_pool87_part_0364
    gPool8p87_pool87_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0367 : BasePool := (.leaf ⟨((5125, 8396,
    -1828), (5380, -4795, -6940), (-6700, 2572, -6971)), 4, 6, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0368 : BasePool := (.leaf ⟨((-729, 2430,
    -9678), (-90, -9705, -2430), (-9978, -90, 729)), 0, 3, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0369 : BasePool := (.node gPool8p87_pool87_part_0367
    gPool8p87_pool87_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0370 : BasePool := (.node gPool8p87_pool87_part_0366
    gPool8p87_pool87_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0371 : BasePool := (.leaf ⟨((2059, -4880, 8488), (7888,
    5965, 1516), (-5800, 6380, 5075)), 1, 3, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0372 : BasePool := (.leaf ⟨((-5075, -200, -8620), (-7192,
    -5419, 4360), (-4756, 8408, 2605)), 2, 4, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0373 : BasePool := (.node gPool8p87_pool87_part_0371
    gPool8p87_pool87_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0374 : BasePool := (.leaf ⟨((5675, 1400, -8120), (3752,
    8339, 4060), (7336, -5348, 4205)), 2, 4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0375 : BasePool := (.leaf ⟨((-8315, 1420, -5380), (-668,
    9349, 3500), (5524, 3268, -7675)), 2, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0376 : BasePool := (.node gPool8p87_pool87_part_0374
    gPool8p87_pool87_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0377 : BasePool := (.node gPool8p87_pool87_part_0373
    gPool8p87_pool87_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0378 : BasePool := (.node gPool8p87_pool87_part_0370
    gPool8p87_pool87_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0379 : BasePool := (.node gPool8p87_pool87_part_0363
    gPool8p87_pool87_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0380 : BasePool := (.node gPool8p87_pool87_part_0348
    gPool8p87_pool87_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0381 : BasePool := (.node gPool8p87_pool87_part_0317
    gPool8p87_pool87_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0382 : BasePool := (.leaf ⟨((-7675, 5300, -3620), (892,
    6469, 7580), (6356,
    5492, -5435)), 2, 4, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0383 : BasePool := (.leaf ⟨((5365, 3016, -7888), (7480,
    -6035, 2780), (-3920, -7388,
    -5491)), 2, 6, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0384 : BasePool := (.node gPool8p87_pool87_part_0382
    gPool8p87_pool87_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0385 : BasePool := (.leaf ⟨((-1595, -7540, -6380),
    (-9820,
    517, 1844), (-1060,
    6556, -7483)), 3, 6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0386 : BasePool := (.leaf ⟨((-725, -3016, -9512), (-1880,
    -9325, 3100), (-9800,
    2012, 109)), 3, 6, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0387 : BasePool := (.node gPool8p87_pool87_part_0385
    gPool8p87_pool87_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0388 : BasePool := (.node gPool8p87_pool87_part_0384
    gPool8p87_pool87_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0389 : BasePool := (.leaf ⟨((-3445, -8480, 4040), (6080,
    1267, 7844),
    (-7160, 5156, 4717)), 3, 6, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0390 : BasePool := (.leaf ⟨((-5555, 4880, 6740), (8144,
    1525, 5608), (1708,
    8600, -4819)), 4, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0391 : BasePool := (.node gPool8p87_pool87_part_0389
    gPool8p87_pool87_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0392 : BasePool := (.leaf ⟨((8645, -2324, 4468), (2980,
    -4795, -8260),
    (4060, 8468, -3451)), 4, 5, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0393 : BasePool := (.leaf ⟨((8725, 3248, -3664), (-400,
    -6989, -7148),
    (-4880, 6380, -5965)), 4, 6, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0394 : BasePool := (.node gPool8p87_pool87_part_0392
    gPool8p87_pool87_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0395 : BasePool := (.node gPool8p87_pool87_part_0391
    gPool8p87_pool87_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0396 : BasePool := (.node gPool8p87_pool87_part_0388
    gPool8p87_pool87_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0397 : BasePool := (.leaf ⟨((595, 4940, -8680),
    (-8780, 4403, 1904), (4760, 7504, 4597)), 4, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0398 : BasePool := (.leaf ⟨((-2675, -9472, 1796), (8000,
    -3221, -5072), (5380, 80, 8435)), 4, 6, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0399 : BasePool := (.node gPool8p87_pool87_part_0397
    gPool8p87_pool87_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0400 : BasePool := (.leaf ⟨((8845, 4540, 1120), (-4292,
    6931, 5800), (1856, -5608, 8075)), 1, 4, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0401 : BasePool := (.leaf ⟨((-661, 3248, -9440), (3760,
    8845,
    2780), (9248, -3364, -1805)), 2, 4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0402 : BasePool := (.node gPool8p87_pool87_part_0400
    gPool8p87_pool87_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0403 : BasePool := (.node gPool8p87_pool87_part_0399
    gPool8p87_pool87_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0404 : BasePool := (.leaf ⟨((2125, -3028, -9296),
    (6700, 7379, -872), (7120, -6040, 3595)), 3, 6, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0405 : BasePool := (.leaf ⟨((-2675, 8000, -5380), (928,
    5771, 8120), (9596, 1672, -2285)), 4, 4, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0406 : BasePool := (.node gPool8p87_pool87_part_0404
    gPool8p87_pool87_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0407 : BasePool := (.leaf ⟨((9275, 3700, -620), (892,
    -3781, -9220), (-3644, 8492, -3835)), 4, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0408 : BasePool := (.leaf ⟨((-4235, -8992, -1144),
    (-5120,
    1331, 8492), (-7480, 4180, -5165)), 4, 6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0409 : BasePool := (.node gPool8p87_pool87_part_0407
    gPool8p87_pool87_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0410 : BasePool := (.node gPool8p87_pool87_part_0406
    gPool8p87_pool87_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0411 : BasePool := (.node gPool8p87_pool87_part_0403
    gPool8p87_pool87_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0412 : BasePool := (.node gPool8p87_pool87_part_0396
    gPool8p87_pool87_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0413 : BasePool := (.leaf ⟨((-7955, 4484, 4088), (-4220,
    755, -9040), (-4360, -8912, 1291)), 4, 6, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0414 : BasePool := (.leaf ⟨((-1595, -7540, -6380), (6740,
    -5555, 4880), (-7220, -3520, 5965)), 3, 0, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0415 : BasePool := (.node gPool8p87_pool87_part_0413
    gPool8p87_pool87_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0416 : BasePool := (.leaf ⟨((-2995, -2320, 9260), (-8336,
    5365, -1352), (-4652, -8120, -3539)), 1, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0417 : BasePool := (.leaf ⟨((8635, 4364, -2548), (2780,
    -8315, -4820), (-4220, 3452, -8389)), 4, 5, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0418 : BasePool := (.node gPool8p87_pool87_part_0416
    gPool8p87_pool87_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0419 : BasePool := (.node gPool8p87_pool87_part_0415
    gPool8p87_pool87_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0420 : BasePool := (.leaf ⟨((-3115, -4088, 8584), (8680,
    -4909, 812), (3880, 7700, 5075)), 4, 6,
    11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0421 : BasePool := (.leaf ⟨((-7283, 1660, -6656), (5380,
    7405, -4040), (4256, -6520, -6283)), 1, 3, 14,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0422 : BasePool := (.node gPool8p87_pool87_part_0420
    gPool8p87_pool87_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0423 : BasePool := (.leaf ⟨((-3595, 9008, 2456), (560,
    -2419, 9692), (9320, 3620, 365)), 1, 6, 15,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0424 : BasePool := (.leaf ⟨((-955, -6460, 7580), (-6860,
    5947, 4204), (-7220, -4796, -4997)), 1, 6, 21,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0425 : BasePool := (.node gPool8p87_pool87_part_0423
    gPool8p87_pool87_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0426 : BasePool := (.node gPool8p87_pool87_part_0422
    gPool8p87_pool87_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0427 : BasePool := (.node gPool8p87_pool87_part_0419
    gPool8p87_pool87_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0428 : BasePool := (.leaf ⟨((205, 1120, -9940), (1120,
    9877,
    1136), (9940, -1136,
    77)), 2, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0429 : BasePool := (.leaf ⟨((2885, 4180, -8620), (-7676,
    6395, 532), (5732, 6460, 5051)), 3,
    2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0430 : BasePool := (.node gPool8p87_pool87_part_0428
    gPool8p87_pool87_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0431 : BasePool := (.leaf ⟨((-755, -9820, -1760), (9764,
    -365, -2152), (2048, -1880, 9611)),
    3, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0432 : BasePool := (.leaf ⟨((-1805, -5380, 8240), (-9220,
    3853, 496), (-3440, -7504, -5653)), 4, 6,
    13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0433 : BasePool := (.node gPool8p87_pool87_part_0431
    gPool8p87_pool87_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0434 : BasePool := (.node gPool8p87_pool87_part_0430
    gPool8p87_pool87_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0435 : BasePool := (.leaf ⟨((-3725, -4880, -7900),
    (-9104,
    3595, 2072), (1828, 7960,
    -5779)), 2, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0436 : BasePool := (.leaf ⟨((-1861, -8180, -5452),
    (-8452,
    4165, -3364), (5020, 3980,
    -7685)), 3, 3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0437 : BasePool := (.node gPool8p87_pool87_part_0435
    gPool8p87_pool87_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0438 : BasePool := (.leaf ⟨((1925, -9716, -1412), (9380,
    2245, -2660), (2900,
    -812, 9541)), 4, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0439 : BasePool := (.leaf ⟨((-2605, 6740, 6920), (-8620,
    1613, -4816), (-4360, -7216,
    5387)), 1, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0440 : BasePool := (.node gPool8p87_pool87_part_0438
    gPool8p87_pool87_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0441 : BasePool := (.node gPool8p87_pool87_part_0437
    gPool8p87_pool87_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0442 : BasePool := (.node gPool8p87_pool87_part_0434
    gPool8p87_pool87_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0443 : BasePool := (.node gPool8p87_pool87_part_0427
    gPool8p87_pool87_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0444 : BasePool := (.node gPool8p87_pool87_part_0412
    gPool8p87_pool87_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0445 : BasePool := (.leaf ⟨((9995, -304, -328),
    (-80, -8435, 5380), (-440, -5372, -8429)), 1, 6, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0446 : BasePool := (.leaf ⟨((-8855, -3910, -2530),
    (-3910, 3289, 8602), (-2530, 8602, -4439)), 4, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0447 : BasePool := (.node gPool8p87_pool87_part_0445
    gPool8p87_pool87_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0448 : BasePool := (.leaf ⟨((5995, -400,
    -8000), (400, 9995, -200), (8000, -200, 6005)), 3, 0, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0449 : BasePool := (.leaf ⟨((4883, 8456, 2180),
    (2456, 1067, -9640), (-8380, 5240, -1555)), 1, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0450 : BasePool := (.node gPool8p87_pool87_part_0448
    gPool8p87_pool87_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0451 : BasePool := (.node gPool8p87_pool87_part_0447
    gPool8p87_pool87_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0452 : BasePool := (.leaf ⟨((8315,
    2780, -4820), (-2092, -6469, -7340), (-5156, 7108, -4795)), 2, 4, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0453 : BasePool := (.leaf ⟨((-5965,
    3520, 7220), (2176, 9365, -2768), (-7732, -80, -6349)), 3, 3, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0454 : BasePool := (.node gPool8p87_pool87_part_0452
    gPool8p87_pool87_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0455 : BasePool := (.leaf ⟨((6379,
    -4480, -6272), (-6272, 1715, -7604), (4480, 8780, -1715)), 3, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0456 : BasePool := (.leaf ⟨((-7381,
    -5720, -3592), (-4792, 685, 8756), (-4760, 8180, -3245)), 3, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0457 : BasePool := (.node gPool8p87_pool87_part_0455
    gPool8p87_pool87_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0458 : BasePool := (.node gPool8p87_pool87_part_0454
    gPool8p87_pool87_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0459 : BasePool := (.node gPool8p87_pool87_part_0451
    gPool8p87_pool87_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0460 : BasePool := (.leaf ⟨((8435, -80, -5380), (-5072,
    3221, -8000), (1796, 9472, 2675)), 3, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0461 : BasePool := (.leaf ⟨((-1067, 8456, -5240), (2456,
    -4883, -8380), (-9640, -2180, -1555)), 3, 4, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0462 : BasePool := (.node gPool8p87_pool87_part_0460
    gPool8p87_pool87_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0463 : BasePool := (.leaf ⟨((629, 8128, -5800), (-6560,
    -4045, -6380), (-7528, 4204, 5075)), 3, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0464 : BasePool := (.leaf ⟨((-6349, 5332, 5600), (-2900,
    5075, -8120), (-7168, -6776, -1675)), 3, 4, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0465 : BasePool := (.node gPool8p87_pool87_part_0463
    gPool8p87_pool87_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0466 : BasePool := (.node gPool8p87_pool87_part_0462
    gPool8p87_pool87_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0467 : BasePool := (.leaf ⟨((-8845, 4060, -2320), (4388,
    5491, -7120), (-1616, -7312, -6635)), 3,
    4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0468 : BasePool := (.leaf ⟨((403, 8996, 4360), (-4004,
    -3853, 8320), (9160, -2080, 3445)), 3, 4, 20,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0469 : BasePool := (.node gPool8p87_pool87_part_0467
    gPool8p87_pool87_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0470 : BasePool := (.leaf ⟨((-773, -3940, 9164), (9460,
    -3205, -580), (3164, 8620, 3973)), 4, 3, 14,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0471 : BasePool := (.leaf ⟨((-2765, 8780, 3920), (3764,
    -2765, 8848), (8848, 3920, -2539)), 4, 3, 18,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0472 : BasePool := (.node gPool8p87_pool87_part_0470
    gPool8p87_pool87_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0473 : BasePool := (.node gPool8p87_pool87_part_0469
    gPool8p87_pool87_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0474 : BasePool := (.node gPool8p87_pool87_part_0466
    gPool8p87_pool87_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0475 : BasePool := (.node gPool8p87_pool87_part_0459
    gPool8p87_pool87_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0476 : BasePool := (.leaf ⟨((-7403, -6496, 1760), (-1504,
    4147, 8980),
    (-6560, 6380, -4045)), 4, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0477 : BasePool := (.leaf ⟨((-4235, -5120, 7480), (-8992,
    1331, -4180),
    (1144, -8492, -5165)), 1, 4, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0478 : BasePool := (.node gPool8p87_pool87_part_0476
    gPool8p87_pool87_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0479 : BasePool := (.leaf ⟨((2363, 9716, -340), (-9316,
    2363,
    2780), (2780, -340, 9605)), 1, 4, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0480 : BasePool := (.leaf ⟨((-6989, -2048, 6860), (-4640,
    -6005,
    -6520), (5452, -7736, 3245)), 2, 4, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0481 : BasePool := (.node gPool8p87_pool87_part_0479
    gPool8p87_pool87_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0482 : BasePool := (.node gPool8p87_pool87_part_0478
    gPool8p87_pool87_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0483 : BasePool := (.leaf ⟨((-9211, -1100, 3748),
    (-1252, 9925, -164), (-3700, -620, -9275)), 4, 3, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0484 : BasePool := (.leaf ⟨((4165, 8780, -2380), (8932,
    -3451, 2900), (1724, -3332, -9275)), 4, 4, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0485 : BasePool := (.node gPool8p87_pool87_part_0483
    gPool8p87_pool87_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0486 : BasePool := (.leaf ⟨((8005, -4060, -4420),
    (-2660, 4205, -8680), (5380, 8120, 2285)), 4, 0, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0487 : BasePool := (.leaf ⟨((-9605, -2108, -1844), (2540,
    -3781, -8908), (1180, -9020, 4165)), 1, 5, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0488 : BasePool := (.node gPool8p87_pool87_part_0486
    gPool8p87_pool87_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0489 : BasePool := (.node gPool8p87_pool87_part_0485
    gPool8p87_pool87_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0490 : BasePool := (.node gPool8p87_pool87_part_0482
    gPool8p87_pool87_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0491 : BasePool := (.leaf ⟨((-8203,
    -4696, -3280), (-4904, 2797, 8260), (-2960, 8380, -4595)), 1, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0492 : BasePool := (.leaf ⟨((7675,
    -6356, 892), (3620, 5435, 7580), (-5300, -5492, 6469)), 1, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0493 : BasePool := (.node gPool8p87_pool87_part_0491
    gPool8p87_pool87_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0494 : BasePool := (.leaf ⟨((7445,
    1280, -6560), (-4480, 8243, -3476), (4960, 5524, 6707)), 2, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0495 : BasePool := (.leaf ⟨((-713, -3266,
    -9430), (9890, -1495, -230), (-1334, -9338, 3335)), 2, 4, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0496 : BasePool := (.node gPool8p87_pool87_part_0494
    gPool8p87_pool87_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0497 : BasePool := (.node gPool8p87_pool87_part_0493
    gPool8p87_pool87_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0498 : BasePool := (.leaf ⟨((-2185, 3634, 9062), (-6670,
    -7337, 1334), (7130, -5750, 4025)), 3, 5, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0499 : BasePool := (.leaf ⟨((-3205, 580, -9460), (2020,
    -9715, -1280), (-9260, -2320, 2995)), 3, 0, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0500 : BasePool := (.node gPool8p87_pool87_part_0498
    gPool8p87_pool87_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0501 : BasePool := (.leaf ⟨((9325, 3620, -200), (3100,
    -7675, 5620), (1880, -5300, -8275)), 3, 0, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0502 : BasePool := (.leaf ⟨((-365, -7780, 6280), (-3620,
    -5755, -7340), (9320, -2540, -2605)), 3, 0, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0503 : BasePool := (.node gPool8p87_pool87_part_0501
    gPool8p87_pool87_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0504 : BasePool := (.node gPool8p87_pool87_part_0500
    gPool8p87_pool87_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0505 : BasePool := (.node gPool8p87_pool87_part_0497
    gPool8p87_pool87_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0506 : BasePool := (.node gPool8p87_pool87_part_0490
    gPool8p87_pool87_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0507 : BasePool := (.node gPool8p87_pool87_part_0475
    gPool8p87_pool87_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0508 : BasePool := (.node gPool8p87_pool87_part_0444
    gPool8p87_pool87_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0509 : BasePool := (.node gPool8p87_pool87_part_0381
    gPool8p87_pool87_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p87_pool87_part_0510 : BasePool := (.node gPool8p87_pool87_part_0254
    gPool8p87_pool87_part_0509)

/-- Generated certificate root. -/
noncomputable def pool87 : BasePool := gPool8p87_pool87_part_0510

theorem pool87_ok : poolValid 23 29 dirs23 dirs29 pool87 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
