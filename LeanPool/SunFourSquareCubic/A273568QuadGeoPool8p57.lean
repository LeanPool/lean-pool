/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p57 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool57` for the quad geo pool8p57 case. -/
noncomputable abbrev gPool8p57_pool57_part_0000 : BasePool := (.leaf ⟨((4045, -4288, 8084), (1760,
    -8309, -5288), (8980, 3560, -2605)), 4, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0001 : BasePool := (.leaf ⟨((1555, -7528, 6404), (3560,
    -5621, -7472), (9220, 3440, 1805)), 4, 6, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0002 : BasePool := (.node gPool8p57_pool57_part_0000
    gPool8p57_pool57_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0003 : BasePool := (.leaf ⟨((6125, -1412, -7784),
    (-700, 9709, -2312), (7880, 1960, 5845)), 4, 6, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0004 : BasePool := (.leaf ⟨((-9485, -3136, 548), (1120,
    -1675, 9800), (-2980, 9352, 1939)), 4, 6, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0005 : BasePool := (.node gPool8p57_pool57_part_0003
    gPool8p57_pool57_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0006 : BasePool := (.node gPool8p57_pool57_part_0002
    gPool8p57_pool57_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0007 : BasePool := (.leaf ⟨((-4205, -4060,
    -8120), (4060, -8845, 2320), (-8120, -2320, 5365)), 3, 0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0008 : BasePool := (.leaf ⟨((-6931, 5800,
    -4292), (7192, 5075, -4756), (-580, -6380, -7685)), 4, 3, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0009 : BasePool := (.node gPool8p57_pool57_part_0007
    gPool8p57_pool57_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0010 : BasePool := (.leaf ⟨((7751,
    -1610, -6118), (-1610, 8855, -4370), (6118, 4370, 6601)), 3, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0011 : BasePool := (.leaf ⟨((2185, -2530,
    -9430), (-9614, 1127, -2530), (1702, 9614, -2185)), 4, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0012 : BasePool := (.node gPool8p57_pool57_part_0010
    gPool8p57_pool57_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0013 : BasePool := (.node gPool8p57_pool57_part_0009
    gPool8p57_pool57_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0014 : BasePool := (.node gPool8p57_pool57_part_0006
    gPool8p57_pool57_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0015 : BasePool := (.leaf ⟨((725, 1400, -9880), (-8120,
    -5675, -1400), (-5800, 8120, 725)), 1, 0, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0016 : BasePool := (.leaf ⟨((4805, -1420, -8660), (-5620,
    7085, -4280), (6740, 6920, 2605)), 2, 0, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0017 : BasePool := (.node gPool8p57_pool57_part_0015
    gPool8p57_pool57_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0018 : BasePool := (.leaf ⟨((-1305, -4710, -8730), (7830,
    -5895, 2010), (-6090, -6570, 4455)), 0, 0, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0019 : BasePool := (.leaf ⟨((-5515, -680, -8320), (-5720,
    -6955, 4360), (-6080, 7160, 3445)), 3, 0, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0020 : BasePool := (.node gPool8p57_pool57_part_0018
    gPool8p57_pool57_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0021 : BasePool := (.node gPool8p57_pool57_part_0017
    gPool8p57_pool57_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0022 : BasePool := (.leaf ⟨((-9303, -3546, -990), (450,
    1575, -9870), (3654, -9222, -1305)), 0, 4,
    18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0023 : BasePool := (.leaf ⟨((-4205, 8540, -3080), (4060,
    4805, 7780), (8120, 2020, -5485)), 3, 0, 10,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0024 : BasePool := (.node gPool8p57_pool57_part_0022
    gPool8p57_pool57_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0025 : BasePool := (.leaf ⟨((5075, -620, -8600), (-2900,
    9275, -2380), (8120, 3700, 4525)), 4, 0, 7,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0026 : BasePool := (.leaf ⟨((9975, 450, -630), (234,
    -9513,
    -3090), (-738, 3066, -9495)), 0, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0027 : BasePool := (.node gPool8p57_pool57_part_0025
    gPool8p57_pool57_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0028 : BasePool := (.node gPool8p57_pool57_part_0024
    gPool8p57_pool57_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0029 : BasePool := (.node gPool8p57_pool57_part_0021
    gPool8p57_pool57_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0030 : BasePool := (.node gPool8p57_pool57_part_0014
    gPool8p57_pool57_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0031 : BasePool := (.leaf ⟨((-4089, 1998, -8910), (-4698,
    7911, 3930), (7830, 5790,
    -2295)), 0, 1, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0032 : BasePool := (.leaf ⟨((7623, -4386, 4770), (6330,
    3465, -6930), (1386, 8298,
    5415)), 0, 1, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0033 : BasePool := (.node gPool8p57_pool57_part_0031
    gPool8p57_pool57_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0034 : BasePool := (.leaf ⟨((-5481, 6090, 5742), (3630,
    -4455, 8190), (7542, 6570,
    231)), 0, 2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0035 : BasePool := (.leaf ⟨((6873, -3114, -6570), (-2610,
    -9495, 1770), (-6786, 498,
    -7335)), 0, 4, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0036 : BasePool := (.node gPool8p57_pool57_part_0034
    gPool8p57_pool57_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0037 : BasePool := (.node gPool8p57_pool57_part_0033
    gPool8p57_pool57_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0038 : BasePool := (.leaf ⟨((-1305, -6090, 7830), (9870,
    -9,
    1638), (-990,
    7938, 6009)), 0, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0039 : BasePool := (.leaf ⟨((3255, 9342, 1494), (9270,
    -3465, 1470), (1890, 906,
    -9783)), 0, 6, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0040 : BasePool := (.node gPool8p57_pool57_part_0038
    gPool8p57_pool57_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0041 : BasePool := (.leaf ⟨((9495, 150, -3150), (-1470,
    -8631, -4842), (-2790,
    5058, -8169)), 0, 6, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0042 : BasePool := (.leaf ⟨((7047, -3654, -6090), (-1890,
    7305, -6570), (6846, 5778,
    4455)), 0, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0043 : BasePool := (.node gPool8p57_pool57_part_0041
    gPool8p57_pool57_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0044 : BasePool := (.node gPool8p57_pool57_part_0040
    gPool8p57_pool57_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0045 : BasePool := (.node gPool8p57_pool57_part_0037
    gPool8p57_pool57_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0046 : BasePool := (.leaf ⟨((7977, 3186, 5130), (1350,
    -9225,
    3630), (5886, -2202, -7785)), 0, 1, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0047 : BasePool := (.leaf ⟨((-5655, 3510, -7470), (6786,
    -3177,
    -6630), (-4698, -8814, -585)), 0, 1, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0048 : BasePool := (.node gPool8p57_pool57_part_0046
    gPool8p57_pool57_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0049 : BasePool := (.leaf ⟨((-7767, 4194, -4710), (-90,
    -7545, -6570), (-6306, -5058, 5895)), 0, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0050 : BasePool := (.leaf ⟨((3417, -1350, -9306), (3006,
    -9225, 2442), (-8910, -3630, -2745)), 0, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0051 : BasePool := (.node gPool8p57_pool57_part_0049
    gPool8p57_pool57_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0052 : BasePool := (.node gPool8p57_pool57_part_0048
    gPool8p57_pool57_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0053 : BasePool := (.leaf ⟨((1257, 4374,
    8910), (-8910, 4455, -930), (-4374, -7818, 4455)), 0, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0054 : BasePool := (.leaf ⟨((855, -9810, 1770),
    (-3510, -1959, -9162), (9330, 162, -3609)), 0, 5, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0055 : BasePool := (.node gPool8p57_pool57_part_0053
    gPool8p57_pool57_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0056 : BasePool := (.leaf ⟨((-585, 4698, 8814),
    (7470, -5655, 3510), (6630, 6786, -3177)), 0, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0057 : BasePool := (.leaf ⟨((-7545, -1530, 6390), (5310,
    4311, 7302), (-3870, 8898, -2439)), 0, 6, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0058 : BasePool := (.node gPool8p57_pool57_part_0056
    gPool8p57_pool57_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0059 : BasePool := (.node gPool8p57_pool57_part_0055
    gPool8p57_pool57_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0060 : BasePool := (.node gPool8p57_pool57_part_0052
    gPool8p57_pool57_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0061 : BasePool := (.node gPool8p57_pool57_part_0045
    gPool8p57_pool57_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0062 : BasePool := (.node gPool8p57_pool57_part_0030
    gPool8p57_pool57_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0063 : BasePool := (.leaf ⟨((5611, 5200, 6448), (-3952,
    8525, -3436), (-7280, -620, 6835)), 1, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0064 : BasePool := (.leaf ⟨((2677, 4480, 8536), (6560,
    5645,
    -5020), (-7064, 6940, -1427)), 1, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0065 : BasePool := (.node gPool8p57_pool57_part_0063
    gPool8p57_pool57_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0066 : BasePool := (.leaf ⟨((-6349, -4960, -5932),
    (-2432,
    -6005, 7624), (-7340, 6280, 2605)), 1, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0067 : BasePool := (.leaf ⟨((3973, -5900, 7036), (-4060,
    -8005, -4420), (8236, -1100, -5573)), 1, 3, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0068 : BasePool := (.node gPool8p57_pool57_part_0066
    gPool8p57_pool57_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0069 : BasePool := (.node gPool8p57_pool57_part_0065
    gPool8p57_pool57_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0070 : BasePool := (.leaf ⟨((-4843, 4640, 7424), (-1760,
    7795, -6020), (-8576, -4220, -2957)), 1, 3, 11,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0071 : BasePool := (.leaf ⟨((1861, 5020, 8452), (-5452,
    7685, -3364), (-8180, -3980, 4165)), 1, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0072 : BasePool := (.node gPool8p57_pool57_part_0070
    gPool8p57_pool57_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0073 : BasePool := (.leaf ⟨((-4045, -1420, -9040),
    (-6796,
    7085, 1928), (6128, 6920, -3829)), 1, 3, 19,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0074 : BasePool := (.leaf ⟨((9709, 1960, -1412), (2312,
    -5845, 7784), (700, -7880, -6125)), 1, 3, 21,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0075 : BasePool := (.node gPool8p57_pool57_part_0073
    gPool8p57_pool57_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0076 : BasePool := (.node gPool8p57_pool57_part_0072
    gPool8p57_pool57_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0077 : BasePool := (.node gPool8p57_pool57_part_0069
    gPool8p57_pool57_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0078 : BasePool := (.leaf ⟨((8845, -3620, -2960), (-3364,
    -9325, 1352), (-3248,
    -200, -9461)), 1, 3, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0079 : BasePool := (.leaf ⟨((2059, -9512, 2320), (1240,
    2605, 9580), (-9712, -1684,
    1715)), 1, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0080 : BasePool := (.node gPool8p57_pool57_part_0078
    gPool8p57_pool57_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0081 : BasePool := (.leaf ⟨((-7685, -4220, -4820), (5452,
    -8261, -1460), (-3364,
    -3748, 8645)), 1, 4, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0082 : BasePool := (.leaf ⟨((2411, -8848, -4000), (2960,
    4595, -8380), (9248, 836,
    3725)), 1, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0083 : BasePool := (.node gPool8p57_pool57_part_0081
    gPool8p57_pool57_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0084 : BasePool := (.node gPool8p57_pool57_part_0080
    gPool8p57_pool57_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0085 : BasePool := (.leaf ⟨((-7435, -2320, -6280),
    (-6128,
    -1421, 7780),
    (-2696, 9628, -365)), 1, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0086 : BasePool := (.leaf ⟨((245, -6160, 7880), (-9968,
    499,
    700), (-824,
    -7868, -6125)), 1, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0087 : BasePool := (.node gPool8p57_pool57_part_0085
    gPool8p57_pool57_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0088 : BasePool := (.leaf ⟨((4795, -5156, 7108), (-4820,
    -8315, -2780),
    (7340, -2092, -6469)), 1, 6, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0089 : BasePool := (.leaf ⟨((9845, -1576, -832), (280,
    -3245, 9460), (-1760,
    -9332, -3149)), 1, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0090 : BasePool := (.node gPool8p57_pool57_part_0088
    gPool8p57_pool57_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0091 : BasePool := (.node gPool8p57_pool57_part_0087
    gPool8p57_pool57_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0092 : BasePool := (.node gPool8p57_pool57_part_0084
    gPool8p57_pool57_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0093 : BasePool := (.node gPool8p57_pool57_part_0077
    gPool8p57_pool57_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0094 : BasePool := (.leaf ⟨((7795, -2660, 5680),
    (-3940, 4973, 7736), (-4880, -8264, 2827)), 1, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0095 : BasePool := (.leaf ⟨((-3781, 8492, 3700),
    (-9220, -3835, -620), (892, -3644, 9275)), 2, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0096 : BasePool := (.node gPool8p57_pool57_part_0094
    gPool8p57_pool57_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0097 : BasePool := (.leaf ⟨((-8053, 3896, 4480),
    (-3704, -9197, 1340), (4640, -580, 8845)), 2, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0098 : BasePool := (.leaf ⟨((-59, 6388, 7700), (580,
    -7685, 6380), (9988, 484, -325)), 2, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0099 : BasePool := (.node gPool8p57_pool57_part_0097
    gPool8p57_pool57_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0100 : BasePool := (.node gPool8p57_pool57_part_0096
    gPool8p57_pool57_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0101 : BasePool := (.leaf ⟨((5555, -3520, 7540),
    (-2464, -9355, -2552), (7948, -440, -6061)), 2, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0102 : BasePool := (.leaf ⟨((-8389, -2548, -4820),
    (-4220, 8635, 2780), (3452, 4364, -8315)), 2, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0103 : BasePool := (.node gPool8p57_pool57_part_0101
    gPool8p57_pool57_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0104 : BasePool := (.leaf ⟨((2419, -9692, 560),
    (3620, 365, -9320), (9008, 2456, 3595)), 2, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0105 : BasePool := (.leaf ⟨((-2605, 7340, 6280), (-5932,
    -6349, 4960), (7624, -2432, 6005)), 2, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0106 : BasePool := (.node gPool8p57_pool57_part_0104
    gPool8p57_pool57_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0107 : BasePool := (.node gPool8p57_pool57_part_0103
    gPool8p57_pool57_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0108 : BasePool := (.node gPool8p57_pool57_part_0100
    gPool8p57_pool57_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0109 : BasePool := (.leaf ⟨((7445,
    -4480, 4960), (-1280, -8243, -5524), (6560, 3476, -6707)), 2, 5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0110 : BasePool := (.leaf ⟨((-1555,
    -8296, -5372), (-680, 5515, -8320), (9860, -928, -1421)), 2, 6, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0111 : BasePool := (.node gPool8p57_pool57_part_0109
    gPool8p57_pool57_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0112 : BasePool := (.leaf ⟨((5069, 3700, -7792), (-8308,
    4525, -3256), (2320, 8120, 5365)), 3, 3, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0113 : BasePool := (.leaf ⟨((-4235, -7480, -5120),
    (-1144,
    -5165, 8492), (-8992, 4180, 1331)), 3, 3, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0114 : BasePool := (.node gPool8p57_pool57_part_0112
    gPool8p57_pool57_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0115 : BasePool := (.node gPool8p57_pool57_part_0111
    gPool8p57_pool57_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0116 : BasePool := (.leaf ⟨((-557, 4376, 8980), (-6776,
    6443, -3560), (-7340, -6280, 2605)), 3, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0117 : BasePool := (.leaf ⟨((-6637, 316, -7480), (-7484,
    -13, 6640), (200, 10000, 245)), 3, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0118 : BasePool := (.node gPool8p57_pool57_part_0116
    gPool8p57_pool57_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0119 : BasePool := (.leaf ⟨((1595, 7540, 6380), (-9628,
    2629, -700), (-2204, -6028, 7675)), 3, 4, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0120 : BasePool := (.leaf ⟨((-1861, -4652, 8660), (-9820,
    1285, -1420), (-452, -8764, -4805)), 3, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0121 : BasePool := (.node gPool8p57_pool57_part_0119
    gPool8p57_pool57_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0122 : BasePool := (.node gPool8p57_pool57_part_0118
    gPool8p57_pool57_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0123 : BasePool := (.node gPool8p57_pool57_part_0115
    gPool8p57_pool57_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0124 : BasePool := (.node gPool8p57_pool57_part_0108
    gPool8p57_pool57_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0125 : BasePool := (.node gPool8p57_pool57_part_0093
    gPool8p57_pool57_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0126 : BasePool := (.node gPool8p57_pool57_part_0062
    gPool8p57_pool57_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0127 : BasePool := (.leaf ⟨((-8051, 5468, 2320), (-4700,
    -3475, -8120),
    (-3632, -7624, 5365)), 3, 4, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0128 : BasePool := (.leaf ⟨((-4651, 568, 8840), (-8680,
    -2285, -4420),
    (1768, -9724, 1555)), 3, 4, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0129 : BasePool := (.node gPool8p57_pool57_part_0127
    gPool8p57_pool57_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0130 : BasePool := (.leaf ⟨((-755, -7300, -6800), (-4220,
    6413,
    -6416), (9040, 2384, -3563)), 3, 5, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0131 : BasePool := (.leaf ⟨((-3245, 1100, 9400), (2380,
    -9523, 1936),
    (9160, 2864, 2827)), 3, 5, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0132 : BasePool := (.node gPool8p57_pool57_part_0130
    gPool8p57_pool57_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0133 : BasePool := (.node gPool8p57_pool57_part_0129
    gPool8p57_pool57_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0134 : BasePool := (.leaf ⟨((5555, -6572, -5104), (7340,
    979,
    6728), (-3920, -7480, 5365)), 3, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0135 : BasePool := (.leaf ⟨((8525, 3952, -3436), (-5200,
    5611,
    -6448), (-620, 7280, 6835)), 3, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0136 : BasePool := (.node gPool8p57_pool57_part_0134
    gPool8p57_pool57_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0137 : BasePool := (.leaf ⟨((4915, 4148, -7664), (-7220,
    -2989, -6248), (-4880, 8600, 1525)), 3, 6, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0138 : BasePool := (.leaf ⟨((8627, -1364, -4880), (-5036,
    -3373, -7960), (-560, 9320, -3595)), 4, 1, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0139 : BasePool := (.node gPool8p57_pool57_part_0137
    gPool8p57_pool57_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0140 : BasePool := (.node gPool8p57_pool57_part_0136
    gPool8p57_pool57_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0141 : BasePool := (.node gPool8p57_pool57_part_0133
    gPool8p57_pool57_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0142 : BasePool := (.leaf ⟨((-5387,
    1784, 8240), (-4984, 7213, -4820), (-6800, -6700, -2995)), 4, 1, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0143 : BasePool := (.leaf ⟨((3307,
    -3424, -8800), (224, -9293, 3700), (-9440, -1420, -2995)), 4, 1, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0144 : BasePool := (.node gPool8p57_pool57_part_0142
    gPool8p57_pool57_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0145 : BasePool := (.leaf ⟨((-6469, -5492, -5300),
    (-7580,
    5435, 3620), (892, 6356, -7675)), 4, 1, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0146 : BasePool := (.leaf ⟨((-9205, -1880, -3440),
    (-2776,
    9325, 2332), (2768, 3100, -9101)), 4, 2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0147 : BasePool := (.node gPool8p57_pool57_part_0145
    gPool8p57_pool57_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0148 : BasePool := (.node gPool8p57_pool57_part_0144
    gPool8p57_pool57_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0149 : BasePool := (.leaf ⟨((-3973, 4060, 8236), (6740,
    -4805, 5620), (6236, 7780, -827)), 4, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0150 : BasePool := (.leaf ⟨((-6853, 2020, -7004), (-7220,
    -3205, 6140), (-1004, 9260, 3653)), 4, 2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0151 : BasePool := (.node gPool8p57_pool57_part_0149
    gPool8p57_pool57_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0152 : BasePool := (.leaf ⟨((3245, 7540, -5720), (52,
    -6061,
    -7960), (-9464, 2552, -2005)), 4, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0153 : BasePool := (.leaf ⟨((-365, -7780, -6280), (-9628,
    -1421, 2320), (-2696, 6128, -7435)), 4, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0154 : BasePool := (.node gPool8p57_pool57_part_0152
    gPool8p57_pool57_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0155 : BasePool := (.node gPool8p57_pool57_part_0151
    gPool8p57_pool57_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0156 : BasePool := (.node gPool8p57_pool57_part_0148
    gPool8p57_pool57_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0157 : BasePool := (.node gPool8p57_pool57_part_0141
    gPool8p57_pool57_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0158 : BasePool := (.leaf ⟨((1555, 3560, -9220), (-7528,
    -5621, -3440), (-6404, 7472,
    1805)), 4, 4, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0159 : BasePool := (.leaf ⟨((2957, -8576, -4220), (-7424,
    -4843, 4640), (-6020, 1760,
    -7795)), 4, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0160 : BasePool := (.node gPool8p57_pool57_part_0158
    gPool8p57_pool57_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0161 : BasePool := (.leaf ⟨((-7693, 4624, 4420), (-4624,
    757, -8840), (-4420,
    -8840, 1555)), 4, 4, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0162 : BasePool := (.leaf ⟨((965, 8380, 5380), (8788,
    -3259,
    3500), (4684, 4388,
    -7675)), 4, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0163 : BasePool := (.node gPool8p57_pool57_part_0161
    gPool8p57_pool57_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0164 : BasePool := (.node gPool8p57_pool57_part_0160
    gPool8p57_pool57_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0165 : BasePool := (.leaf ⟨((-3835, -620, 9220), (7132,
    6149, 3380),
    (-5876, 7868, -1915)), 4, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0166 : BasePool := (.leaf ⟨((6355, -340, -7720), (-7148,
    3539, -6040),
    (2936, 9352, 2005)), 4, 4, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0167 : BasePool := (.node gPool8p57_pool57_part_0165
    gPool8p57_pool57_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0168 : BasePool := (.leaf ⟨((-1715, -4480, 8780), (6272,
    6379, 4480),
    (-7604, 6272, 1715)), 4, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0169 : BasePool := (.leaf ⟨((-595, -3980, 9160), (-1460,
    -9043, -4024),
    (9880, -1576, -43)), 4, 5, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0170 : BasePool := (.node gPool8p57_pool57_part_0168
    gPool8p57_pool57_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0171 : BasePool := (.node gPool8p57_pool57_part_0167
    gPool8p57_pool57_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0172 : BasePool := (.node gPool8p57_pool57_part_0164
    gPool8p57_pool57_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0173 : BasePool := (.leaf ⟨((-2995, -4652, -8336),
    (9260, -3539, -1352), (-2320, -8120, 5365)), 4, 5, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0174 : BasePool := (.leaf ⟨((3605, -8624, 3568),
    (7280, 205, -6860), (5840, 5068, 6349)), 4, 5, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0175 : BasePool := (.node gPool8p57_pool57_part_0173
    gPool8p57_pool57_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0176 : BasePool := (.leaf ⟨((1805, -2780, -9440),
    (-9820, -1133, -1544), (-640, 9544, -2933)), 4, 5, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0177 : BasePool := (.leaf ⟨((-6085, 532, 7924),
    (5180, -7301, 4468), (6020, 6820, 4165)), 4, 6, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0178 : BasePool := (.node gPool8p57_pool57_part_0176
    gPool8p57_pool57_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0179 : BasePool := (.node gPool8p57_pool57_part_0175
    gPool8p57_pool57_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0180 : BasePool := (.leaf ⟨((-3115,
    -4616, -8312), (-1880, -8275, 5300), (-9320, 3212, 1709)), 4, 6, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0181 : BasePool := (.leaf ⟨((2605,
    -9640, 620), (-9320, -2677, -2464), (2540, 64, -9677)), 4, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0182 : BasePool := (.node gPool8p57_pool57_part_0180
    gPool8p57_pool57_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0183 : BasePool := (.leaf ⟨((8845,
    3248, -3364), (2960, -9461, -1352), (-3620, 200, -9325)), 4, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0184 : BasePool := (.leaf ⟨((3605, 3568,
    -8624), (5840, 6349, 5068), (7280, -6860, 205)), 4, 6, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0185 : BasePool := (.node gPool8p57_pool57_part_0183
    gPool8p57_pool57_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0186 : BasePool := (.node gPool8p57_pool57_part_0182
    gPool8p57_pool57_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0187 : BasePool := (.node gPool8p57_pool57_part_0179
    gPool8p57_pool57_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0188 : BasePool := (.node gPool8p57_pool57_part_0172
    gPool8p57_pool57_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0189 : BasePool := (.node gPool8p57_pool57_part_0157
    gPool8p57_pool57_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0190 : BasePool := (.leaf ⟨((7065, -6930, -1470), (6426,
    7143, -2790), (2982, 1026, 9495)), 0, 1,
    13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0191 : BasePool := (.leaf ⟨((-3205, 9260, -2020), (-6140,
    -3653, -7004), (-7220, -1004, 6853)), 1, 5,
    11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0192 : BasePool := (.node gPool8p57_pool57_part_0190
    gPool8p57_pool57_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0193 : BasePool := (.leaf ⟨((9485, -1120, 2980), (-352,
    8939, 4480), (-3164, -4352, 8435)), 2,
    1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0194 : BasePool := (.leaf ⟨((-595, -1460, -9880), (9908,
    -1331, -400), (-1256, -9808, 1525)), 3, 1,
    11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0195 : BasePool := (.node gPool8p57_pool57_part_0193
    gPool8p57_pool57_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0196 : BasePool := (.node gPool8p57_pool57_part_0192
    gPool8p57_pool57_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0197 : BasePool := (.leaf ⟨((-1229, 4928, 8620), (9920,
    235,
    1280), (428, 8704, -4915)),
    3, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0198 : BasePool := (.leaf ⟨((-2797, 9604, 200), (-9596,
    -2803, 400), (440, -80, 9995)), 3, 1, 13,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0199 : BasePool := (.node gPool8p57_pool57_part_0197
    gPool8p57_pool57_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0200 : BasePool := (.leaf ⟨((9197, -1340, -3704), (-580,
    8845, -4640), (3896, 4480, 8053)), 4, 2, 5,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0201 : BasePool := (.leaf ⟨((-3703, -8050, 4646), (-9154,
    4025, -322), (-1610, -4370, -8855)), 1, 2, 0,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0202 : BasePool := (.node gPool8p57_pool57_part_0200
    gPool8p57_pool57_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0203 : BasePool := (.node gPool8p57_pool57_part_0199
    gPool8p57_pool57_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0204 : BasePool := (.node gPool8p57_pool57_part_0196
    gPool8p57_pool57_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0205 : BasePool := (.leaf ⟨((-7015, -230, -7130), (6026,
    -5543, -5750), (-3818,
    -8326, 4025)), 4, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0206 : BasePool := (.leaf ⟨((365, -9820, 1880), (7580,
    -955,
    -6460), (6520, 1660,
    7405)), 1, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0207 : BasePool := (.node gPool8p57_pool57_part_0205
    gPool8p57_pool57_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0208 : BasePool := (.leaf ⟨((-3205, -9460, 580), (3940,
    -773, 9164), (-8620, 3164,
    3973)), 2, 6, 22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0209 : BasePool := (.leaf ⟨((827, 5620, -8236), (7780,
    4805,
    4060), (6236, -6740, -3973)),
    3, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0210 : BasePool := (.node gPool8p57_pool57_part_0208
    gPool8p57_pool57_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0211 : BasePool := (.node gPool8p57_pool57_part_0207
    gPool8p57_pool57_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0212 : BasePool := (.leaf ⟨((1165, -9232, 3676), (3280,
    3851, 8632), (-9380, 200,
    3475)), 3, 6, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0213 : BasePool := (.leaf ⟨((2765, -4820, 8320), (8404,
    -2995, -4528), (4672, 8240,
    3221)), 4, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0214 : BasePool := (.node gPool8p57_pool57_part_0212
    gPool8p57_pool57_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0215 : BasePool := (.leaf ⟨((-6469, -7340, 2092), (-7108,
    4795, -5156), (2780,
    -4820, -8315)), 4, 3, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0216 : BasePool := (.leaf ⟨((-725, -5800, 8120), (8120,
    -5075, -2900), (5800,
    6380, 5075)), 4, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0217 : BasePool := (.node gPool8p57_pool57_part_0215
    gPool8p57_pool57_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0218 : BasePool := (.node gPool8p57_pool57_part_0214
    gPool8p57_pool57_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0219 : BasePool := (.node gPool8p57_pool57_part_0211
    gPool8p57_pool57_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0220 : BasePool := (.node gPool8p57_pool57_part_0204
    gPool8p57_pool57_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0221 : BasePool := (.leaf ⟨((-5655, 7830, 2610),
    (4698, 5655, -6786), (-6786, -2610, -6873)), 0, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0222 : BasePool := (.leaf ⟨((-5543, 8326, 230), (5750,
    4025, -7130), (-6026, -3818, -7015)), 2, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0223 : BasePool := (.node gPool8p57_pool57_part_0221
    gPool8p57_pool57_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0224 : BasePool := (.leaf ⟨((4235, -7880, -4480),
    (7480, 245, 6640), (-5120, -6160, 5995)), 3, 0, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0225 : BasePool := (.leaf ⟨((-7405, 1880, 6460), (2584,
    -8075, 5312), (6212, 5600, 5491)), 2, 2, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0226 : BasePool := (.node gPool8p57_pool57_part_0224
    gPool8p57_pool57_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0227 : BasePool := (.node gPool8p57_pool57_part_0223
    gPool8p57_pool57_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0228 : BasePool := (.leaf ⟨((-3955, -8272,
    -4004), (-6160, 5621, -5528), (6820, 280, -7315)), 2, 6, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0229 : BasePool := (.leaf ⟨((-1555, -7748,
    -6136), (-8060, 4589, -3752), (5720, 4360, -6955)), 3, 6, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0230 : BasePool := (.node gPool8p57_pool57_part_0228
    gPool8p57_pool57_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0231 : BasePool := (.leaf ⟨((1669,
    -3508, -9220), (-7900, 5125, -3380), (5908, 7844, -1915)), 4, 1, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0232 : BasePool := (.leaf ⟨((-1925,
    -8620, 4700), (-5764, -2885, -7652), (7948, -4180, -4411)), 4, 2, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0233 : BasePool := (.node gPool8p57_pool57_part_0231
    gPool8p57_pool57_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0234 : BasePool := (.node gPool8p57_pool57_part_0230
    gPool8p57_pool57_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0235 : BasePool := (.node gPool8p57_pool57_part_0227
    gPool8p57_pool57_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0236 : BasePool := (.leaf ⟨((7685, -6380, 580), (5452,
    6989,
    4640), (-3364, -3248, 8845)), 4, 4, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0237 : BasePool := (.leaf ⟨((-9913, -230, 1334), (-1334,
    3335, -9338), (-230, -9430, -3335)), 3, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0238 : BasePool := (.node gPool8p57_pool57_part_0236
    gPool8p57_pool57_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0239 : BasePool := (.leaf ⟨((1817, 9430, 2806), (9706,
    -2185, 1058), (1610, 2530, -9545)), 4, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0240 : BasePool := (.leaf ⟨((7685, -6380, -580), (-4756,
    -5075, -7192), (4292, 5800, -6931)), 3, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0241 : BasePool := (.node gPool8p57_pool57_part_0239
    gPool8p57_pool57_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0242 : BasePool := (.node gPool8p57_pool57_part_0238
    gPool8p57_pool57_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0243 : BasePool := (.leaf ⟨((-9545, 1610, 2530), (2806,
    1817, 9430), (1058, 9706, -2185)), 3, 4, 0,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0244 : BasePool := (.leaf ⟨((1595, -9860, 580), (1060,
    755,
    9920), (-9820, -1520, 1165)), 4, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0245 : BasePool := (.node gPool8p57_pool57_part_0243
    gPool8p57_pool57_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0246 : BasePool := (.leaf ⟨((-2871, -8478, -4470), (-522,
    -4521, 8910), (-9570, 2790, 855)), 0, 1, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0247 : BasePool := (.leaf ⟨((5625, 8274, 18), (-8250,
    5607,
    774), (630, -450, 9975)), 0, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0248 : BasePool := (.node gPool8p57_pool57_part_0246
    gPool8p57_pool57_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0249 : BasePool := (.node gPool8p57_pool57_part_0245
    gPool8p57_pool57_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0250 : BasePool := (.node gPool8p57_pool57_part_0242
    gPool8p57_pool57_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0251 : BasePool := (.node gPool8p57_pool57_part_0235
    gPool8p57_pool57_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0252 : BasePool := (.node gPool8p57_pool57_part_0220
    gPool8p57_pool57_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0253 : BasePool := (.node gPool8p57_pool57_part_0189
    gPool8p57_pool57_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0254 : BasePool := (.node gPool8p57_pool57_part_0126
    gPool8p57_pool57_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0255 : BasePool := (.leaf ⟨((-595, 4760, -8780), (9160,
    -3245,
    -2380), (-3980, -8180, -4165)), 2, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0256 : BasePool := (.leaf ⟨((8845, -4060, -2320), (-1340,
    2555,
    -9580), (4480, 8780, 1715)), 4, 0, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0257 : BasePool := (.node gPool8p57_pool57_part_0255
    gPool8p57_pool57_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0258 : BasePool := (.leaf ⟨((8439, 4698, 2610), (1602,
    2439,
    -9570), (-5130, 8490, 1305)), 0, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0259 : BasePool := (.leaf ⟨((6707, 7424, -20), (-6976,
    6293,
    -3440),
    (-2540, 2320, 9395)), 2, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0260 : BasePool := (.node gPool8p57_pool57_part_0258
    gPool8p57_pool57_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0261 : BasePool := (.node gPool8p57_pool57_part_0257
    gPool8p57_pool57_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0262 : BasePool := (.leaf ⟨((-6989, -3248, 6380), (7120,
    -4085, 5720), (748, 8536, 5165)), 2, 4, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0263 : BasePool := (.leaf ⟨((-3443, -8224, 4540), (9376,
    -3307,
    1120), (580, 4640, 8845)), 3, 1, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0264 : BasePool := (.node gPool8p57_pool57_part_0262
    gPool8p57_pool57_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0265 : BasePool := (.leaf ⟨((-9605, 2468, -1324), (2740,
    7301,
    -6268), (-580, -6380, -7685)), 4, 6, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0266 : BasePool := (.leaf ⟨((-1715, -3892, 9056), (8780,
    -4781,
    -392), (4480, 7880, 4235)), 4, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0267 : BasePool := (.node gPool8p57_pool57_part_0265
    gPool8p57_pool57_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0268 : BasePool := (.node gPool8p57_pool57_part_0264
    gPool8p57_pool57_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0269 : BasePool := (.node gPool8p57_pool57_part_0261
    gPool8p57_pool57_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0270 : BasePool := (.leaf ⟨((-5075, 7724,
    -3832), (6380, 6355, 4360), (5800, -232, -8149)), 4, 6, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0271 : BasePool := (.leaf ⟨((5365, 2320, -8120),
    (-5104, 8555, -928), (6728, 4640, 5771)), 1, 3, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0272 : BasePool := (.node gPool8p57_pool57_part_0270
    gPool8p57_pool57_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0273 : BasePool := (.leaf ⟨((5481, -3258, 7710),
    (5742, 8169, -630), (-6090, 4770, 6345)), 0, 4, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0274 : BasePool := (.leaf ⟨((-1595, 6380, 7540), (6380,
    -5165, 5720), (7540, 5720, -3245)), 3, 0, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0275 : BasePool := (.node gPool8p57_pool57_part_0273
    gPool8p57_pool57_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0276 : BasePool := (.node gPool8p57_pool57_part_0272
    gPool8p57_pool57_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0277 : BasePool := (.leaf ⟨((-8725, 400,
    4880), (4880, 1525, 8600), (-400, 9880, -1525)), 3, 0, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0278 : BasePool := (.leaf ⟨((1805, -9440, -2780),
    (-8240, -2995, 4820), (-5380, 1420, -8315)), 4, 0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0279 : BasePool := (.node gPool8p57_pool57_part_0277
    gPool8p57_pool57_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0280 : BasePool := (.leaf ⟨((-1747, -9580,
    -2296), (8660, -2605, 4280), (-4696, -1240, 8747)), 1, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0281 : BasePool := (.leaf ⟨((-9019, -580,
    4292), (-3892, 5435, -7444), (-1900, -8380, -5125)), 1, 3, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0282 : BasePool := (.node gPool8p57_pool57_part_0280
    gPool8p57_pool57_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0283 : BasePool := (.node gPool8p57_pool57_part_0279
    gPool8p57_pool57_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0284 : BasePool := (.node gPool8p57_pool57_part_0276
    gPool8p57_pool57_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0285 : BasePool := (.node gPool8p57_pool57_part_0269
    gPool8p57_pool57_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0286 : BasePool := (.leaf ⟨((-773, -836, 9940), (-9836,
    1723, -620), (-1660, -9820, -955)), 1, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0287 : BasePool := (.leaf ⟨((-2605, 7340, -6280), (-5932,
    -6349, -4960), (-7624, 2432, 6005)), 1, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0288 : BasePool := (.node gPool8p57_pool57_part_0286
    gPool8p57_pool57_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0289 : BasePool := (.leaf ⟨((-5771, -6728, 4640), (-6520,
    365, -7580), (4928, -7396, -4595)), 2, 1, 21,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0290 : BasePool := (.leaf ⟨((-1363, 1484, -9800), (-5684,
    7987, 2000), (8120, 5840, -245)), 2, 4, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0291 : BasePool := (.node gPool8p57_pool57_part_0289
    gPool8p57_pool57_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0292 : BasePool := (.node gPool8p57_pool57_part_0288
    gPool8p57_pool57_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0293 : BasePool := (.leaf ⟨((-7685, -1628, -6196), (6380,
    -2821, -7172), (-580, -9460, 3205)), 2,
    6, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0294 : BasePool := (.leaf ⟨((-4235, -7480, 5120), (-1144,
    -5165, -8492), (8992, -4180, 1331)), 4, 2,
    3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0295 : BasePool := (.node gPool8p57_pool57_part_0293
    gPool8p57_pool57_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0296 : BasePool := (.leaf ⟨((7571, 6280, 1828), (5128,
    -7435, 4304), (4060, -2320, -8845)), 4, 2,
    6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0297 : BasePool := (.leaf ⟨((2605, 6920, 6740), (9496,
    -3115, -472), (1772, 6520, -7379)), 4, 2, 15,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0298 : BasePool := (.node gPool8p57_pool57_part_0296
    gPool8p57_pool57_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0299 : BasePool := (.node gPool8p57_pool57_part_0295
    gPool8p57_pool57_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0300 : BasePool := (.node gPool8p57_pool57_part_0292
    gPool8p57_pool57_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0301 : BasePool := (.leaf ⟨((-6443, -7480, -1624), (680,
    1555, -9860), (7624, -6460,
    -493)), 4, 2, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0302 : BasePool := (.leaf ⟨((-4595, 8480, 2660), (-8576,
    -3445, -3832), (-2332, -4040,
    8851)), 4, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0303 : BasePool := (.node gPool8p57_pool57_part_0301
    gPool8p57_pool57_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0304 : BasePool := (.leaf ⟨((2605, -9580, -1240), (-1684,
    -1715, 9712), (-9512,
    -2320, -2059)), 4, 3, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0305 : BasePool := (.leaf ⟨((8051, -3968, 4420), (4960,
    395,
    -8680), (3268, 9176,
    2285)), 4, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0306 : BasePool := (.node gPool8p57_pool57_part_0304
    gPool8p57_pool57_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0307 : BasePool := (.node gPool8p57_pool57_part_0303
    gPool8p57_pool57_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0308 : BasePool := (.leaf ⟨((-4997, 4796, 7220), (4204,
    -5947, 6860),
    (7580, 6460, 955)), 4, 4, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0309 : BasePool := (.leaf ⟨((5755, 4700, -6700), (1420,
    7493, 6476), (8060,
    -4676, 3643)), 4, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0310 : BasePool := (.node gPool8p57_pool57_part_0308
    gPool8p57_pool57_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0311 : BasePool := (.leaf ⟨((-325, 2332, 9724), (-7700,
    6149, -1732),
    (-6380, -7540, 1595)), 4, 6, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0312 : BasePool := (.leaf ⟨((-725, -7048, 7064), (-5800,
    6061, 5452),
    (-8120, -3700, -4525)), 4, 6, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0313 : BasePool := (.node gPool8p57_pool57_part_0311
    gPool8p57_pool57_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0314 : BasePool := (.node gPool8p57_pool57_part_0310
    gPool8p57_pool57_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0315 : BasePool := (.node gPool8p57_pool57_part_0307
    gPool8p57_pool57_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0316 : BasePool := (.node gPool8p57_pool57_part_0300
    gPool8p57_pool57_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0317 : BasePool := (.node gPool8p57_pool57_part_0285
    gPool8p57_pool57_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0318 : BasePool := (.leaf ⟨((-4205,
    -7336, 5348), (8120, -5675, -1400), (4060, 3752, 8339)), 4, 6, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0319 : BasePool := (.leaf ⟨((-3451,
    -4468, -8260), (-4060, 8645, -2980), (8468, 2324, -4795)), 1, 1, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0320 : BasePool := (.node gPool8p57_pool57_part_0318
    gPool8p57_pool57_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0321 : BasePool := (.leaf ⟨((2419, -9692, -560), (3620,
    365,
    9320), (-9008, -2456, 3595)), 1, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0322 : BasePool := (.leaf ⟨((8855, 2530, 3910), (4462,
    -7015, -5566), (1334, 6670, -7337)), 4, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0323 : BasePool := (.node gPool8p57_pool57_part_0321
    gPool8p57_pool57_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0324 : BasePool := (.node gPool8p57_pool57_part_0320
    gPool8p57_pool57_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0325 : BasePool := (.leaf ⟨((9395, -2740, 2080), (-2540,
    -9605, -1180), (2320, 580, -9715)), 2, 0, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0326 : BasePool := (.leaf ⟨((-245, -2992, -9544), (9040,
    4019, -1492), (4280, -8660, 2605)), 4, 6, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0327 : BasePool := (.node gPool8p57_pool57_part_0325
    gPool8p57_pool57_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0328 : BasePool := (.leaf ⟨((7685, 580, -6380), (-4292,
    -6931, -5800), (-4756, 7192, -5075)), 4, 1, 21,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0329 : BasePool := (.leaf ⟨((8809, -4462, -1610), (4738,
    8441, 2530), (230, -2990, 9545)), 3, 4, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0330 : BasePool := (.node gPool8p57_pool57_part_0328
    gPool8p57_pool57_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0331 : BasePool := (.node gPool8p57_pool57_part_0327
    gPool8p57_pool57_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0332 : BasePool := (.node gPool8p57_pool57_part_0324
    gPool8p57_pool57_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0333 : BasePool := (.leaf ⟨((-2185, -7130, 6670), (6026,
    4393, 6670), (-7682, 5474, 3335)),
    4, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0334 : BasePool := (.leaf ⟨((9395, 2740, 2080), (2540,
    -9605, 1180), (2320, -580, -9715)), 4, 0, 3,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0335 : BasePool := (.node gPool8p57_pool57_part_0333
    gPool8p57_pool57_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0336 : BasePool := (.leaf ⟨((-9715, 1280, 2020), (-928,
    5771, -8120), (-2204, -8072, -5485)), 2, 1,
    20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0337 : BasePool := (.leaf ⟨((-9331, -3280, -1508),
    (-2992,
    9365, -1856), (2020, -1280, -9715)), 2, 2,
    22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0338 : BasePool := (.node gPool8p57_pool57_part_0336
    gPool8p57_pool57_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0339 : BasePool := (.node gPool8p57_pool57_part_0335
    gPool8p57_pool57_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0340 : BasePool := (.leaf ⟨((2245, -9100, -3500), (8260,
    -133, 5644), (-5180, -4156,
    7483)), 3, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0341 : BasePool := (.leaf ⟨((-9515, -2296, -2072), (280,
    -7315, 6820), (-3080, 6428, 7021)),
    3, 6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0342 : BasePool := (.node gPool8p57_pool57_part_0340
    gPool8p57_pool57_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0343 : BasePool := (.leaf ⟨((1555, 8840, -4420), (-1768,
    4651, 8680), (9724, -568, 2285)),
    4, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0344 : BasePool := (.leaf ⟨((5607, 774, -8250), (-450,
    9975,
    630), (8274, 18, 5625)), 0, 4, 7,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0345 : BasePool := (.node gPool8p57_pool57_part_0343
    gPool8p57_pool57_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0346 : BasePool := (.node gPool8p57_pool57_part_0342
    gPool8p57_pool57_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0347 : BasePool := (.node gPool8p57_pool57_part_0339
    gPool8p57_pool57_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0348 : BasePool := (.node gPool8p57_pool57_part_0332
    gPool8p57_pool57_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0349 : BasePool := (.leaf ⟨((3973, -580, 9164), (-4060,
    8845, 2320), (-8236,
    -4640, 3277)), 4, 2, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0350 : BasePool := (.leaf ⟨((7337, 5750, -3634), (-1334,
    -4025, -9062), (-6670,
    7130, -2185)), 1, 2, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0351 : BasePool := (.node gPool8p57_pool57_part_0349
    gPool8p57_pool57_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0352 : BasePool := (.leaf ⟨((-3335, 5842, -7406), (6670,
    7015, 2530), (6670,
    -4094, -6233)), 1, 6, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0353 : BasePool := (.leaf ⟨((4439, 8602, -2530), (-8602,
    3289, -3910), (-2530,
    3910, 8855)), 3, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0354 : BasePool := (.node gPool8p57_pool57_part_0352
    gPool8p57_pool57_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0355 : BasePool := (.node gPool8p57_pool57_part_0351
    gPool8p57_pool57_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0356 : BasePool := (.leaf ⟨((-3335, -5842, 7406), (-6670,
    7015,
    2530), (-6670, -4094, -6233)), 4, 6, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0357 : BasePool := (.leaf ⟨((-5365, 3016, 7888), (-8120,
    725,
    -5800), (-2320, -9512, 2059)), 4, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0358 : BasePool := (.node gPool8p57_pool57_part_0356
    gPool8p57_pool57_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0359 : BasePool := (.leaf ⟨((-1421, -9860, 928), (-9628,
    1595, 2204), (-2320, -580, -9715)), 1, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0360 : BasePool := (.leaf ⟨((-3245, -2380, -9160),
    (-8180,
    -4165, 3980), (-4760, 8780, -595)), 4, 0, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0361 : BasePool := (.node gPool8p57_pool57_part_0359
    gPool8p57_pool57_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0362 : BasePool := (.node gPool8p57_pool57_part_0358
    gPool8p57_pool57_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0363 : BasePool := (.node gPool8p57_pool57_part_0355
    gPool8p57_pool57_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0364 : BasePool := (.leaf ⟨((9205,
    -1880, -3440), (3880, 3115, 8680), (-560, -9320, 3595)), 1, 0, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0365 : BasePool := (.leaf ⟨((-7675, -3500,
    5380), (6380, -5075, 5800), (700, 7880, 6125)), 4, 0, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0366 : BasePool := (.node gPool8p57_pool57_part_0364
    gPool8p57_pool57_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0367 : BasePool := (.leaf ⟨((-6355, 340,
    7720), (-1940, 9605, -2020), (-7480, -2780, -6035)), 4, 0, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0368 : BasePool := (.leaf ⟨((-3835, -8980,
    2180), (-620, 2605, 9640), (-9220, 3560, -1555)), 1, 0, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0369 : BasePool := (.node gPool8p57_pool57_part_0367
    gPool8p57_pool57_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0370 : BasePool := (.node gPool8p57_pool57_part_0366
    gPool8p57_pool57_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0371 : BasePool := (.leaf ⟨((5075, 8600, 620), (-8120,
    4525,
    3700), (2900, -2380, 9275)), 1, 0, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0372 : BasePool := (.leaf ⟨((3205,
    7220, -6140), (8620, -4915, -1280), (-3940, -4880, -7795)), 3, 0, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0373 : BasePool := (.node gPool8p57_pool57_part_0371
    gPool8p57_pool57_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0374 : BasePool := (.leaf ⟨((3115, -8680, 3880), (9320,
    3595, 560), (-1880, 3440, 9205)), 3, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0375 : BasePool := (.leaf ⟨((-1555,
    -9020, 4040), (-8380, -965, -5380), (5240, -4220, -7405)), 3, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0376 : BasePool := (.node gPool8p57_pool57_part_0374
    gPool8p57_pool57_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0377 : BasePool := (.node gPool8p57_pool57_part_0373
    gPool8p57_pool57_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0378 : BasePool := (.node gPool8p57_pool57_part_0370
    gPool8p57_pool57_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0379 : BasePool := (.node gPool8p57_pool57_part_0363
    gPool8p57_pool57_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0380 : BasePool := (.node gPool8p57_pool57_part_0348
    gPool8p57_pool57_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0381 : BasePool := (.node gPool8p57_pool57_part_0317
    gPool8p57_pool57_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0382 : BasePool := (.leaf ⟨((-5845, 4840, -6520), (-1960,
    6955, 6920), (7880, 5320,
    -3115)), 3, 0, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0383 : BasePool := (.leaf ⟨((4435, -5320, -7220), (-5320,
    -8045, 2660), (-7220, 2660,
    -6395)), 3, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0384 : BasePool := (.node gPool8p57_pool57_part_0382
    gPool8p57_pool57_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0385 : BasePool := (.leaf ⟨((685, 5720, -8180), (-9880,
    1555, 260), (1420, 8060,
    5755)), 3, 0, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0386 : BasePool := (.leaf ⟨((4085, -4880, -7720), (7120,
    -3595, 6040), (-5720, -7960,
    2005)), 3, 0, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0387 : BasePool := (.node gPool8p57_pool57_part_0385
    gPool8p57_pool57_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0388 : BasePool := (.node gPool8p57_pool57_part_0384
    gPool8p57_pool57_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0389 : BasePool := (.leaf ⟨((-8845, -2960, 3620), (-4640,
    4595, -7580),
    (580, -8380, -5435)), 3, 0, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0390 : BasePool := (.leaf ⟨((-1555, -5720, -8060),
    (-9880,
    685, 1420),
    (-260, 8180, -5755)), 4, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0391 : BasePool := (.node gPool8p57_pool57_part_0389
    gPool8p57_pool57_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0392 : BasePool := (.leaf ⟨((-2313, -8250, 5166), (-2334,
    5625,
    7938), (-9450, 630, -3225)), 0, 2, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0393 : BasePool := (.leaf ⟨((-585, -1530, 9870), (1998,
    -9705, -1386),
    (9786, 1890, 873)), 0, 2, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0394 : BasePool := (.node gPool8p57_pool57_part_0392
    gPool8p57_pool57_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0395 : BasePool := (.node gPool8p57_pool57_part_0391
    gPool8p57_pool57_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0396 : BasePool := (.node gPool8p57_pool57_part_0388
    gPool8p57_pool57_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0397 : BasePool := (.leaf ⟨((3177, 150, 9486), (3714,
    -9225, -1098), (8730, 3870, -2985)), 0, 2, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0398 : BasePool := (.leaf ⟨((-5415, 7470, -3870), (-2682,
    -5895, -7626), (-7974, -3090, 5193)), 0, 2, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0399 : BasePool := (.node gPool8p57_pool57_part_0397
    gPool8p57_pool57_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0400 : BasePool := (.leaf ⟨((-2871, -2610, -9222),
    (-7290, -5655, 3870), (-6222, 7830, -279)), 0, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0401 : BasePool := (.leaf ⟨((6805, 7120, -1760), (5680,
    -6635, -4880), (-4640, 2320, -8555)), 1, 0, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0402 : BasePool := (.node gPool8p57_pool57_part_0400
    gPool8p57_pool57_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0403 : BasePool := (.node gPool8p57_pool57_part_0399
    gPool8p57_pool57_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0404 : BasePool := (.leaf ⟨((-4165, 3980,
    8180), (8780, -595, 4760), (2380, 9160, -3245)), 1, 0, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0405 : BasePool := (.leaf ⟨((6615, 6570, -3630),
    (7506, -5817, 3150), (-42, -4806, -8775)), 0, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0406 : BasePool := (.node gPool8p57_pool57_part_0404
    gPool8p57_pool57_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0407 : BasePool := (.leaf ⟨((-7623, 1386, 6330),
    (-4770, 5415, -6930), (-4386, -8298, -3465)), 0, 1, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0408 : BasePool := (.leaf ⟨((-4281, -8658, 2610),
    (2358, 1719, 9570), (-8730, 4710, 1305)), 0, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0409 : BasePool := (.node gPool8p57_pool57_part_0407
    gPool8p57_pool57_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0410 : BasePool := (.node gPool8p57_pool57_part_0406
    gPool8p57_pool57_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0411 : BasePool := (.node gPool8p57_pool57_part_0403
    gPool8p57_pool57_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0412 : BasePool := (.node gPool8p57_pool57_part_0396
    gPool8p57_pool57_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0413 : BasePool := (.leaf ⟨((-3609, 9138, -1890), (-3738,
    441, 9270), (8550, 4050, 3255)), 0, 1, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0414 : BasePool := (.leaf ⟨((-2631, 2430, 9342), (-1350,
    9495, -2850), (-9558, -2010, -2169)), 0, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0415 : BasePool := (.node gPool8p57_pool57_part_0413
    gPool8p57_pool57_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0416 : BasePool := (.leaf ⟨((2361, -3150, 9198), (-630,
    -9495, -3090), (9702, 150, -2439)), 0, 2, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0417 : BasePool := (.leaf ⟨((-2871, -7290, 6222), (-2610,
    -5655, -7830), (9222, -3870, -279)), 0, 2, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0418 : BasePool := (.node gPool8p57_pool57_part_0416
    gPool8p57_pool57_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0419 : BasePool := (.node gPool8p57_pool57_part_0415
    gPool8p57_pool57_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0420 : BasePool := (.leaf ⟨((-3879, -8250, 4122), (-3630,
    -2745, -8910), (8478, -4950, -1929)), 0, 3, 4,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0421 : BasePool := (.leaf ⟨((8169, 3150, -4842), (2790,
    -9495, -1470), (-5058, -150, -8631)), 0, 3, 21,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0422 : BasePool := (.node gPool8p57_pool57_part_0420
    gPool8p57_pool57_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0423 : BasePool := (.leaf ⟨((9513, -234, -3090), (-450,
    -9975, -630), (-3066, 738, -9495)), 0, 4, 2,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0424 : BasePool := (.leaf ⟨((6087, -5166, 6030), (-2790,
    -8505, -4470), (7434, 1038, -6615)), 0, 4, 16,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0425 : BasePool := (.node gPool8p57_pool57_part_0423
    gPool8p57_pool57_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0426 : BasePool := (.node gPool8p57_pool57_part_0422
    gPool8p57_pool57_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0427 : BasePool := (.node gPool8p57_pool57_part_0419
    gPool8p57_pool57_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0428 : BasePool := (.leaf ⟨((4455, -2010, -8730), (930,
    9801, -1782), (8910, -18,
    4551)), 0, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0429 : BasePool := (.leaf ⟨((3255, -8550, 4050), (8370,
    4599, 2982), (-4410, 2418, 8649)),
    0, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0430 : BasePool := (.node gPool8p57_pool57_part_0428
    gPool8p57_pool57_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0431 : BasePool := (.leaf ⟨((-1305, 7302, -6714), (-9570,
    855, 2790), (2610, 6786, 6873)),
    0, 5, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0432 : BasePool := (.leaf ⟨((-9705, -2430, 90), (90,
    -729,
    -9978), (2430, -9678, 729)), 0, 6, 1,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0433 : BasePool := (.node gPool8p57_pool57_part_0431
    gPool8p57_pool57_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0434 : BasePool := (.node gPool8p57_pool57_part_0430
    gPool8p57_pool57_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0435 : BasePool := (.leaf ⟨((-2985, 1602, 9414), (8730,
    4455, 2010), (-3870, 8814, -2727)),
    0, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0436 : BasePool := (.leaf ⟨((-855, -5982, -7974), (-1770,
    -7785, 6030), (-9810, 1926, -393)), 0, 6,
    12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0437 : BasePool := (.node gPool8p57_pool57_part_0435
    gPool8p57_pool57_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0438 : BasePool := (.leaf ⟨((-1305, 6090, 7830), (-9870,
    -9,
    -1638), (-990, -7938, 6009)), 0, 6,
    24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0439 : BasePool := (.leaf ⟨((4595, -7580, 4640), (-8380,
    -5435, -580), (2960, -3620, -8845)), 3, 0, 4,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0440 : BasePool := (.node gPool8p57_pool57_part_0438
    gPool8p57_pool57_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0441 : BasePool := (.node gPool8p57_pool57_part_0437
    gPool8p57_pool57_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0442 : BasePool := (.node gPool8p57_pool57_part_0434
    gPool8p57_pool57_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0443 : BasePool := (.node gPool8p57_pool57_part_0427
    gPool8p57_pool57_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0444 : BasePool := (.node gPool8p57_pool57_part_0412
    gPool8p57_pool57_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0445 : BasePool := (.leaf ⟨((-4045, 1420, -9040), (-8980,
    1285,
    4220), (1760, 9820, 755)), 3, 0, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0446 : BasePool := (.leaf ⟨((-5435, -8380, 580), (-7580,
    4595, -4640),
    (3620, -2960, -8845)), 3, 0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0447 : BasePool := (.node gPool8p57_pool57_part_0445
    gPool8p57_pool57_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0448 : BasePool := (.leaf ⟨((-903, 1746, 9810), (9270,
    -3465, 1470),
    (3654, 9222, -1305)), 0, 1, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0449 : BasePool := (.leaf ⟨((1305, 6090, -7830), (-3714,
    7623, 5310), (9198,
    2214, 3255)), 0, 1, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0450 : BasePool := (.node gPool8p57_pool57_part_0448
    gPool8p57_pool57_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0451 : BasePool := (.node gPool8p57_pool57_part_0447
    gPool8p57_pool57_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0452 : BasePool := (.leaf ⟨((-8793, -4710, -774), (-174,
    -1305,
    9918), (-4770, 8730, 1065)), 0, 2, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0453 : BasePool := (.leaf ⟨((-1287, 3630, -9234), (5034,
    -7785,
    -3762), (-8550, -5130, -825)), 0, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0454 : BasePool := (.node gPool8p57_pool57_part_0452
    gPool8p57_pool57_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0455 : BasePool := (.leaf ⟨((5895, 3090, 7470), (-7626,
    5193, 3870), (-2682, -7974, 5415)), 0, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0456 : BasePool := (.leaf ⟨((-3255, -5310, -7830),
    (-2214,
    -7623, 6090), (-9198, 3714, 1305)), 0, 4, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0457 : BasePool := (.node gPool8p57_pool57_part_0455
    gPool8p57_pool57_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0458 : BasePool := (.node gPool8p57_pool57_part_0454
    gPool8p57_pool57_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0459 : BasePool := (.node gPool8p57_pool57_part_0451
    gPool8p57_pool57_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0460 : BasePool := (.leaf ⟨((-855,
    -5982, 7974), (-1770, -7785, -6030), (9810, -1926, -393)), 0, 5, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0461 : BasePool := (.leaf ⟨((-2295,
    9138, -3366), (3930, -2295, -8910), (-8910, -3366, -3063)), 0, 5, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0462 : BasePool := (.node gPool8p57_pool57_part_0460
    gPool8p57_pool57_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0463 : BasePool := (.leaf ⟨((-2295, -9486, 2202), (-2790,
    -1527, -9486), (9330, -2790, -2295)), 0, 5, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0464 : BasePool := (.leaf ⟨((3307, 1120, 9376), (4640,
    -8845, -580), (8224, 4540, -3443)), 1, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0465 : BasePool := (.node gPool8p57_pool57_part_0463
    gPool8p57_pool57_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0466 : BasePool := (.node gPool8p57_pool57_part_0462
    gPool8p57_pool57_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0467 : BasePool := (.leaf ⟨((-7675, -5380, 3500), (5524,
    -8315, -668), (3268, 1420, 9349)), 1, 2, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0468 : BasePool := (.leaf ⟨((1019, -8980, 4292), (-8708,
    1285, 4756), (-4820, -4220, -7685)), 1, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0469 : BasePool := (.node gPool8p57_pool57_part_0467
    gPool8p57_pool57_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0470 : BasePool := (.leaf ⟨((6643, -5840, -4676), (7280,
    3605, 5840), (-1724, -7280, 6643)), 1, 2, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0471 : BasePool := (.leaf ⟨((-3277, 4640, -8236), (4640,
    -6805, -5680), (-8236, -5680, 77)), 1, 2, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0472 : BasePool := (.node gPool8p57_pool57_part_0470
    gPool8p57_pool57_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0473 : BasePool := (.node gPool8p57_pool57_part_0469
    gPool8p57_pool57_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0474 : BasePool := (.node gPool8p57_pool57_part_0466
    gPool8p57_pool57_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0475 : BasePool := (.node gPool8p57_pool57_part_0459
    gPool8p57_pool57_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0476 : BasePool := (.leaf ⟨((5677, -200, 8236), (6520,
    -6005, -4640), (5036, 8000, -3277)),
    1, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0477 : BasePool := (.leaf ⟨((955, -7220, -6860), (8324,
    -3205, 4532), (-5468, -6140, 5701)), 1, 2,
    11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0478 : BasePool := (.node gPool8p57_pool57_part_0476
    gPool8p57_pool57_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0479 : BasePool := (.leaf ⟨((1595, 6380, -7540), (-2204,
    7675, 6028), (9628, 700, 2629)), 1, 2,
    13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0480 : BasePool := (.leaf ⟨((8557, 4060, -3224), (2780,
    -8845, -3760), (-4376, 2320, -8693)), 1, 2, 14,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0481 : BasePool := (.node gPool8p57_pool57_part_0479
    gPool8p57_pool57_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0482 : BasePool := (.node gPool8p57_pool57_part_0478
    gPool8p57_pool57_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0483 : BasePool := (.leaf ⟨((1301, 4640, 8768), (-32,
    8845,
    -4676), (-9920, 580, 1165)), 1,
    2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0484 : BasePool := (.leaf ⟨((7085, 6920, -1420), (7064,
    -6955, 1352), (-52, -1960, -9811)), 1, 2, 17,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0485 : BasePool := (.node gPool8p57_pool57_part_0483
    gPool8p57_pool57_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0486 : BasePool := (.leaf ⟨((-1715, 2320, 9580), (4336,
    -8555, 2848), (8852, 4640, 461)), 1, 2, 19,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0487 : BasePool := (.leaf ⟨((2827, -4880, -8264), (5680,
    7795, -2660), (7736, -3940, 4973)), 1, 2, 19,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0488 : BasePool := (.node gPool8p57_pool57_part_0486
    gPool8p57_pool57_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0489 : BasePool := (.node gPool8p57_pool57_part_0485
    gPool8p57_pool57_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0490 : BasePool := (.node gPool8p57_pool57_part_0482
    gPool8p57_pool57_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0491 : BasePool := (.leaf ⟨((-9965, -680, 580), (-56,
    6955,
    7192), (-892, 7160,
    -6931)), 1, 2, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0492 : BasePool := (.leaf ⟨((4309, 6280, -6488), (-8488,
    365, -5284), (-3080, 7780,
    5485)), 1, 2, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0493 : BasePool := (.node gPool8p57_pool57_part_0491
    gPool8p57_pool57_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0494 : BasePool := (.leaf ⟨((2059, 5800, 7888), (-8488,
    5075, -1516), (-4880,
    -6380, 5965)), 1, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0495 : BasePool := (.leaf ⟨((-43, -760, -9976), (-6040,
    7955, -580), (7976, 6020,
    -493)), 1, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0496 : BasePool := (.node gPool8p57_pool57_part_0494
    gPool8p57_pool57_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0497 : BasePool := (.node gPool8p57_pool57_part_0493
    gPool8p57_pool57_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0498 : BasePool := (.leaf ⟨((4309, -3080, 8488), (6488,
    -5485, -5284),
    (6280, 7780, -365)), 1, 3, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0499 : BasePool := (.leaf ⟨((-3763, -4480, -8116),
    (-8000,
    5995, 400), (4684,
    6640, -5837)), 1, 3, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0500 : BasePool := (.node gPool8p57_pool57_part_0498
    gPool8p57_pool57_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0501 : BasePool := (.leaf ⟨((-7021, 3080, 6428), (2072,
    9515, -2296),
    (-6820, -280, -7315)), 1, 3, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0502 : BasePool := (.leaf ⟨((77, -5680, -8236), (-5680,
    -6805, 4640),
    (-8236, 4640, -3277)), 1, 3, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0503 : BasePool := (.node gPool8p57_pool57_part_0501
    gPool8p57_pool57_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0504 : BasePool := (.node gPool8p57_pool57_part_0500
    gPool8p57_pool57_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0505 : BasePool := (.node gPool8p57_pool57_part_0497
    gPool8p57_pool57_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0506 : BasePool := (.node gPool8p57_pool57_part_0490
    gPool8p57_pool57_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0507 : BasePool := (.node gPool8p57_pool57_part_0475
    gPool8p57_pool57_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0508 : BasePool := (.node gPool8p57_pool57_part_0444
    gPool8p57_pool57_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0509 : BasePool := (.node gPool8p57_pool57_part_0381
    gPool8p57_pool57_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p57_pool57_part_0510 : BasePool := (.node gPool8p57_pool57_part_0254
    gPool8p57_pool57_part_0509)

/-- Generated certificate root. -/
noncomputable def pool57 : BasePool := gPool8p57_pool57_part_0510

theorem pool57_ok : poolValid 23 29 dirs23 dirs29 pool57 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
