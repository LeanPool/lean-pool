/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p98 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool98` for the quad geo pool8p98 case. -/
noncomputable abbrev gPool8p98_pool98_part_0000 : BasePool := (.leaf ⟨((-245, 6640, -7480), (-10000,
    -13, 316), (200, 7484, 6637)), 2, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0001 : BasePool := (.leaf ⟨((4165, 4156, -8092), (-8780,
    4165,
    -2380), (2380, 8092, 5381)), 2, 5, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0002 : BasePool := (.node gPool8p98_pool98_part_0000
    gPool8p98_pool98_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0003 : BasePool := (.leaf ⟨((-5509, 2188, 8060), (5380,
    8315,
    1420), (-6388, 5116, -5755)), 3, 1, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0004 : BasePool := (.leaf ⟨((-8749, 568, 4820), (4360,
    -3445, 8320),
    (2132, 9376, 2765)), 3, 1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0005 : BasePool := (.node gPool8p98_pool98_part_0003
    gPool8p98_pool98_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0006 : BasePool := (.node gPool8p98_pool98_part_0002
    gPool8p98_pool98_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0007 : BasePool := (.leaf ⟨((-8645, 4940, -980), (4732,
    7301,
    -4940), (-1724, -4732, -8645)), 3, 1, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0008 : BasePool := (.leaf ⟨((8309, -5288, 1760), (-3560,
    -2605,
    8980), (-4288, -8084, -4045)), 3, 1, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0009 : BasePool := (.node gPool8p98_pool98_part_0007
    gPool8p98_pool98_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0010 : BasePool := (.leaf ⟨((4819, 8120, -3308), (-8392,
    5365, 944), (2540, 2320, 9395)), 3, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0011 : BasePool := (.leaf ⟨((5491, 5600, -6212), (-5312,
    8075,
    2584), (6460, 1880, 7405)), 3, 2, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0012 : BasePool := (.node gPool8p98_pool98_part_0010
    gPool8p98_pool98_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0013 : BasePool := (.node gPool8p98_pool98_part_0009
    gPool8p98_pool98_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0014 : BasePool := (.node gPool8p98_pool98_part_0006
    gPool8p98_pool98_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0015 : BasePool := (.leaf ⟨((139, 4040, -9152),
    (9848, 1555, 836), (1760, -9020, -3955)), 3, 3, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0016 : BasePool := (.leaf ⟨((9965, -872, -196), (680,
    8821, -4672), (580, 4640, 8845)), 3, 5, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0017 : BasePool := (.node gPool8p98_pool98_part_0015
    gPool8p98_pool98_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0018 : BasePool := (.leaf ⟨((-245, 2000, -9800), (6160,
    -7693, -1724), (-7880, -6076, -1043)), 3, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0019 : BasePool := (.leaf ⟨((-9515, 2072, 2296), (3080,
    7021, 6428), (-280, 6820, -7315)), 3, 5, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0020 : BasePool := (.node gPool8p98_pool98_part_0018
    gPool8p98_pool98_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0021 : BasePool := (.node gPool8p98_pool98_part_0017
    gPool8p98_pool98_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0022 : BasePool := (.leaf ⟨((9845, -1280,
    -1240), (1760, 8077, 5636), (280, -5764, 8173)), 3, 5, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0023 : BasePool := (.leaf ⟨((-2605, 1684, 9512),
    (9580, 1715, 2320), (-1240, 9712, -2059)), 3, 5, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0024 : BasePool := (.node gPool8p98_pool98_part_0022
    gPool8p98_pool98_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0025 : BasePool := (.leaf ⟨((-5075, -1516,
    8488), (6380, 5965, 4880), (-5800, 7888, -2059)), 3, 6, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0026 : BasePool := (.leaf ⟨((-245, -7480, 6640),
    (200, 6637, 7484), (-10000, 316, -13)), 3, 6, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0027 : BasePool := (.node gPool8p98_pool98_part_0025
    gPool8p98_pool98_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0028 : BasePool := (.node gPool8p98_pool98_part_0024
    gPool8p98_pool98_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0029 : BasePool := (.node gPool8p98_pool98_part_0021
    gPool8p98_pool98_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0030 : BasePool := (.node gPool8p98_pool98_part_0014
    gPool8p98_pool98_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0031 : BasePool := (.leaf ⟨((-9595, -2660, -980), (2828,
    -9221, -2660), (-196, -2828, 9595)), 4, 1, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0032 : BasePool := (.leaf ⟨((8005, -4060, -4420), (-2708,
    -9019, 3380), (-5356, -1508, -8315)), 4, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0033 : BasePool := (.node gPool8p98_pool98_part_0031
    gPool8p98_pool98_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0034 : BasePool := (.leaf ⟨((7531, -592, 6560), (-3760,
    7795, 5020), (-5408, -6244, 5645)), 4, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0035 : BasePool := (.leaf ⟨((365, -7580, 6520), (-4388,
    5741, 6920), (-8984, -3112, -3115)), 4, 1, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0036 : BasePool := (.node gPool8p98_pool98_part_0034
    gPool8p98_pool98_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0037 : BasePool := (.node gPool8p98_pool98_part_0033
    gPool8p98_pool98_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0038 : BasePool := (.leaf ⟨((6227, -7064, -3380), (-7336,
    -6773, 640), (-2740, 2080, -9395)), 4, 1, 14,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0039 : BasePool := (.leaf ⟨((3323, 8764, -3500), (-1036,
    4027, 9100), (9380, -2660, 2245)), 4, 1, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0040 : BasePool := (.node gPool8p98_pool98_part_0038
    gPool8p98_pool98_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0041 : BasePool := (.leaf ⟨((8837, 3700, 2884), (260,
    5755,
    -8180), (-4684, 7300, 4987)), 4, 3, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0042 : BasePool := (.leaf ⟨((-5485, -8120, 2020), (-8072,
    5771, 1280), (-2204, -928, -9715)), 4, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0043 : BasePool := (.node gPool8p98_pool98_part_0041
    gPool8p98_pool98_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0044 : BasePool := (.node gPool8p98_pool98_part_0040
    gPool8p98_pool98_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0045 : BasePool := (.node gPool8p98_pool98_part_0037
    gPool8p98_pool98_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0046 : BasePool := (.leaf ⟨((-6773, -7336, -640), (-7064,
    6227, 3380), (-2080, 2740,
    -9395)), 4, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0047 : BasePool := (.leaf ⟨((7795, 6140, 1280), (-6268,
    7699, 1240), (-224, -1768, 9845)),
    4, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0048 : BasePool := (.node gPool8p98_pool98_part_0046
    gPool8p98_pool98_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0049 : BasePool := (.leaf ⟨((3853, 8996, -2080), (4004,
    403,
    9160), (8320, -4360, -3445)),
    4, 4, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0050 : BasePool := (.leaf ⟨((43, 7976, -6040), (9976,
    -493,
    -580), (-760, -6020, -7955)), 4, 4,
    21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0051 : BasePool := (.node gPool8p98_pool98_part_0049
    gPool8p98_pool98_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0052 : BasePool := (.node gPool8p98_pool98_part_0048
    gPool8p98_pool98_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0053 : BasePool := (.leaf ⟨((9925, -1156, -508), (620,
    955,
    9940), (-1100, -9892,
    1019)), 4, 5, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0054 : BasePool := (.leaf ⟨((3595, 9320, 560), (7960,
    -3373,
    5036), (4880, -1364, -8627)),
    4, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0055 : BasePool := (.node gPool8p98_pool98_part_0053
    gPool8p98_pool98_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0056 : BasePool := (.leaf ⟨((9845, 832, 1576), (1760,
    -3149,
    -9332), (-280, 9460, -3245)),
    4, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0057 : BasePool := (.leaf ⟨((-8315, -5116, -2188),
    (-1420,
    5755, -8060), (5380, -6388, -5509)), 4,
    5, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0058 : BasePool := (.node gPool8p98_pool98_part_0056
    gPool8p98_pool98_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0059 : BasePool := (.node gPool8p98_pool98_part_0055
    gPool8p98_pool98_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0060 : BasePool := (.node gPool8p98_pool98_part_0052
    gPool8p98_pool98_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0061 : BasePool := (.node gPool8p98_pool98_part_0045
    gPool8p98_pool98_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0062 : BasePool := (.node gPool8p98_pool98_part_0030
    gPool8p98_pool98_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0063 : BasePool := (.leaf ⟨((8075, 4864, 3352), (-1120,
    6835,
    -7220), (-5800, 5452, 6061)), 4, 5, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0064 : BasePool := (.leaf ⟨((1925, 8932, -4076), (2900,
    3451, 8932),
    (9380, -2900, -1925)), 4, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0065 : BasePool := (.node gPool8p98_pool98_part_0063
    gPool8p98_pool98_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0066 : BasePool := (.leaf ⟨((-7085, -6796, 1928), (-1420,
    4045,
    9040), (-6920, 6128, -3829)), 4, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0067 : BasePool := (.leaf ⟨((-855, -3510, 9330), (4446,
    8247, 3510),
    (-8922, 4446, 855)), 0, 4, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0068 : BasePool := (.node gPool8p98_pool98_part_0066
    gPool8p98_pool98_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0069 : BasePool := (.node gPool8p98_pool98_part_0065
    gPool8p98_pool98_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0070 : BasePool := (.leaf ⟨((-2745, -9570, 990), (8250,
    -2871,
    -4878), (4950, -522, 8679)), 0, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0071 : BasePool := (.leaf ⟨((5125, 8380, 1900), (-2036,
    -965, 9748),
    (8348, -5380, 1211)), 1, 3, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0072 : BasePool := (.node gPool8p98_pool98_part_0070
    gPool8p98_pool98_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0073 : BasePool := (.leaf ⟨((-1453, -7720, -6196),
    (-9800,
    2005,
    -200), (1396, 6040, -7853)), 1, 3, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0074 : BasePool := (.leaf ⟨((-9205, 1880, 3440), (1880,
    -5587, 8084),
    (3440, 8084, 4787)), 1, 5, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0075 : BasePool := (.node gPool8p98_pool98_part_0073
    gPool8p98_pool98_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0076 : BasePool := (.node gPool8p98_pool98_part_0072
    gPool8p98_pool98_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0077 : BasePool := (.node gPool8p98_pool98_part_0069
    gPool8p98_pool98_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0078 : BasePool := (.leaf ⟨((5965, 7732, 2176),
    (-7220, 6349, -2768), (-3520, 80, 9365)), 1, 5, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0079 : BasePool := (.leaf ⟨((-3083, -8744, -3760),
    (7256, -4717, 5020), (-6160, -1180, 7795)), 2, 1, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0080 : BasePool := (.node gPool8p98_pool98_part_0078
    gPool8p98_pool98_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0081 : BasePool := (.leaf ⟨((8635, 580,
    -5020), (-5044, 1595, -8492), (308, 9860, 1669)), 2, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0082 : BasePool := (.leaf ⟨((-955, 7580, 6460),
    (4564, -5435, 7052), (8852, 3620, -2939)), 2, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0083 : BasePool := (.node gPool8p98_pool98_part_0081
    gPool8p98_pool98_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0084 : BasePool := (.node gPool8p98_pool98_part_0080
    gPool8p98_pool98_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0085 : BasePool := (.leaf ⟨((1939,
    -7880, 5852), (9448, 3115, 1064), (-2660, 5320, 8045)), 2, 2, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0086 : BasePool := (.leaf ⟨((2605, -9320,
    2540), (2104, 3115, 9272), (-9428, -1880, 2771)), 2, 2, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0087 : BasePool := (.node gPool8p98_pool98_part_0085
    gPool8p98_pool98_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0088 : BasePool := (.leaf ⟨((-307, -9040,
    4276), (10000, -245, 200), (-76, 4280, 9043)), 2, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0089 : BasePool := (.leaf ⟨((1595, 6380, 7540),
    (-9724, -325, 2332), (1732, -7700, 6149)), 2, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0090 : BasePool := (.node gPool8p98_pool98_part_0088
    gPool8p98_pool98_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0091 : BasePool := (.node gPool8p98_pool98_part_0087
    gPool8p98_pool98_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0092 : BasePool := (.node gPool8p98_pool98_part_0084
    gPool8p98_pool98_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0093 : BasePool := (.node gPool8p98_pool98_part_0077
    gPool8p98_pool98_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0094 : BasePool := (.leaf ⟨((5965, 76, -8032), (-7220,
    4435,
    -5320), (3520, 8968, 2699)), 2, 5, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0095 : BasePool := (.leaf ⟨((-3973, 8236, 4060), (-7036,
    -5573, 4420), (5900, -1100, 8005)), 4, 1, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0096 : BasePool := (.node gPool8p98_pool98_part_0094
    gPool8p98_pool98_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0097 : BasePool := (.leaf ⟨((7547, 1460, -6404), (2180,
    8645, 4540), (6196, -4820, 6203)), 2, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0098 : BasePool := (.leaf ⟨((5435, -8380, 580), (-7444,
    -5125, -4292), (3892, 1900, -9019)), 2, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0099 : BasePool := (.node gPool8p98_pool98_part_0097
    gPool8p98_pool98_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0100 : BasePool := (.node gPool8p98_pool98_part_0096
    gPool8p98_pool98_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0101 : BasePool := (.leaf ⟨((6955, -6920, -1960), (-5320,
    -3115, -7880), (4840, 6520, -5845)), 2, 0, 23,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0102 : BasePool := (.leaf ⟨((2885, -9580, 20), (8516,
    2555,
    -4588), (4388, 1340, 8891)), 1, 3, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0103 : BasePool := (.node gPool8p98_pool98_part_0101
    gPool8p98_pool98_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0104 : BasePool := (.leaf ⟨((-3083, -7256, 6160), (-8744,
    4717, 1180), (-3760, -5020, -7795)), 1, 4, 15,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0105 : BasePool := (.leaf ⟨((-9925, 1100, -620), (-508,
    1019, 9940), (1156, 9892, -955)), 2, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0106 : BasePool := (.node gPool8p98_pool98_part_0104
    gPool8p98_pool98_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0107 : BasePool := (.node gPool8p98_pool98_part_0103
    gPool8p98_pool98_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0108 : BasePool := (.node gPool8p98_pool98_part_0100
    gPool8p98_pool98_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0109 : BasePool := (.leaf ⟨((-1165, -580, -9920), (7108,
    6931, -1240), (6944, -7192, -395)),
    2, 4, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0110 : BasePool := (.leaf ⟨((6635, 5680, 4880), (2416,
    -7795, 5788), (7088, -2660, -6541)), 3, 2,
    19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0111 : BasePool := (.node gPool8p98_pool98_part_0109
    gPool8p98_pool98_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0112 : BasePool := (.leaf ⟨((4973, -8264, -2660), (7736,
    2827, 5680), (-3940, -4880, 7795)), 4,
    4, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0113 : BasePool := (.leaf ⟨((-365, 4388, 8984), (7580,
    -5741, 3112), (6520, 6920, -3115)), 4, 5, 6,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0114 : BasePool := (.node gPool8p98_pool98_part_0112
    gPool8p98_pool98_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0115 : BasePool := (.node gPool8p98_pool98_part_0111
    gPool8p98_pool98_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0116 : BasePool := (.leaf ⟨((4599, 8682, -1890), (5982,
    -4599, -6570), (-6570, 1890, -7305)),
    0, 1, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0117 : BasePool := (.leaf ⟨((-9205, -1880, -3440),
    (-1880,
    -5587, 8084), (-3440, 8084, 4787)), 4,
    5, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0118 : BasePool := (.node gPool8p98_pool98_part_0116
    gPool8p98_pool98_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0119 : BasePool := (.leaf ⟨((-83, 3256, 9460), (-9944,
    -1067, 280), (1100, -9400, 3245)), 1,
    1, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0120 : BasePool := (.leaf ⟨((-5125, 284, -8588), (5620,
    7675, -3100), (6500, -6412, -4091)), 2, 5,
    19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0121 : BasePool := (.node gPool8p98_pool98_part_0119
    gPool8p98_pool98_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0122 : BasePool := (.node gPool8p98_pool98_part_0118
    gPool8p98_pool98_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0123 : BasePool := (.node gPool8p98_pool98_part_0115
    gPool8p98_pool98_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0124 : BasePool := (.node gPool8p98_pool98_part_0108
    gPool8p98_pool98_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0125 : BasePool := (.node gPool8p98_pool98_part_0093
    gPool8p98_pool98_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0126 : BasePool := (.node gPool8p98_pool98_part_0062
    gPool8p98_pool98_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0127 : BasePool := (.leaf ⟨((5577, 3150, -7686), (-1386,
    -8775, -4602), (-8190, 3630, -4455)), 0, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0128 : BasePool := (.leaf ⟨((1675, -9800, -1120), (9352,
    1939, -2980), (3136, -548, 9485)), 2, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0129 : BasePool := (.node gPool8p98_pool98_part_0127
    gPool8p98_pool98_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0130 : BasePool := (.leaf ⟨((4147, -8896, 1940), (-6496,
    -1397, 7480), (-6380, -4360, -6355)), 4, 4, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0131 : BasePool := (.leaf ⟨((-3451, -8468, -4060),
    (-2900,
    5075, -8120), (8932, -1624, -4205)), 3, 1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0132 : BasePool := (.node gPool8p98_pool98_part_0130
    gPool8p98_pool98_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0133 : BasePool := (.node gPool8p98_pool98_part_0129
    gPool8p98_pool98_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0134 : BasePool := (.leaf ⟨((-5365, -6728,
    -5104), (-8120, 5771, 928), (2320, 4640, -8555)), 3, 5, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0135 : BasePool := (.leaf ⟨((8435, -4480, 2980),
    (-80, -5645, -8260), (5380, 6940, -4795)), 2, 0, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0136 : BasePool := (.node gPool8p98_pool98_part_0134
    gPool8p98_pool98_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0137 : BasePool := (.leaf ⟨((5755, 2636, 7748),
    (-3620, -7675, 5300), (7340, -5852, -3461)), 4, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0138 : BasePool := (.leaf ⟨((5125, -2036, -8348),
    (8380, -965, 5380), (-1900, -9748, 1211)), 1, 5, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0139 : BasePool := (.node gPool8p98_pool98_part_0137
    gPool8p98_pool98_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0140 : BasePool := (.node gPool8p98_pool98_part_0136
    gPool8p98_pool98_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0141 : BasePool := (.node gPool8p98_pool98_part_0133
    gPool8p98_pool98_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0142 : BasePool := (.leaf ⟨((7885, 4276, -4432), (-2380,
    -4525, -8600), (-5680, 7832, -2549)), 2, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0143 : BasePool := (.leaf ⟨((-7181, 4892, 4960), (6940,
    5645, 4480), (-608, 6656, -7445)), 3, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0144 : BasePool := (.node gPool8p98_pool98_part_0142
    gPool8p98_pool98_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0145 : BasePool := (.leaf ⟨((2125, 9632, -1676), (-8000,
    2699, 5368), (5620, 200, 8275)), 3, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0146 : BasePool := (.leaf ⟨((8339,
    -5348, -1400), (-4060, -4205, -8120), (3752, 7336, -5675)), 4, 1, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0147 : BasePool := (.node gPool8p98_pool98_part_0145
    gPool8p98_pool98_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0148 : BasePool := (.node gPool8p98_pool98_part_0144
    gPool8p98_pool98_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0149 : BasePool := (.leaf ⟨((4525, -5452, 7064), (3700,
    -6061, -7048), (8120, 5800, -725)), 4, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0150 : BasePool := (.leaf ⟨((3115, -3112, -8984), (-6920,
    5741, -4388), (6520, 7580, -365)), 3, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0151 : BasePool := (.node gPool8p98_pool98_part_0149
    gPool8p98_pool98_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0152 : BasePool := (.leaf ⟨((7335, -1530, 6630), (-5202,
    -7545, 4014), (4386, -6390, -6327)), 0, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0153 : BasePool := (.leaf ⟨((-9613, -784, 2660), (784,
    8437,
    5320), (-2660, 5320, -8045)), 1, 1, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0154 : BasePool := (.node gPool8p98_pool98_part_0152
    gPool8p98_pool98_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0155 : BasePool := (.node gPool8p98_pool98_part_0151
    gPool8p98_pool98_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0156 : BasePool := (.node gPool8p98_pool98_part_0148
    gPool8p98_pool98_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0157 : BasePool := (.node gPool8p98_pool98_part_0141
    gPool8p98_pool98_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0158 : BasePool := (.leaf ⟨((5741, 6920, 4388), (3112,
    3115,
    -8984), (-7580, 6520,
    -365)), 1, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0159 : BasePool := (.leaf ⟨((9811, 1420, -1352), (52,
    -7085,
    -7064), (-1960, 6920, -6955)),
    1, 2, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0160 : BasePool := (.node gPool8p98_pool98_part_0158
    gPool8p98_pool98_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0161 : BasePool := (.leaf ⟨((-9461, -200, -3248), (-1352,
    9325, 3364), (2960, 3620,
    -8845)), 1, 2, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0162 : BasePool := (.leaf ⟨((7301, -6820, -532), (4468,
    4165, 7924), (-5180, -6020,
    6085)), 1, 2, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0163 : BasePool := (.node gPool8p98_pool98_part_0161
    gPool8p98_pool98_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0164 : BasePool := (.node gPool8p98_pool98_part_0160
    gPool8p98_pool98_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0165 : BasePool := (.leaf ⟨((2477, -3160, 9164), (3160,
    9205, 2320),
    (-9164, 2320, 3277)), 1, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0166 : BasePool := (.leaf ⟨((-6955, -2584, -6712), (5320,
    4435, -7220), (4840,
    -8588, -1709)), 1, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0167 : BasePool := (.node gPool8p98_pool98_part_0165
    gPool8p98_pool98_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0168 : BasePool := (.leaf ⟨((-9205, -3568, -1624), (560,
    -5299, 8468),
    (-3880, 7700, 5075)), 1, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0169 : BasePool := (.leaf ⟨((8275, 5368, -1676), (200,
    2699,
    9632), (5620,
    -8000, 2125)), 1, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0170 : BasePool := (.node gPool8p98_pool98_part_0168
    gPool8p98_pool98_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0171 : BasePool := (.node gPool8p98_pool98_part_0167
    gPool8p98_pool98_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0172 : BasePool := (.node gPool8p98_pool98_part_0164
    gPool8p98_pool98_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0173 : BasePool := (.leaf ⟨((5365, -6728, 5104), (4280,
    7379, 5228), (-7280, -620, 6835)), 1, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0174 : BasePool := (.leaf ⟨((-3781, 892, -9220), (3700,
    9275,
    -620), (8492, -3644, -3835)), 3, 1, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0175 : BasePool := (.node gPool8p98_pool98_part_0173
    gPool8p98_pool98_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0176 : BasePool := (.leaf ⟨((-3205, 9460, -580), (-7172,
    -2821, -6380), (-6196, -1628, 7685)), 3, 1, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0177 : BasePool := (.leaf ⟨((-1669, 5908, -7900), (-9220,
    1915, 3380), (3508, 7844, 5125)), 3, 1, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0178 : BasePool := (.node gPool8p98_pool98_part_0176
    gPool8p98_pool98_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0179 : BasePool := (.node gPool8p98_pool98_part_0175
    gPool8p98_pool98_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0180 : BasePool := (.leaf ⟨((4781, -392, 8780),
    (-7880, 4235, 4480), (-3892, -9056, 1715)), 3, 1, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0181 : BasePool := (.leaf ⟨((-6283, 6520, 4256),
    (-4040, -7405, 5380), (6656, 1660, 7283)), 3, 2, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0182 : BasePool := (.node gPool8p98_pool98_part_0180
    gPool8p98_pool98_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0183 : BasePool := (.leaf ⟨((-5075, -3880,
    -7700), (-1624, 9205, -3568), (8468, -560, -5299)), 3, 3, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0184 : BasePool := (.leaf ⟨((-9101, 1520,
    3868), (-3632, -7435, -5624), (2020, -6520, 7315)), 3, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0185 : BasePool := (.node gPool8p98_pool98_part_0183
    gPool8p98_pool98_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0186 : BasePool := (.node gPool8p98_pool98_part_0182
    gPool8p98_pool98_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0187 : BasePool := (.node gPool8p98_pool98_part_0179
    gPool8p98_pool98_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0188 : BasePool := (.node gPool8p98_pool98_part_0172
    gPool8p98_pool98_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0189 : BasePool := (.node gPool8p98_pool98_part_0157
    gPool8p98_pool98_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0190 : BasePool := (.leaf ⟨((3245, -3380, 8840), (-5044,
    -8525, -1408), (8008, -4000, -4469)), 3,
    3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0191 : BasePool := (.leaf ⟨((6293, -6800, 3776), (-2320,
    2995, 9260), (-7424, -6700, 307)), 3, 3, 21,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0192 : BasePool := (.node gPool8p98_pool98_part_0190
    gPool8p98_pool98_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0193 : BasePool := (.leaf ⟨((-9605, -1324, -2468), (-580,
    -7685, 6380), (-2740, 6268, 7301)), 3, 6,
    10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0194 : BasePool := (.leaf ⟨((5755, 4700, 6700), (7340,
    -6587, -1684), (3620, 5884, -7237)), 3, 6, 17,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0195 : BasePool := (.node gPool8p98_pool98_part_0193
    gPool8p98_pool98_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0196 : BasePool := (.node gPool8p98_pool98_part_0192
    gPool8p98_pool98_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0197 : BasePool := (.leaf ⟨((-4435, 5320, -7220), (8968,
    2699, -3520), (76, -8032, -5965)),
    4, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0198 : BasePool := (.leaf ⟨((9997, -4, -400), (-4, 10003,
    -200), (400, 200, 9995)), 4, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0199 : BasePool := (.node gPool8p98_pool98_part_0197
    gPool8p98_pool98_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0200 : BasePool := (.leaf ⟨((9107, -824, 4060), (3176,
    -4907, -8120), (2660, 8680, -4205)), 4, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0201 : BasePool := (.leaf ⟨((3323, -3500, 8764), (9380,
    2245, -2660), (-1036, 9100, 4027)), 4, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0202 : BasePool := (.node gPool8p98_pool98_part_0200
    gPool8p98_pool98_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0203 : BasePool := (.node gPool8p98_pool98_part_0199
    gPool8p98_pool98_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0204 : BasePool := (.node gPool8p98_pool98_part_0196
    gPool8p98_pool98_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0205 : BasePool := (.leaf ⟨((1421, -9860, 928), (5372,
    1555,
    8296), (-8320, -680, 5515)), 4,
    2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0206 : BasePool := (.leaf ⟨((-3917, -4960, -7756),
    (-8000,
    6005, 200), (4556, 6280, -6317)), 4, 2, 12,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0207 : BasePool := (.node gPool8p98_pool98_part_0205
    gPool8p98_pool98_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0208 : BasePool := (.leaf ⟨((8819, -4640, 892), (-4192,
    -8555, -3056), (2180, 2320, -9485)), 4, 2,
    16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0209 : BasePool := (.leaf ⟨((-6061, 7960, 52), (-2552,
    -2005, 9464), (7540, 5720, 3245)), 4, 2, 16,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0210 : BasePool := (.node gPool8p98_pool98_part_0208
    gPool8p98_pool98_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0211 : BasePool := (.node gPool8p98_pool98_part_0207
    gPool8p98_pool98_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0212 : BasePool := (.leaf ⟨((-7445, 1280, 6560), (6016,
    -2995, 7412), (2912, 9460, 1459)),
    4, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0213 : BasePool := (.leaf ⟨((2827, -9160, 2864), (-9400,
    -3245, -1100), (1936, -2380, -9523)), 4,
    3, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0214 : BasePool := (.node gPool8p98_pool98_part_0212
    gPool8p98_pool98_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0215 : BasePool := (.leaf ⟨((1595, -2204, 9628), (-6380,
    -7675, -700), (7540, -6028, -2629)),
    4, 5, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0216 : BasePool := (.leaf ⟨((-4025, 8050, 4370), (2254,
    5497, -8050), (-8878, -2254, -4025)), 2,
    1, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0217 : BasePool := (.node gPool8p98_pool98_part_0215
    gPool8p98_pool98_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0218 : BasePool := (.node gPool8p98_pool98_part_0214
    gPool8p98_pool98_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0219 : BasePool := (.node gPool8p98_pool98_part_0211
    gPool8p98_pool98_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0220 : BasePool := (.node gPool8p98_pool98_part_0204
    gPool8p98_pool98_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0221 : BasePool := (.leaf ⟨((8247, 2754, 4950), (1530,
    7335,
    -6630),
    (-5454, 6222, 5625)), 0, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0222 : BasePool := (.leaf ⟨((-9225, 3006, -2442), (-1350,
    3417, 9306),
    (3630, 8910, -2745)), 0, 5, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0223 : BasePool := (.node gPool8p98_pool98_part_0221
    gPool8p98_pool98_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0224 : BasePool := (.leaf ⟨((5741, 4388, -6920), (7580,
    365,
    6520),
    (3112, -8984, -3115)), 2, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0225 : BasePool := (.leaf ⟨((5893, -3476, -7300), (-7676,
    -5243, -3700),
    (-2540, 7780, -5755)), 2, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0226 : BasePool := (.node gPool8p98_pool98_part_0224
    gPool8p98_pool98_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0227 : BasePool := (.node gPool8p98_pool98_part_0223
    gPool8p98_pool98_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0228 : BasePool := (.leaf ⟨((-3595, 3440, 8680), (7792,
    -4019, 4820), (5144, 8492, -1235)), 2, 1, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0229 : BasePool := (.leaf ⟨((-1613, -1760, 9716), (-4640,
    -8555, -2320), (8716, -4880, 563)), 2, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0230 : BasePool := (.node gPool8p98_pool98_part_0228
    gPool8p98_pool98_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0231 : BasePool := (.leaf ⟨((5237, -7720, 3616),
    (-6040, -6355, -4820), (6016, 340, -7987)), 2, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0232 : BasePool := (.leaf ⟨((-7795, -5788, 2416),
    (2660, -6541, -7088), (5680, -4880, 6635)), 2, 5, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0233 : BasePool := (.node gPool8p98_pool98_part_0231
    gPool8p98_pool98_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0234 : BasePool := (.node gPool8p98_pool98_part_0230
    gPool8p98_pool98_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0235 : BasePool := (.node gPool8p98_pool98_part_0227
    gPool8p98_pool98_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0236 : BasePool := (.leaf ⟨((9845, 1280, 1240), (-1760,
    8077, 5636), (-280, -5764, 8173)), 2, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0237 : BasePool := (.leaf ⟨((1595, -580, -9860), (6740,
    -7237, 1516), (-7220, -6884, -763)), 2, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0238 : BasePool := (.node gPool8p98_pool98_part_0236
    gPool8p98_pool98_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0239 : BasePool := (.leaf ⟨((6835, 4864, -5452), (-1120,
    8075, 5800), (7220, -3352, 6061)), 2, 6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0240 : BasePool := (.leaf ⟨((5845, -8120, -40), (-1960,
    -1363, -9716), (7880, 5684, -2387)), 2, 6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0241 : BasePool := (.node gPool8p98_pool98_part_0239
    gPool8p98_pool98_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0242 : BasePool := (.node gPool8p98_pool98_part_0238
    gPool8p98_pool98_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0243 : BasePool := (.leaf ⟨((-3115, 1064, 9448), (-5320,
    8045, -2660), (-7880, -5852, -1939)), 2, 6, 13,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0244 : BasePool := (.leaf ⟨((-6005, 6520, 4640), (-200,
    5677, -8236), (-8000, -5036, -3277)), 2, 6, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0245 : BasePool := (.node gPool8p98_pool98_part_0243
    gPool8p98_pool98_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0246 : BasePool := (.leaf ⟨((3539, -7148, -6040), (-340,
    6355, -7720), (9352, 2936, 2005)), 3, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0247 : BasePool := (.leaf ⟨((-5515, -5720, 6080), (-6248,
    7661, 1540), (-5536, -2948, -7795)), 3, 1, 6,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0248 : BasePool := (.node gPool8p98_pool98_part_0246
    gPool8p98_pool98_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0249 : BasePool := (.node gPool8p98_pool98_part_0245
    gPool8p98_pool98_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0250 : BasePool := (.node gPool8p98_pool98_part_0242
    gPool8p98_pool98_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0251 : BasePool := (.node gPool8p98_pool98_part_0235
    gPool8p98_pool98_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0252 : BasePool := (.node gPool8p98_pool98_part_0220
    gPool8p98_pool98_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0253 : BasePool := (.node gPool8p98_pool98_part_0189
    gPool8p98_pool98_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0254 : BasePool := (.node gPool8p98_pool98_part_0126
    gPool8p98_pool98_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0255 : BasePool := (.leaf ⟨((8467, 1256, -5180),
    (-3256, 8917, -3160), (4220, 4360, 7955)), 3, 1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0256 : BasePool := (.leaf ⟨((1595, -6380, -7540),
    (9724, -325, 2332), (-1732, -7700, 6149)), 3, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0257 : BasePool := (.node gPool8p98_pool98_part_0255
    gPool8p98_pool98_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0258 : BasePool := (.leaf ⟨((-395, 9920, 1240),
    (-6944, -1165, 7108), (7192, -580, 6931)), 3, 2, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0259 : BasePool := (.leaf ⟨((-2317, 6820, 6944), (6820,
    -3955, 6160), (6944, 6160, -3733)), 3, 2, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0260 : BasePool := (.node gPool8p98_pool98_part_0258
    gPool8p98_pool98_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0261 : BasePool := (.node gPool8p98_pool98_part_0257
    gPool8p98_pool98_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0262 : BasePool := (.leaf ⟨((7163, -5684,
    -4060), (1316, -4613, 8780), (-6860, -6820, -2555)), 3, 4, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0263 : BasePool := (.leaf ⟨((-371, 6128,
    7900), (-5680, -6635, 4880), (8228, -4304, 3725)), 3, 4, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0264 : BasePool := (.node gPool8p98_pool98_part_0262
    gPool8p98_pool98_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0265 : BasePool := (.leaf ⟨((9677,
    -2036, 1520), (-1036, -8627, -4960), (2320, 4640, -8555)), 3, 4, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0266 : BasePool := (.leaf ⟨((-9461,
    3248, -200), (2960, 8845, 3620), (1352, 3364, -9325)), 3, 4, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0267 : BasePool := (.node gPool8p98_pool98_part_0265
    gPool8p98_pool98_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0268 : BasePool := (.node gPool8p98_pool98_part_0264
    gPool8p98_pool98_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0269 : BasePool := (.node gPool8p98_pool98_part_0261
    gPool8p98_pool98_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0270 : BasePool := (.leaf ⟨((-9395, 20, -3440), (-2540,
    6707, 6976), (2320, 7424, -6293)), 3, 5, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0271 : BasePool := (.leaf ⟨((5965, -8032, 76), (3520,
    2699,
    8968), (-7220, -5320, 4435)), 3, 6, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0272 : BasePool := (.node gPool8p98_pool98_part_0270
    gPool8p98_pool98_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0273 : BasePool := (.leaf ⟨((5755, -7300, 3700), (2540,
    5893, 7676), (-7780, -3476, 5243)), 3, 6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0274 : BasePool := (.leaf ⟨((-7085, 1928, 6796), (-6920,
    -3829, -6128), (1420, -9040, 4045)), 3, 6, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0275 : BasePool := (.node gPool8p98_pool98_part_0273
    gPool8p98_pool98_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0276 : BasePool := (.node gPool8p98_pool98_part_0272
    gPool8p98_pool98_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0277 : BasePool := (.leaf ⟨((-3245, 7736, 5452), (-6520,
    -6005, 4640), (6860, -2048, 6989)), 3, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0278 : BasePool := (.leaf ⟨((9395, 640, 3380), (-2080,
    -6773, 7064), (2740, -7336, -6227)), 3, 6, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0279 : BasePool := (.node gPool8p98_pool98_part_0277
    gPool8p98_pool98_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0280 : BasePool := (.leaf ⟨((-8635, -2780, -4220), (3668,
    2299, -9020), (3476, -9332, -965)), 4, 1, 5,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0281 : BasePool := (.leaf ⟨((-3259, 8788, -3500), (8380,
    965, -5380), (-4388, -4684, -7675)), 4, 1, 17,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0282 : BasePool := (.node gPool8p98_pool98_part_0280
    gPool8p98_pool98_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0283 : BasePool := (.node gPool8p98_pool98_part_0279
    gPool8p98_pool98_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0284 : BasePool := (.node gPool8p98_pool98_part_0276
    gPool8p98_pool98_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0285 : BasePool := (.node gPool8p98_pool98_part_0269
    gPool8p98_pool98_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0286 : BasePool := (.leaf ⟨((7027, 6236, 3440), (-164,
    4973,
    -8680), (-7120,
    6040, 3595)), 4, 1, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0287 : BasePool := (.leaf ⟨((-8581, 3940, -3308), (-2092,
    3205, 9244), (4700, 8620,
    -1925)), 4, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0288 : BasePool := (.node gPool8p98_pool98_part_0286
    gPool8p98_pool98_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0289 : BasePool := (.leaf ⟨((7547, -2180, 6196), (-1460,
    8645, 4820), (-6404,
    -4540, 6203)), 4, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0290 : BasePool := (.leaf ⟨((-9331, 3280, -1508), (2992,
    9365, 1856), (2020, 1280,
    -9715)), 4, 2, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0291 : BasePool := (.node gPool8p98_pool98_part_0289
    gPool8p98_pool98_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0292 : BasePool := (.node gPool8p98_pool98_part_0288
    gPool8p98_pool98_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0293 : BasePool := (.leaf ⟨((-8173, 5320, 2236), (5720,
    6955, 4360), (764,
    4840, -8723)), 4, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0294 : BasePool := (.leaf ⟨((-7405, -1880, 6460), (-2584,
    -8075, -5312), (6212,
    -5600, 5491)), 4, 2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0295 : BasePool := (.node gPool8p98_pool98_part_0293
    gPool8p98_pool98_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0296 : BasePool := (.leaf ⟨((7315, -6820, -280), (4004,
    3955, 8272), (-5528,
    -6160, 5621)), 4, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0297 : BasePool := (.leaf ⟨((629, 3160, 9472), (5272,
    7955,
    -3004), (-8480, 5180,
    -1165)), 4, 2, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0298 : BasePool := (.node gPool8p98_pool98_part_0296
    gPool8p98_pool98_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0299 : BasePool := (.node gPool8p98_pool98_part_0295
    gPool8p98_pool98_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0300 : BasePool := (.node gPool8p98_pool98_part_0292
    gPool8p98_pool98_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0301 : BasePool := (.leaf ⟨((7547, -1460, -6404), (-2180,
    8645,
    -4540), (6196, 4820, 6203)), 4, 2, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0302 : BasePool := (.leaf ⟨((139, 4040, 9152), (9848,
    1555,
    -836),
    (-1760, 9020, -3955)), 4, 2, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0303 : BasePool := (.node gPool8p98_pool98_part_0301
    gPool8p98_pool98_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0304 : BasePool := (.leaf ⟨((-8147, 200, 5804), (-5720,
    -2005,
    -7960), (1004, -9800, 1747)), 4, 2, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0305 : BasePool := (.leaf ⟨((-7403, 6560, -1504), (-1760,
    -4045,
    -8980), (-6496, -6380, 4147)), 4, 2, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0306 : BasePool := (.node gPool8p98_pool98_part_0304
    gPool8p98_pool98_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0307 : BasePool := (.node gPool8p98_pool98_part_0303
    gPool8p98_pool98_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0308 : BasePool := (.leaf ⟨((-5435, 7580, 3620),
    (-4564, 955, -8852), (-7052, -6460, 2939)), 4, 2, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0309 : BasePool := (.leaf ⟨((-6293, 7424, -2320),
    (6976, 6707, 2540), (3440, -20, -9395)), 4, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0310 : BasePool := (.node gPool8p98_pool98_part_0308
    gPool8p98_pool98_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0311 : BasePool := (.leaf ⟨((-5611, -7952, 2320),
    (-8240, 5645, -580), (-848, -2236, -9715)), 4, 4, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0312 : BasePool := (.leaf ⟨((-3949, 7132, 5800), (2020,
    -5485, 8120), (8968, 4376, 725)), 4, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0313 : BasePool := (.node gPool8p98_pool98_part_0311
    gPool8p98_pool98_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0314 : BasePool := (.node gPool8p98_pool98_part_0310
    gPool8p98_pool98_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0315 : BasePool := (.node gPool8p98_pool98_part_0307
    gPool8p98_pool98_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0316 : BasePool := (.node gPool8p98_pool98_part_0300
    gPool8p98_pool98_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0317 : BasePool := (.node gPool8p98_pool98_part_0285
    gPool8p98_pool98_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0318 : BasePool := (.leaf ⟨((6587, 5884, -4700), (1684,
    -7237, -6700), (-7340, 3620, -5755)), 4, 4, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0319 : BasePool := (.leaf ⟨((-755, 2048, 9764), (-1760,
    9611, -2152), (-9820, -1880, -365)), 4, 5, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0320 : BasePool := (.node gPool8p98_pool98_part_0318
    gPool8p98_pool98_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0321 : BasePool := (.leaf ⟨((5435, -7052, 4564), (3620,
    -2939, -8852), (7580, 6460, 955)), 4, 5, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0322 : BasePool := (.leaf ⟨((-2675, -5380, -8000),
    (-6500,
    -5125, 5620), (-7120, 6700, -2125)), 3, 0, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0323 : BasePool := (.node gPool8p98_pool98_part_0321
    gPool8p98_pool98_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0324 : BasePool := (.node gPool8p98_pool98_part_0320
    gPool8p98_pool98_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0325 : BasePool := (.leaf ⟨((5577, -3150, 7686), (1386,
    -8775, -4602), (8190, 3630, -4455)), 0, 2, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0326 : BasePool := (.leaf ⟨((-3277, -8236, 4640), (-8236,
    77, -5680), (4640, -5680, -6805)), 1, 1, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0327 : BasePool := (.node gPool8p98_pool98_part_0325
    gPool8p98_pool98_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0328 : BasePool := (.leaf ⟨((-3445, -8320, -4360), (9376,
    -2765, -2132), (568, -4820, 8749)), 1, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0329 : BasePool := (.leaf ⟨((2771, 1880, 9428), (9272,
    -3115, -2104), (2540, 9320, -2605)), 1, 2, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0330 : BasePool := (.node gPool8p98_pool98_part_0328
    gPool8p98_pool98_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0331 : BasePool := (.node gPool8p98_pool98_part_0327
    gPool8p98_pool98_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0332 : BasePool := (.node gPool8p98_pool98_part_0324
    gPool8p98_pool98_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0333 : BasePool := (.leaf ⟨((2827, 9400, 1936), (-9160,
    3245, -2380), (-2864, -1100, 9523)),
    1, 2, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0334 : BasePool := (.leaf ⟨((-7027, -7120, 164), (-3440,
    3595, 8680), (-6236, 6040, -4973)), 1, 2,
    24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0335 : BasePool := (.node gPool8p98_pool98_part_0333
    gPool8p98_pool98_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0336 : BasePool := (.leaf ⟨((9779, 1760, 1172), (-928,
    8555,
    -5104), (-1900, 4880, 8525)), 1, 2,
    24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0337 : BasePool := (.leaf ⟨((7301, 5180, -4468), (532,
    6085,
    7924), (6820, -6020, 4165)), 1, 3, 12,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0338 : BasePool := (.node gPool8p98_pool98_part_0336
    gPool8p98_pool98_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0339 : BasePool := (.node gPool8p98_pool98_part_0335
    gPool8p98_pool98_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0340 : BasePool := (.leaf ⟨((-9325, 3620, 200), (-356,
    -365,
    -9992), (-3608, -9320, 469)),
    1, 3, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0341 : BasePool := (.leaf ⟨((-9997, 260, -304), (260,
    -1555,
    -9880), (-304, -9880, 1547)), 1, 3,
    22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0342 : BasePool := (.node gPool8p98_pool98_part_0340
    gPool8p98_pool98_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0343 : BasePool := (.leaf ⟨((9709, -1412, 1960), (700,
    -6125, -7880), (2312, 7784, -5845)), 1,
    4, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0344 : BasePool := (.leaf ⟨((9997, 4, 400), (4, 10003,
    -200), (-400, 200, 9995)), 1, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0345 : BasePool := (.node gPool8p98_pool98_part_0343
    gPool8p98_pool98_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0346 : BasePool := (.node gPool8p98_pool98_part_0342
    gPool8p98_pool98_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0347 : BasePool := (.node gPool8p98_pool98_part_0339
    gPool8p98_pool98_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0348 : BasePool := (.node gPool8p98_pool98_part_0332
    gPool8p98_pool98_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0349 : BasePool := (.leaf ⟨((7675, 700, -6380), (-428,
    9979,
    580), (6404, -172,
    7685)), 1, 4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0350 : BasePool := (.leaf ⟨((8075, 5312, -2584), (-5600,
    5491, -6212), (-1880, 6460,
    7405)), 1, 5, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0351 : BasePool := (.node gPool8p98_pool98_part_0349
    gPool8p98_pool98_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0352 : BasePool := (.leaf ⟨((8845, 4540, 1120), (-580,
    3443,
    -9376), (-4640, 8224,
    3307)), 1, 5, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0353 : BasePool := (.leaf ⟨((-4205, -8540, -3080),
    (-4060,
    -1267, 9056), (-8120, 5056,
    -2933)), 1, 6, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0354 : BasePool := (.node gPool8p98_pool98_part_0352
    gPool8p98_pool98_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0355 : BasePool := (.node gPool8p98_pool98_part_0351
    gPool8p98_pool98_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0356 : BasePool := (.leaf ⟨((4819, -3308, 8120), (-2540,
    -9395, -2320),
    (8392, -944, -5365)), 2, 1, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0357 : BasePool := (.leaf ⟨((-9595, 980, -2660), (196,
    9595,
    2828), (2828,
    2660, -9221)), 2, 2, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0358 : BasePool := (.node gPool8p98_pool98_part_0356
    gPool8p98_pool98_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0359 : BasePool := (.leaf ⟨((-9877, -1120, -1136),
    (-1120,
    -205, 9940),
    (-1136, 9940, 77)), 2, 2, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0360 : BasePool := (.leaf ⟨((9325, -1880, -3100), (2776,
    9205, 2768), (2332,
    -3440, 9101)), 2, 2, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0361 : BasePool := (.node gPool8p98_pool98_part_0359
    gPool8p98_pool98_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0362 : BasePool := (.node gPool8p98_pool98_part_0358
    gPool8p98_pool98_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0363 : BasePool := (.node gPool8p98_pool98_part_0355
    gPool8p98_pool98_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0364 : BasePool := (.leaf ⟨((9613, -560, -2716), (-560,
    9205, -3880), (2716, 3880, 8813)), 2, 2, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0365 : BasePool := (.leaf ⟨((-9965, 580, 680), (-196,
    -8845,
    4672), (872, 4640, 8821)), 2, 2, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0366 : BasePool := (.node gPool8p98_pool98_part_0364
    gPool8p98_pool98_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0367 : BasePool := (.leaf ⟨((-6773, 640, -7336), (-2080,
    9395,
    2740), (7064, 3380, -6227)), 2, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0368 : BasePool := (.leaf ⟨((6125, 5288, 5884), (-5800,
    -2059, 7888),
    (5380, -8240, 1805)), 2, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0369 : BasePool := (.node gPool8p98_pool98_part_0367
    gPool8p98_pool98_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0370 : BasePool := (.node gPool8p98_pool98_part_0366
    gPool8p98_pool98_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0371 : BasePool := (.leaf ⟨((-1595, 1732, -9724), (-7540,
    6149, 2332), (6380, 7700, 325)), 2, 5, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0372 : BasePool := (.leaf ⟨((-3595, -7960, -4880), (9320,
    -3373,
    -1364), (-560, -5036, 8627)), 2, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0373 : BasePool := (.node gPool8p98_pool98_part_0371
    gPool8p98_pool98_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0374 : BasePool := (.leaf ⟨((5755, -260, 8180), (-3700,
    8837,
    2884), (-7300, -4684, 4987)), 2, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0375 : BasePool := (.leaf ⟨((-43, 9976, -760), (-7976,
    -493,
    -6020),
    (-6040, 580, 7955)), 3, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0376 : BasePool := (.node gPool8p98_pool98_part_0374
    gPool8p98_pool98_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0377 : BasePool := (.node gPool8p98_pool98_part_0373
    gPool8p98_pool98_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0378 : BasePool := (.node gPool8p98_pool98_part_0370
    gPool8p98_pool98_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0379 : BasePool := (.node gPool8p98_pool98_part_0363
    gPool8p98_pool98_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0380 : BasePool := (.node gPool8p98_pool98_part_0348
    gPool8p98_pool98_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0381 : BasePool := (.node gPool8p98_pool98_part_0317
    gPool8p98_pool98_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0382 : BasePool := (.leaf ⟨((2549, 4432, 8600), (-5680,
    7885, -2380), (-7832, -4276, 4525)), 3, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0383 : BasePool := (.leaf ⟨((-6061, 52, -7960), (7540,
    3245,
    -5720), (2552, -9464, -2005)), 3, 1, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0384 : BasePool := (.node gPool8p98_pool98_part_0382
    gPool8p98_pool98_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0385 : BasePool := (.leaf ⟨((8821, 680, 4672), (-872,
    9965,
    196), (-4640, -580, 8845)), 3, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0386 : BasePool := (.leaf ⟨((-5771, 5240, -6272), (6728,
    7405, -4), (4640, -4220, -7795)), 3, 3, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0387 : BasePool := (.node gPool8p98_pool98_part_0385
    gPool8p98_pool98_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0388 : BasePool := (.node gPool8p98_pool98_part_0384
    gPool8p98_pool98_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0389 : BasePool := (.leaf ⟨((7315, 5528, -4004), (-280,
    -5621, -8272), (-6820, 6160, -3955)), 3, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0390 : BasePool := (.leaf ⟨((-7955, -760, -6020), (6040,
    -43, -7976), (580, -9976, 493)), 3, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0391 : BasePool := (.node gPool8p98_pool98_part_0389
    gPool8p98_pool98_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0392 : BasePool := (.leaf ⟨((-8645, 4820, -1460), (4540,
    6203, -6404), (-2180, -6196, -7547)), 3, 6, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0393 : BasePool := (.leaf ⟨((-2765, -8404, 4672), (4820,
    2995, 8240), (-8320, 4528, 3221)), 3, 6, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0394 : BasePool := (.node gPool8p98_pool98_part_0392
    gPool8p98_pool98_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0395 : BasePool := (.node gPool8p98_pool98_part_0391
    gPool8p98_pool98_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0396 : BasePool := (.node gPool8p98_pool98_part_0388
    gPool8p98_pool98_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0397 : BasePool := (.leaf ⟨((8555, 928, -5104), (-1760,
    9779, -1172), (4880, 1900, 8525)), 3, 6,
    18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0398 : BasePool := (.leaf ⟨((3947, 2320, 8896), (2960,
    8845,
    -3620), (-8704, 4060, 2803)), 4, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0399 : BasePool := (.node gPool8p98_pool98_part_0397
    gPool8p98_pool98_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0400 : BasePool := (.leaf ⟨((6131, 6640, -4292), (-7792,
    5995, -1856), (1340, 4480, 8845)), 4, 2, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0401 : BasePool := (.leaf ⟨((-5515, -6080, -5720), (5536,
    -7795, 2948), (-6248, -1540, 7661)), 4, 2, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0402 : BasePool := (.node gPool8p98_pool98_part_0400
    gPool8p98_pool98_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0403 : BasePool := (.node gPool8p98_pool98_part_0399
    gPool8p98_pool98_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0404 : BasePool := (.leaf ⟨((1723, 1340, 9764), (9460,
    2555,
    -2020), (-2764, 9580, -827)), 4, 2, 7,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0405 : BasePool := (.leaf ⟨((2797, 9020, -3304), (-9220,
    1555, -3560), (-2696, 4040, 8747)), 4, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0406 : BasePool := (.node gPool8p98_pool98_part_0404
    gPool8p98_pool98_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0407 : BasePool := (.leaf ⟨((8627, 4960, 1036), (4640,
    -8555, 2320), (2036, -1520, -9677)), 4, 2, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0408 : BasePool := (.leaf ⟨((-6061, -7220, 3352), (5452,
    -6835, -4864), (5800, -1120, 8075)), 4, 2, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0409 : BasePool := (.node gPool8p98_pool98_part_0407
    gPool8p98_pool98_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0410 : BasePool := (.node gPool8p98_pool98_part_0406
    gPool8p98_pool98_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0411 : BasePool := (.node gPool8p98_pool98_part_0403
    gPool8p98_pool98_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0412 : BasePool := (.node gPool8p98_pool98_part_0396
    gPool8p98_pool98_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0413 : BasePool := (.leaf ⟨((-9107, 2660, 3176), (-4060,
    -4205, -8120), (-824, -8680,
    4907)), 4, 3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0414 : BasePool := (.leaf ⟨((3475, 4700, 8120), (-5788,
    -5741, 5800), (7384, -6712, 725)),
    4, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0415 : BasePool := (.node gPool8p98_pool98_part_0413
    gPool8p98_pool98_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0416 : BasePool := (.leaf ⟨((-7675, -3500, 5380), (3268,
    -9349, -1420), (5524, 668, 8315)),
    4, 4, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0417 : BasePool := (.leaf ⟨((-1595, -5452, -8236),
    (-9860,
    389, 1652), (-580, 8380, -5435)), 4, 5,
    2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0418 : BasePool := (.node gPool8p98_pool98_part_0416
    gPool8p98_pool98_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0419 : BasePool := (.node gPool8p98_pool98_part_0415
    gPool8p98_pool98_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0420 : BasePool := (.leaf ⟨((2555, -1340, 9580), (-9460,
    1723, 2764), (-2020, -9764,
    -827)), 4, 5, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0421 : BasePool := (.leaf ⟨((-2605, -9512, 1684), (1240,
    -2059, -9712), (9580, -2320,
    1715)), 4, 5, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0422 : BasePool := (.node gPool8p98_pool98_part_0420
    gPool8p98_pool98_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0423 : BasePool := (.leaf ⟨((9845, -1280, 1240), (1760,
    8077, -5636), (-280, 5764,
    8173)), 4, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0424 : BasePool := (.leaf ⟨((-5075, 1928, -8404), (5800,
    7979, -1672), (6380, -5720,
    -5165)), 4, 6, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0425 : BasePool := (.node gPool8p98_pool98_part_0423
    gPool8p98_pool98_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0426 : BasePool := (.node gPool8p98_pool98_part_0422
    gPool8p98_pool98_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0427 : BasePool := (.node gPool8p98_pool98_part_0419
    gPool8p98_pool98_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0428 : BasePool := (.leaf ⟨((-245, -6640, -7480), (10000,
    -13,
    -316), (200, -7484, 6637)), 4, 6, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0429 : BasePool := (.leaf ⟨((6635, 7120, 2320), (-5680,
    6805, -4640),
    (-4880, 1760, 8555)), 4, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0430 : BasePool := (.node gPool8p98_pool98_part_0428
    gPool8p98_pool98_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0431 : BasePool := (.leaf ⟨((5625, -6978, 4446), (6630,
    585,
    -7470),
    (4950, 7146, 4953)), 0, 5, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0432 : BasePool := (.leaf ⟨((-4525, 8600, -2380), (-1912,
    -3541, -9160),
    (-8716, -3688, 3245)), 1, 1, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0433 : BasePool := (.node gPool8p98_pool98_part_0431
    gPool8p98_pool98_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0434 : BasePool := (.node gPool8p98_pool98_part_0430
    gPool8p98_pool98_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0435 : BasePool := (.leaf ⟨((-4915, -8620, 1280), (8236,
    -5075, -2552), (2848, -200, 9589)), 1, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0436 : BasePool := (.leaf ⟨((5491, -5600, 6212), (5312,
    8075,
    2584), (-6460, 1880, 7405)), 2, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0437 : BasePool := (.node gPool8p98_pool98_part_0435
    gPool8p98_pool98_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0438 : BasePool := (.leaf ⟨((7885, -2864, -5452), (5680,
    6805,
    4640), (2380, -6752, 6989)), 2, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0439 : BasePool := (.leaf ⟨((-2555, 6356, -7292), (6820,
    -4165, -6020),
    (-6860, -6508, -3269)), 3, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0440 : BasePool := (.node gPool8p98_pool98_part_0438
    gPool8p98_pool98_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0441 : BasePool := (.node gPool8p98_pool98_part_0437
    gPool8p98_pool98_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0442 : BasePool := (.node gPool8p98_pool98_part_0434
    gPool8p98_pool98_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0443 : BasePool := (.node gPool8p98_pool98_part_0427
    gPool8p98_pool98_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0444 : BasePool := (.node gPool8p98_pool98_part_0412
    gPool8p98_pool98_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0445 : BasePool := (.leaf ⟨((-7661,
    5720, 2948), (6248, 5515, 5536), (1540, 6080, -7795)), 4, 3, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0446 : BasePool := (.leaf ⟨((2059, -8240,
    5288), (7888, -1805, -5884), (5800, 5380, 6125)), 2, 3, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0447 : BasePool := (.node gPool8p98_pool98_part_0445
    gPool8p98_pool98_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0448 : BasePool := (.leaf ⟨((8275, -5368,
    1676), (-200, 2699, 9632), (-5620, -8000, 2125)), 4, 5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0449 : BasePool := (.leaf ⟨((-685, 9484, 3112),
    (1420, -2995, 9440), (9880, 1088, -1141)), 4, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0450 : BasePool := (.node gPool8p98_pool98_part_0448
    gPool8p98_pool98_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0451 : BasePool := (.node gPool8p98_pool98_part_0447
    gPool8p98_pool98_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0452 : BasePool := (.leaf ⟨((1267,
    -7844, 6080), (5156, -4717, -7160), (8480, 4040, 3445)), 2, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0453 : BasePool := (.leaf ⟨((-9225, -2442,
    -3006), (-3630, 2745, 8910), (-1350, 9306, -3417)), 0, 5, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0454 : BasePool := (.node gPool8p98_pool98_part_0452
    gPool8p98_pool98_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0455 : BasePool := (.leaf ⟨((6931,
    7108, -1240), (-580, -1165, -9920), (-7192, 6944, -395)), 2, 1, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0456 : BasePool := (.leaf ⟨((5933, -20,
    -8056), (-3500, 9005, -2600), (7256, 4360, 5333)), 3, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0457 : BasePool := (.node gPool8p98_pool98_part_0455
    gPool8p98_pool98_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0458 : BasePool := (.node gPool8p98_pool98_part_0454
    gPool8p98_pool98_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0459 : BasePool := (.node gPool8p98_pool98_part_0451
    gPool8p98_pool98_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0460 : BasePool := (.leaf ⟨((-4085, 4880, 7720), (-304,
    -8525, 5228), (9128, 1900, 3629)), 3, 2, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0461 : BasePool := (.leaf ⟨((6955, 6920, 1960), (-7064,
    7085, 52), (-1352, -1420, 9811)), 3, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0462 : BasePool := (.node gPool8p98_pool98_part_0460
    gPool8p98_pool98_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0463 : BasePool := (.leaf ⟨((-3083, 8744, 3760), (-7256,
    -4717, 5020), (6160, -1180, 7795)), 3, 4, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0464 : BasePool := (.leaf ⟨((1805, -3440, -9220), (-7472,
    5621, -3560), (6404, 7528, -1555)), 3, 4, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0465 : BasePool := (.node gPool8p98_pool98_part_0463
    gPool8p98_pool98_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0466 : BasePool := (.node gPool8p98_pool98_part_0462
    gPool8p98_pool98_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0467 : BasePool := (.leaf ⟨((-2605, -7340, -6280),
    (-8980,
    -557, 4376), (-3560, 6776, -6443)), 3, 6, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0468 : BasePool := (.leaf ⟨((-8005, -5900, 1100), (-5380,
    7867, 3044), (-2660, 1844, -9467)), 3, 6, 12,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0469 : BasePool := (.node gPool8p98_pool98_part_0467
    gPool8p98_pool98_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0470 : BasePool := (.leaf ⟨((6587, 2980, 6916), (-4940,
    8645, 980), (-5684, -4060, 7163)), 4, 2, 13,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0471 : BasePool := (.leaf ⟨((1901, -9800, -668), (-232,
    -725, 9976), (-9820, -1880, -365)), 4, 3, 20,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0472 : BasePool := (.node gPool8p98_pool98_part_0470
    gPool8p98_pool98_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0473 : BasePool := (.node gPool8p98_pool98_part_0469
    gPool8p98_pool98_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0474 : BasePool := (.node gPool8p98_pool98_part_0466
    gPool8p98_pool98_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0475 : BasePool := (.node gPool8p98_pool98_part_0459
    gPool8p98_pool98_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0476 : BasePool := (.leaf ⟨((-7435, -2696, -6128), (6280,
    365, -7780),
    (2320, -9628, 1421)), 4, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0477 : BasePool := (.leaf ⟨((-2745, 9570, -990), (-8250,
    -2871, -4878),
    (-4950, -522, 8679)), 0, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0478 : BasePool := (.node gPool8p98_pool98_part_0476
    gPool8p98_pool98_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0479 : BasePool := (.leaf ⟨((2059, -9640, 1712), (-9512,
    -1555, 2684),
    (-2320, -2180, -9485)), 4, 2, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0480 : BasePool := (.leaf ⟨((1235, -7316, 6712), (-4820,
    -6355, -6040),
    (8680, -2488, -4309)), 4, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0481 : BasePool := (.node gPool8p98_pool98_part_0479
    gPool8p98_pool98_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0482 : BasePool := (.node gPool8p98_pool98_part_0478
    gPool8p98_pool98_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0483 : BasePool := (.leaf ⟨((-5645, -4480, -6940),
    (-6560,
    -2677, 7064), (-5020, 8536, -1427)), 4, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0484 : BasePool := (.leaf ⟨((2419, -9008, 3620), (560,
    -3595,
    -9320), (9692, 2456, -365)), 2, 1, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0485 : BasePool := (.node gPool8p98_pool98_part_0483
    gPool8p98_pool98_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0486 : BasePool := (.leaf ⟨((-6451, -7568, 1100), (6160,
    -5995, -5120), (4532, -2624, 8525)), 3, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0487 : BasePool := (.leaf ⟨((9205, -2320, -3160), (-2384,
    -9715, 188), (-3112, 580, -9491)), 4, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0488 : BasePool := (.node gPool8p98_pool98_part_0486
    gPool8p98_pool98_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0489 : BasePool := (.node gPool8p98_pool98_part_0485
    gPool8p98_pool98_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0490 : BasePool := (.node gPool8p98_pool98_part_0482
    gPool8p98_pool98_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0491 : BasePool := (.leaf ⟨((-5261,
    -3520, 7748), (2048, -9365, -2864), (8260, 80, 5645)), 4, 3, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0492 : BasePool := (.leaf ⟨((2605, -6920,
    6740), (4280, 7085, 5620), (-8660, 1420, 4805)), 2, 0, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0493 : BasePool := (.node gPool8p98_pool98_part_0491
    gPool8p98_pool98_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0494 : BasePool := (.leaf ⟨((-585, -1530,
    -9870), (-9954, 903, 450), (822, 9846, -1575)), 0, 1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0495 : BasePool := (.leaf ⟨((-3115, 1880, -9320),
    (9272, 2771, -2540), (2104, -9428, -2605)), 2, 1, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0496 : BasePool := (.node gPool8p98_pool98_part_0494
    gPool8p98_pool98_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0497 : BasePool := (.node gPool8p98_pool98_part_0493
    gPool8p98_pool98_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0498 : BasePool := (.leaf ⟨((955, 620,
    9940), (-9820, 1723, 836), (-1660, -9836, 773)), 3, 6, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0499 : BasePool := (.leaf ⟨((-955, 7220, 6860),
    (620, -6835, 7280), (9940, 1120, 205)), 1, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0500 : BasePool := (.node gPool8p98_pool98_part_0498
    gPool8p98_pool98_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0501 : BasePool := (.leaf ⟨((9019, -1508, 4060),
    (-2540, 5755, 7780), (-3508, -8044, 4805)), 1, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0502 : BasePool := (.leaf ⟨((1723, 9460, 2764), (1340,
    2555, -9580), (-9764, 2020, -827)), 1, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0503 : BasePool := (.node gPool8p98_pool98_part_0501
    gPool8p98_pool98_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0504 : BasePool := (.node gPool8p98_pool98_part_0500
    gPool8p98_pool98_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0505 : BasePool := (.node gPool8p98_pool98_part_0497
    gPool8p98_pool98_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0506 : BasePool := (.node gPool8p98_pool98_part_0490
    gPool8p98_pool98_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0507 : BasePool := (.node gPool8p98_pool98_part_0475
    gPool8p98_pool98_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0508 : BasePool := (.node gPool8p98_pool98_part_0444
    gPool8p98_pool98_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0509 : BasePool := (.node gPool8p98_pool98_part_0381
    gPool8p98_pool98_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p98_pool98_part_0510 : BasePool := (.node gPool8p98_pool98_part_0254
    gPool8p98_pool98_part_0509)

/-- Generated certificate root. -/
noncomputable def pool98 : BasePool := gPool8p98_pool98_part_0510

theorem pool98_ok : poolValid 23 29 dirs23 dirs29 pool98 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
