/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p68 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool68` for the quad geo pool8p68 case. -/
noncomputable abbrev gPool8p68_pool68_part_0000 : BasePool := (.leaf ⟨((-3853, 5380, -7504), (-9220,
    -1805, 3440), (496, 8240, 5653)), 3, 2, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0001 : BasePool := (.leaf ⟨((3835, -8980, -2180), (-7004,
    -1285,
    -7028), (6028, 4220, -6779)), 3, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0002 : BasePool := (.node gPool8p68_pool68_part_0000
    gPool8p68_pool68_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0003 : BasePool := (.leaf ⟨((8845, 3620, -2960), (3364,
    -9325, -1352), (-3248, 200, -9461)), 3, 3, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0004 : BasePool := (.leaf ⟨((-4435, -7220, -5320), (76,
    -5965,
    8032), (-8968, 3520, 2699)), 3, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0005 : BasePool := (.node gPool8p68_pool68_part_0003
    gPool8p68_pool68_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0006 : BasePool := (.node gPool8p68_pool68_part_0002
    gPool8p68_pool68_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0007 : BasePool := (.leaf ⟨((6931, 7160, 892), (7192,
    -6955, -56), (580, 680, -9965)), 3, 3, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0008 : BasePool := (.leaf ⟨((4403, -1904, 8780), (7504,
    -4597,
    -4760), (4940, 8680, -595)), 3, 4, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0009 : BasePool := (.node gPool8p68_pool68_part_0007
    gPool8p68_pool68_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0010 : BasePool := (.leaf ⟨((5203, 5096, -6860), (-5096,
    -4597, -7280), (-6860, 7280, 205)), 3, 4, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0011 : BasePool := (.leaf ⟨((5075, -7700, -3880), (812,
    4909,
    -8680), (8584, 4088, 3115)), 3, 4, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0012 : BasePool := (.node gPool8p68_pool68_part_0010
    gPool8p68_pool68_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0013 : BasePool := (.node gPool8p68_pool68_part_0009
    gPool8p68_pool68_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0014 : BasePool := (.node gPool8p68_pool68_part_0006
    gPool8p68_pool68_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0015 : BasePool := (.leaf ⟨((-1595, -5044,
    -8492), (580, -8635, 5020), (-9860, 308, 1669)), 3, 5, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0016 : BasePool := (.leaf ⟨((8525, -4448, -2764),
    (-4000, -8939, 2048), (-3380, -640, -9395)), 3, 5, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0017 : BasePool := (.node gPool8p68_pool68_part_0015
    gPool8p68_pool68_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0018 : BasePool := (.leaf ⟨((9355, 3080,
    -1760), (-440, 5933, 8044), (3520, -7444, 5683)), 3, 5, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0019 : BasePool := (.leaf ⟨((1861, -8452,
    -5020), (8180, 4165, -3980), (5452, -3364, 7685)), 4, 1, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0020 : BasePool := (.node gPool8p68_pool68_part_0018
    gPool8p68_pool68_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0021 : BasePool := (.node gPool8p68_pool68_part_0017
    gPool8p68_pool68_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0022 : BasePool := (.leaf ⟨((-4597, 7504, -4760), (-1904,
    4403, 8780), (8680, 4940, -595)), 4, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0023 : BasePool := (.leaf ⟨((-7493, 4676, 4700), (6476,
    3643, 6700), (1420, 8060, -5755)), 4, 1, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0024 : BasePool := (.node gPool8p68_pool68_part_0022
    gPool8p68_pool68_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0025 : BasePool := (.leaf ⟨((-9523, -2864, -1100),
    (-1936,
    2827, 9400), (-2380, 9160, -3245)), 4, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0026 : BasePool := (.leaf ⟨((-4213, -8984, -1280), (2216,
    -2387, 9460), (-8800, 3700, 2995)), 4, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0027 : BasePool := (.node gPool8p68_pool68_part_0025
    gPool8p68_pool68_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0028 : BasePool := (.node gPool8p68_pool68_part_0024
    gPool8p68_pool68_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0029 : BasePool := (.node gPool8p68_pool68_part_0021
    gPool8p68_pool68_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0030 : BasePool := (.node gPool8p68_pool68_part_0014
    gPool8p68_pool68_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0031 : BasePool := (.leaf ⟨((-4213, -1280, -8984),
    (-8800,
    2995, 3700), (2216, 9460,
    -2387)), 4, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0032 : BasePool := (.leaf ⟨((5237, 7720, 3616), (6040,
    -6355, 4820), (6016, -340, -7987)),
    4, 2, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0033 : BasePool := (.node gPool8p68_pool68_part_0031
    gPool8p68_pool68_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0034 : BasePool := (.leaf ⟨((-9523, -1100, -2864),
    (-2380,
    -3245, 9160), (-1936, 9400,
    2827)), 4, 2, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0035 : BasePool := (.leaf ⟨((-4885, 2080, -8480), (-3424,
    -9395, -332), (-8032, 2740,
    5299)), 4, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0036 : BasePool := (.node gPool8p68_pool68_part_0034
    gPool8p68_pool68_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0037 : BasePool := (.node gPool8p68_pool68_part_0033
    gPool8p68_pool68_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0038 : BasePool := (.leaf ⟨((-6643, -7280, -1724), (5840,
    -3605, -7280),
    (4676, -5840, 6643)), 4, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0039 : BasePool := (.leaf ⟨((-7493, 4700, 4676), (1420,
    -5755, 8060), (6476,
    6700, 3643)), 4, 2, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0040 : BasePool := (.node gPool8p68_pool68_part_0038
    gPool8p68_pool68_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0041 : BasePool := (.leaf ⟨((1301, -9920, -32), (8768,
    1165,
    -4676), (4640,
    580, 8845)), 4, 2, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0042 : BasePool := (.leaf ⟨((-7987, -5840, -1484), (2000,
    -245, -9800), (5684, -8120,
    1363)), 4, 3, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0043 : BasePool := (.node gPool8p68_pool68_part_0041
    gPool8p68_pool68_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0044 : BasePool := (.node gPool8p68_pool68_part_0040
    gPool8p68_pool68_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0045 : BasePool := (.node gPool8p68_pool68_part_0037
    gPool8p68_pool68_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0046 : BasePool := (.leaf ⟨((5365, 8120, -2320), (7624,
    -3475,
    5468), (3632, -4700, -8051)), 4, 3, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0047 : BasePool := (.leaf ⟨((-725, 8120, -5800), (-4376,
    -5485,
    -7132), (-8968, 2020, 3949)), 4, 3, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0048 : BasePool := (.node gPool8p68_pool68_part_0046
    gPool8p68_pool68_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0049 : BasePool := (.leaf ⟨((7795, -5020, -3760), (-6244,
    -5645, -5408), (592, 6560, -7531)), 4, 3, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0050 : BasePool := (.leaf ⟨((-725, -5800, 8120), (-8968,
    3949,
    2020), (-4376, -7132, -5485)), 4, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0051 : BasePool := (.node gPool8p68_pool68_part_0049
    gPool8p68_pool68_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0052 : BasePool := (.node gPool8p68_pool68_part_0048
    gPool8p68_pool68_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0053 : BasePool := (.leaf ⟨((7795, -3760, -5020),
    (-592, 7531, -6560), (6244, 5408, 5645)), 4, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0054 : BasePool := (.leaf ⟨((7085, 1420, -6920), (-52,
    9811, 1960), (7064, -1352, 6955)), 4, 4, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0055 : BasePool := (.node gPool8p68_pool68_part_0053
    gPool8p68_pool68_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0056 : BasePool := (.leaf ⟨((5365, -2320, 8120), (3632,
    -8051, -4700), (7624, 5468, -3475)), 4, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0057 : BasePool := (.leaf ⟨((-7987, -1484, -5840),
    (-5684,
    -1363, 8120), (-2000, 9800, 245)), 4, 4, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0058 : BasePool := (.node gPool8p68_pool68_part_0056
    gPool8p68_pool68_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0059 : BasePool := (.node gPool8p68_pool68_part_0055
    gPool8p68_pool68_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0060 : BasePool := (.node gPool8p68_pool68_part_0052
    gPool8p68_pool68_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0061 : BasePool := (.node gPool8p68_pool68_part_0045
    gPool8p68_pool68_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0062 : BasePool := (.node gPool8p68_pool68_part_0030
    gPool8p68_pool68_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0063 : BasePool := (.leaf ⟨((-9605, -340, 2780), (-2780,
    2363, -9316), (-340, -9716, -2363)), 4, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0064 : BasePool := (.leaf ⟨((9395, 2764, -2048), (3380,
    -8525, 4000), (-640, -4448, -8939)), 4, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0065 : BasePool := (.node gPool8p68_pool68_part_0063
    gPool8p68_pool68_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0066 : BasePool := (.leaf ⟨((-7795, -6272, 4), (4640,
    -5771,
    -6728), (4220, -5240, 7405)), 4, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0067 : BasePool := (.leaf ⟨((-245, -10000, 200), (9040,
    -307, -4276), (4280, 76, 9043)), 4, 5, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0068 : BasePool := (.node gPool8p68_pool68_part_0066
    gPool8p68_pool68_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0069 : BasePool := (.node gPool8p68_pool68_part_0065
    gPool8p68_pool68_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0070 : BasePool := (.leaf ⟨((-7405, -2372, -6296), (1660,
    8429, -5128), (6520, -4840, -5845)), 4, 5, 17,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0071 : BasePool := (.leaf ⟨((5755, 8060, -1420), (-6700,
    3643, -6476), (-4700, 4676, 7493)), 4, 5, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0072 : BasePool := (.node gPool8p68_pool68_part_0070
    gPool8p68_pool68_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0073 : BasePool := (.leaf ⟨((7435, 3632, 5624), (-1520,
    9101, -3868), (-6520, 2020, 7315)), 4, 6, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0074 : BasePool := (.leaf ⟨((-2765, 9548, 1136), (8780,
    2989, -3752), (-3920, -40, -9205)), 4, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0075 : BasePool := (.node gPool8p68_pool68_part_0073
    gPool8p68_pool68_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0076 : BasePool := (.node gPool8p68_pool68_part_0072
    gPool8p68_pool68_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0077 : BasePool := (.node gPool8p68_pool68_part_0069
    gPool8p68_pool68_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0078 : BasePool := (.leaf ⟨((8845, 4676, 32), (-580,
    1165,
    -9920), (-4640, 8768, 1301)), 4,
    6, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0079 : BasePool := (.leaf ⟨((-9365, -2176, 2768), (-3520,
    5965, -7220), (-80, -7732, -6349)), 4, 6,
    18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0080 : BasePool := (.node gPool8p68_pool68_part_0078
    gPool8p68_pool68_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0081 : BasePool := (.leaf ⟨((-7795, 4, -6272), (4220,
    7405,
    -5240), (4640, -6728, -5771)), 4, 6,
    19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0082 : BasePool := (.leaf ⟨((3835, -7132, 5876), (-620,
    6149, 7868), (-9220, -3380, 1915)), 4, 6, 23,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0083 : BasePool := (.node gPool8p68_pool68_part_0081
    gPool8p68_pool68_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0084 : BasePool := (.node gPool8p68_pool68_part_0080
    gPool8p68_pool68_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0085 : BasePool := (.leaf ⟨((5365, 8120, -2320), (8120,
    -4205, 4060), (2320, -4060, -8845)),
    4, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0086 : BasePool := (.leaf ⟨((7685, 3364, 5452), (580,
    -8845,
    4640), (6380, -3248, -6989)), 4, 5, 5,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0087 : BasePool := (.node gPool8p68_pool68_part_0085
    gPool8p68_pool68_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0088 : BasePool := (.leaf ⟨((1595, 580, 9860), (-2204,
    -9715, 928), (9628, -2320, -1421)), 3, 2, 8,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0089 : BasePool := (.leaf ⟨((3335, 230, 9430), (-1334,
    9913,
    230), (-9338, -1334, 3335)), 2, 1, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0090 : BasePool := (.node gPool8p68_pool68_part_0088
    gPool8p68_pool68_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0091 : BasePool := (.node gPool8p68_pool68_part_0087
    gPool8p68_pool68_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0092 : BasePool := (.node gPool8p68_pool68_part_0084
    gPool8p68_pool68_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0093 : BasePool := (.node gPool8p68_pool68_part_0077
    gPool8p68_pool68_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0094 : BasePool := (.leaf ⟨((-8645, 4820, -1460), (980,
    -1235, -9880), (-4940, -8680,
    595)), 3, 0, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0095 : BasePool := (.leaf ⟨((3595, 9320, -560), (-8680,
    3115, -3880), (-3440, 1880, 9205)),
    3, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0096 : BasePool := (.node gPool8p68_pool68_part_0094
    gPool8p68_pool68_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0097 : BasePool := (.leaf ⟨((-6125, 7880, 700), (-5800,
    -5075, 6380), (5380, 3500, 7675)),
    3, 0, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0098 : BasePool := (.leaf ⟨((-903, 1746, -9810), (9270,
    -3465, -1470), (-3654, -9222, -1305)), 0,
    1, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0099 : BasePool := (.node gPool8p68_pool68_part_0097
    gPool8p68_pool68_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0100 : BasePool := (.node gPool8p68_pool68_part_0096
    gPool8p68_pool68_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0101 : BasePool := (.leaf ⟨((-903, -9810, 1746), (-3654,
    -1305, -9222), (9270, -1470,
    -3465)), 0, 2, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0102 : BasePool := (.leaf ⟨((-8169, 4770, 3258), (-630,
    -6345, 7710), (5742, 6090, 5481)),
    0, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0103 : BasePool := (.node gPool8p68_pool68_part_0101
    gPool8p68_pool68_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0104 : BasePool := (.leaf ⟨((-3465, -4386, -8298), (6330,
    -7623, 1386), (-6930, -4770,
    5415)), 0, 5, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0105 : BasePool := (.leaf ⟨((7065, 4662, -5334), (-6930,
    2985, -6570), (-1470, 8334, 5337)),
    0, 5, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0106 : BasePool := (.node gPool8p68_pool68_part_0104
    gPool8p68_pool68_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0107 : BasePool := (.node gPool8p68_pool68_part_0103
    gPool8p68_pool68_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0108 : BasePool := (.node gPool8p68_pool68_part_0100
    gPool8p68_pool68_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0109 : BasePool := (.leaf ⟨((-3465, -8298, -4386), (6930,
    -5415, 4770),
    (-6330, -1386, 7623)), 0, 6, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0110 : BasePool := (.leaf ⟨((-4045, -8980, -1760),
    (-6380,
    4147, -6496),
    (6560, -1504, -7403)), 2, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0111 : BasePool := (.node gPool8p68_pool68_part_0109
    gPool8p68_pool68_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0112 : BasePool := (.leaf ⟨((-4045, -1760, -8980), (6560,
    -7403,
    -1504), (-6380, -6496, 4147)), 3, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0113 : BasePool := (.leaf ⟨((7571, 5128, 4060), (-6280,
    7435,
    2320), (-1828, -4304, 8845)), 4, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0114 : BasePool := (.node gPool8p68_pool68_part_0112
    gPool8p68_pool68_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0115 : BasePool := (.node gPool8p68_pool68_part_0111
    gPool8p68_pool68_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0116 : BasePool := (.leaf ⟨((-9715, 580, 2320),
    (-2372, -3571, -9040), (304, -9328, 3605)), 4, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0117 : BasePool := (.leaf ⟨((-9139, 400, -4052),
    (-3952, 1525, 9064), (980, 9880, -1235)), 4, 2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0118 : BasePool := (.node gPool8p68_pool68_part_0116
    gPool8p68_pool68_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0119 : BasePool := (.leaf ⟨((9037, 1760, -3916),
    (-1760, -6805, -7120), (-3916, 7120, -5837)), 4, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0120 : BasePool := (.leaf ⟨((9037, -3916, 1760),
    (3916, 5837, -7120), (1760, 7120, 6805)), 4, 4, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0121 : BasePool := (.node gPool8p68_pool68_part_0119
    gPool8p68_pool68_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0122 : BasePool := (.node gPool8p68_pool68_part_0118
    gPool8p68_pool68_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0123 : BasePool := (.node gPool8p68_pool68_part_0115
    gPool8p68_pool68_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0124 : BasePool := (.node gPool8p68_pool68_part_0108
    gPool8p68_pool68_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0125 : BasePool := (.node gPool8p68_pool68_part_0093
    gPool8p68_pool68_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0126 : BasePool := (.node gPool8p68_pool68_part_0062
    gPool8p68_pool68_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0127 : BasePool := (.leaf ⟨((-5655, -7830, 2610), (-4698,
    5655, 6786), (-6786, 2610, -6873)), 0, 2,
    14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0128 : BasePool := (.leaf ⟨((1575, 5250, -8370), (450,
    -8505, -5250), (-9870, 450, -1575)), 0, 0, 9,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0129 : BasePool := (.node gPool8p68_pool68_part_0127
    gPool8p68_pool68_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0130 : BasePool := (.leaf ⟨((-9495, 1470, 2790), (-2610,
    1305, -9570), (-1770, -9810, -855)), 0, 0,
    9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0131 : BasePool := (.leaf ⟨((4045, 3980, -8240), (-6380,
    7685, 580), (6560, 5020, 5645)), 3, 0, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0132 : BasePool := (.node gPool8p68_pool68_part_0130
    gPool8p68_pool68_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0133 : BasePool := (.node gPool8p68_pool68_part_0129
    gPool8p68_pool68_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0134 : BasePool := (.leaf ⟨((-1065, 4770, 8730), (-9738,
    -2295, 66), (2034, -8490, 4887)), 0, 2, 5,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0135 : BasePool := (.leaf ⟨((7335, -5130, -4470), (6318,
    7575, 1674), (2526, -4050, 8793)), 0, 2, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0136 : BasePool := (.node gPool8p68_pool68_part_0134
    gPool8p68_pool68_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0137 : BasePool := (.leaf ⟨((9369, 3510, 42), (1890,
    -5145,
    8370), (2958, -7830, -5481)), 0, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0138 : BasePool := (.leaf ⟨((-1525, 400, 9880), (-3952,
    9139, -980), (-9064, -4052, -1235)), 4, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0139 : BasePool := (.node gPool8p68_pool68_part_0137
    gPool8p68_pool68_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0140 : BasePool := (.node gPool8p68_pool68_part_0136
    gPool8p68_pool68_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0141 : BasePool := (.node gPool8p68_pool68_part_0133
    gPool8p68_pool68_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0142 : BasePool := (.leaf ⟨((8557, 4376, 2780), (3224,
    -8693, 3760), (4060, -2320, -8845)),
    4, 1, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0143 : BasePool := (.leaf ⟨((4147, -304, -9100), (-5104,
    8203, -2600), (7540, 5720, 3245)), 4, 1,
    16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0144 : BasePool := (.node gPool8p68_pool68_part_0142
    gPool8p68_pool68_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0145 : BasePool := (.leaf ⟨((4147, -9100, -304), (7540,
    3245, 5720), (-5104, -2600, 8203)), 4,
    2, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0146 : BasePool := (.leaf ⟨((-1525, 9880, 400), (-9064,
    -1235, -4052), (-3952, -980, 9139)), 4, 2, 23,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0147 : BasePool := (.node gPool8p68_pool68_part_0145
    gPool8p68_pool68_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0148 : BasePool := (.node gPool8p68_pool68_part_0144
    gPool8p68_pool68_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0149 : BasePool := (.leaf ⟨((9485, 2980, 1120), (3164,
    -8435, -4352), (-352, 4480, -8939)),
    4, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0150 : BasePool := (.leaf ⟨((7637, -5240, 3784), (-1880,
    -7405, -6460), (6184, 4220, -6637)), 4,
    3, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0151 : BasePool := (.node gPool8p68_pool68_part_0149
    gPool8p68_pool68_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0152 : BasePool := (.leaf ⟨((8845, 2780, -3760), (3364,
    1805, 9248), (3248, -9440, 661)), 4,
    3, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0153 : BasePool := (.leaf ⟨((8845, -3760, 2780), (-3248,
    -661, 9440), (-3364, -9248, -1805)), 4, 4,
    1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0154 : BasePool := (.node gPool8p68_pool68_part_0152
    gPool8p68_pool68_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0155 : BasePool := (.node gPool8p68_pool68_part_0151
    gPool8p68_pool68_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0156 : BasePool := (.node gPool8p68_pool68_part_0148
    gPool8p68_pool68_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0157 : BasePool := (.node gPool8p68_pool68_part_0141
    gPool8p68_pool68_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0158 : BasePool := (.leaf ⟨((9485, 1120, 2980), (352,
    8939,
    -4480),
    (-3164, 4352, 8435)), 4, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0159 : BasePool := (.leaf ⟨((7637, 3784, -5240), (-6184,
    6637, -4220),
    (1880, 6460, 7405)), 4, 4, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0160 : BasePool := (.node gPool8p68_pool68_part_0158
    gPool8p68_pool68_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0161 : BasePool := (.leaf ⟨((3335, 9430, -230), (9338,
    -3335, -1334),
    (-1334, 230, -9913)), 4, 3, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0162 : BasePool := (.leaf ⟨((-5771, 928, 8120), (-4640,
    -8555, -2320), (6728,
    -5104, 5365)), 2, 4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0163 : BasePool := (.node gPool8p68_pool68_part_0161
    gPool8p68_pool68_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0164 : BasePool := (.node gPool8p68_pool68_part_0160
    gPool8p68_pool68_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0165 : BasePool := (.leaf ⟨((1595, -7540, -6380), (6380,
    -4147,
    6496), (-7540, -5104, 4147)), 2, 6, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0166 : BasePool := (.leaf ⟨((-2605, 6280, -7340), (9320,
    -365,
    -3620), (-2540, -7780, -5755)), 4, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0167 : BasePool := (.node gPool8p68_pool68_part_0165
    gPool8p68_pool68_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0168 : BasePool := (.leaf ⟨((5481, 3630, -7542), (-6090,
    -4455, -6570), (-5742, 8190, -231)), 0, 2, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0169 : BasePool := (.leaf ⟨((8439, 4698, -2610), (5202,
    -8361,
    1770), (-1350, -2850, -9495)), 0, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0170 : BasePool := (.node gPool8p68_pool68_part_0168
    gPool8p68_pool68_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0171 : BasePool := (.node gPool8p68_pool68_part_0167
    gPool8p68_pool68_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0172 : BasePool := (.node gPool8p68_pool68_part_0164
    gPool8p68_pool68_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0173 : BasePool := (.leaf ⟨((-1555, 836,
    -9848), (9020, -3955, -1760), (-4040, -9152, -139)), 2, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0174 : BasePool := (.leaf ⟨((-9355, -3080,
    1760), (-3256, 5485, -7708), (1408, -7780, -6131)), 3, 2, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0175 : BasePool := (.node gPool8p68_pool68_part_0173
    gPool8p68_pool68_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0176 : BasePool := (.leaf ⟨((1477,
    -7564, 6380), (-836, -6523, -7540), (9860, 580, -1595)), 4, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0177 : BasePool := (.leaf ⟨((-3667, -8756,
    3160), (-6644, 83, -7480), (6520, -4840, -5845)), 4, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0178 : BasePool := (.node gPool8p68_pool68_part_0176
    gPool8p68_pool68_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0179 : BasePool := (.node gPool8p68_pool68_part_0175
    gPool8p68_pool68_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0180 : BasePool := (.leaf ⟨((-6157, 4924, 6160), (7876,
    3443, 5120), (400, 8000, -5995)), 4, 1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0181 : BasePool := (.leaf ⟨((3461,
    -5852, -7340), (-5300, -7675, 3620), (-7748, 2636, -5755)), 4, 1, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0182 : BasePool := (.node gPool8p68_pool68_part_0180
    gPool8p68_pool68_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0183 : BasePool := (.leaf ⟨((9331, -2020, -2992), (-1508,
    -9715, 1856), (-3280, -1280, -9365)), 4, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0184 : BasePool := (.leaf ⟨((-6157, 6160, 4924), (400,
    -5995, 8000), (7876, 5120, 3443)), 4, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0185 : BasePool := (.node gPool8p68_pool68_part_0183
    gPool8p68_pool68_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0186 : BasePool := (.node gPool8p68_pool68_part_0182
    gPool8p68_pool68_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0187 : BasePool := (.node gPool8p68_pool68_part_0179
    gPool8p68_pool68_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0188 : BasePool := (.node gPool8p68_pool68_part_0172
    gPool8p68_pool68_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0189 : BasePool := (.node gPool8p68_pool68_part_0157
    gPool8p68_pool68_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0190 : BasePool := (.leaf ⟨((-4525, 8716, 1912), (-2380,
    -3245, 9160), (8600, 3688,
    3541)), 4, 6, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0191 : BasePool := (.leaf ⟨((-2605, -7340, 6280), (-2540,
    -5755, -7780), (9320, -3620,
    -365)), 4, 0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0192 : BasePool := (.node gPool8p68_pool68_part_0190
    gPool8p68_pool68_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0193 : BasePool := (.leaf ⟨((-6345, -2010, 7470), (6546,
    3753, 6570), (-4122,
    9054, -1065)), 0, 1, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0194 : BasePool := (.leaf ⟨((7685, 580, 6380), (-4220,
    7955,
    4360), (-4820, -6040,
    6355)), 3, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0195 : BasePool := (.node gPool8p68_pool68_part_0193
    gPool8p68_pool68_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0196 : BasePool := (.node gPool8p68_pool68_part_0192
    gPool8p68_pool68_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0197 : BasePool := (.leaf ⟨((9495, 630, -3090), (-738,
    9975,
    -234), (3066,
    450, 9513)), 0, 2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0198 : BasePool := (.leaf ⟨((9639, -1902, 1890), (-2202,
    -9639, 1530), (1530, -1890,
    -9705)), 0, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0199 : BasePool := (.node gPool8p68_pool68_part_0197
    gPool8p68_pool68_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0200 : BasePool := (.leaf ⟨((8505, -450, -5250), (-3510,
    6951, -6282), (3930,
    7182, 5751)), 0, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0201 : BasePool := (.leaf ⟨((-9355, 1760, -3080), (-1408,
    6131, 7780), (3256, 7708,
    -5485)), 2, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0202 : BasePool := (.node gPool8p68_pool68_part_0200
    gPool8p68_pool68_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0203 : BasePool := (.node gPool8p68_pool68_part_0199
    gPool8p68_pool68_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0204 : BasePool := (.node gPool8p68_pool68_part_0196
    gPool8p68_pool68_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0205 : BasePool := (.leaf ⟨((-9019, -2708, 3380), (-4060,
    8005,
    -4420), (-1508, -5356, -8315)), 3, 4, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0206 : BasePool := (.leaf ⟨((-1555, -9848, 836), (-4040,
    -139,
    -9152), (9020, -1760, -3955)), 3, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0207 : BasePool := (.node gPool8p68_pool68_part_0205
    gPool8p68_pool68_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0208 : BasePool := (.leaf ⟨((3461, -7340, -5852), (-7748,
    -5755, 2636), (-5300, 3620, -7675)), 4, 2, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0209 : BasePool := (.leaf ⟨((-3667, 3160, -8756), (6520,
    -5845, -4840), (-6644, -7480, 83)), 4, 2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0210 : BasePool := (.node gPool8p68_pool68_part_0208
    gPool8p68_pool68_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0211 : BasePool := (.node gPool8p68_pool68_part_0207
    gPool8p68_pool68_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0212 : BasePool := (.leaf ⟨((1477, 6380,
    -7564), (9860, -1595, 580), (-836, -7540, -6523)), 4, 2, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0213 : BasePool := (.leaf ⟨((3605, 9040, 2320),
    (-2320, 3277, -9164), (-9040, 2764, 3277)), 4, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0214 : BasePool := (.node gPool8p68_pool68_part_0212
    gPool8p68_pool68_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0215 : BasePool := (.leaf ⟨((3335, 9430, 230),
    (6670, -2185, -7130), (-6670, 2530, -7015)), 3, 0, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0216 : BasePool := (.leaf ⟨((1421, 9628, 2320),
    (-9860, 1595, -580), (-928, -2204, 9715)), 4, 1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0217 : BasePool := (.node gPool8p68_pool68_part_0215
    gPool8p68_pool68_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0218 : BasePool := (.node gPool8p68_pool68_part_0214
    gPool8p68_pool68_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0219 : BasePool := (.node gPool8p68_pool68_part_0211
    gPool8p68_pool68_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0220 : BasePool := (.node gPool8p68_pool68_part_0204
    gPool8p68_pool68_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0221 : BasePool := (.leaf ⟨((4843, 4640, 7424), (-4640,
    8555, -2320), (-7424, -2320, 6293)), 4, 2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0222 : BasePool := (.leaf ⟨((-6233, -7406, -2530), (6670,
    -3335, -6670), (4094, -5842, 7015)), 2, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0223 : BasePool := (.node gPool8p68_pool68_part_0221
    gPool8p68_pool68_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0224 : BasePool := (.leaf ⟨((1065, -8730, -4770), (-6570,
    2985, -6930), (7470, 3870, -5415)), 0, 0, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0225 : BasePool := (.leaf ⟨((-5515, 8320, -680), (6080,
    3445, -7160), (-5720, -4360, -6955)), 4, 0, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0226 : BasePool := (.node gPool8p68_pool68_part_0224
    gPool8p68_pool68_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0227 : BasePool := (.node gPool8p68_pool68_part_0223
    gPool8p68_pool68_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0228 : BasePool := (.leaf ⟨((9705, 90, -2430), (1530,
    7545,
    6390), (1890, -6570, 7305)), 0, 0, 19,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0229 : BasePool := (.leaf ⟨((-8045, 2660, 5320), (2660,
    -6395, 7220), (5320, 7220, 4435)), 3, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0230 : BasePool := (.node gPool8p68_pool68_part_0228
    gPool8p68_pool68_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0231 : BasePool := (.leaf ⟨((3465, 6330, 6930), (-6738,
    -3465, 6534), (6534, -6930, 3063)), 0, 3, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0232 : BasePool := (.leaf ⟨((2005, -5720, -7960), (-7720,
    4085, -4880), (6040, 7120, -3595)), 2, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0233 : BasePool := (.node gPool8p68_pool68_part_0231
    gPool8p68_pool68_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0234 : BasePool := (.node gPool8p68_pool68_part_0230
    gPool8p68_pool68_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0235 : BasePool := (.node gPool8p68_pool68_part_0227
    gPool8p68_pool68_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0236 : BasePool := (.leaf ⟨((-1165, -9820, -1520), (-580,
    1595, -9860), (9920, -1060,
    -755)), 2, 0, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0237 : BasePool := (.leaf ⟨((-8169, 3258, -4770), (5742,
    5481, -6090), (630, -7710,
    -6345)), 0, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0238 : BasePool := (.node gPool8p68_pool68_part_0236
    gPool8p68_pool68_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0239 : BasePool := (.leaf ⟨((-5481, 8370, -42), (-7830,
    -5145, -3510), (-2958,
    -1890, 9369)), 0, 3, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0240 : BasePool := (.leaf ⟨((2985, 6930, 6570), (-4662,
    7065, -5334), (-8334,
    -1470, 5337)), 0, 3, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0241 : BasePool := (.node gPool8p68_pool68_part_0239
    gPool8p68_pool68_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0242 : BasePool := (.node gPool8p68_pool68_part_0238
    gPool8p68_pool68_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0243 : BasePool := (.leaf ⟨((3303, -5454, -7710), (-6390,
    -7305,
    2430), (-6954, 4122, -5895)), 0, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0244 : BasePool := (.leaf ⟨((2985, 6570, 6930), (-8334,
    5337, -1470),
    (-4662, -5334, 7065)), 0, 4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0245 : BasePool := (.node gPool8p68_pool68_part_0243
    gPool8p68_pool68_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0246 : BasePool := (.leaf ⟨((-5621, 7528, 3440), (-3560,
    1555,
    -9220), (-7472, -6404, 1805)), 2, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0247 : BasePool := (.leaf ⟨((-1067, -9944, -280), (3256,
    -83,
    -9460), (9400, -1100, 3245)), 2, 4, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0248 : BasePool := (.node gPool8p68_pool68_part_0246
    gPool8p68_pool68_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0249 : BasePool := (.node gPool8p68_pool68_part_0245
    gPool8p68_pool68_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0250 : BasePool := (.node gPool8p68_pool68_part_0242
    gPool8p68_pool68_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0251 : BasePool := (.node gPool8p68_pool68_part_0235
    gPool8p68_pool68_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0252 : BasePool := (.node gPool8p68_pool68_part_0220
    gPool8p68_pool68_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0253 : BasePool := (.node gPool8p68_pool68_part_0189
    gPool8p68_pool68_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0254 : BasePool := (.node gPool8p68_pool68_part_0126
    gPool8p68_pool68_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0255 : BasePool := (.leaf ⟨((-4597, 8680, 1904), (4760,
    595,
    8780), (7504, 4940, -4403)), 3, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0256 : BasePool := (.leaf ⟨((-1067, -280, -9944), (9400,
    3245, -1100), (3256, -9460, -83)), 3, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0257 : BasePool := (.node gPool8p68_pool68_part_0255
    gPool8p68_pool68_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0258 : BasePool := (.leaf ⟨((5677, -6520, -5036), (200,
    -6005, 8000), (-8236, -4640, -3277)), 3, 3, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0259 : BasePool := (.leaf ⟨((-5621, 3440, 7528), (-7472,
    1805, -6404), (-3560, -9220, 1555)), 3, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0260 : BasePool := (.node gPool8p68_pool68_part_0258
    gPool8p68_pool68_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0261 : BasePool := (.node gPool8p68_pool68_part_0257
    gPool8p68_pool68_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0262 : BasePool := (.leaf ⟨((3973, -7036, 5900), (-8236,
    -5573, -1100), (4060, -4420, -8005)), 4,
    1, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0263 : BasePool := (.leaf ⟨((-3539, -340, -9352), (-7148,
    -6355, 2936), (-6040, 7720, 2005)), 4, 2,
    3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0264 : BasePool := (.node gPool8p68_pool68_part_0262
    gPool8p68_pool68_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0265 : BasePool := (.leaf ⟨((-8243, -4480, 3476), (1280,
    -7445, -6560), (5524, -4960, 6707)), 4,
    2, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0266 : BasePool := (.leaf ⟨((7435, -6520, 1520), (-5624,
    -7315, -3868), (3632, 2020, -9101)), 4, 3,
    5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0267 : BasePool := (.node gPool8p68_pool68_part_0265
    gPool8p68_pool68_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0268 : BasePool := (.node gPool8p68_pool68_part_0264
    gPool8p68_pool68_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0269 : BasePool := (.node gPool8p68_pool68_part_0261
    gPool8p68_pool68_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0270 : BasePool := (.leaf ⟨((3725, 4000, 8380), (-3392,
    -7819, 5240), (8644,
    -4792, -1555)), 4, 4, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0271 : BasePool := (.leaf ⟨((7435, 1520, -6520), (-3632,
    9101, -2020), (5624,
    3868, 7315)), 4, 4, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0272 : BasePool := (.node gPool8p68_pool68_part_0270
    gPool8p68_pool68_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0273 : BasePool := (.leaf ⟨((1675, 5600, 8120), (7168,
    -6349, 2900), (6776,
    5332, -5075)), 4, 4, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0274 : BasePool := (.leaf ⟨((-2059, 7888, 5800), (2320,
    -5365, 8120), (9512, 3016,
    -725)), 4, 1, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0275 : BasePool := (.node gPool8p68_pool68_part_0273
    gPool8p68_pool68_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0276 : BasePool := (.node gPool8p68_pool68_part_0272
    gPool8p68_pool68_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0277 : BasePool := (.leaf ⟨((-2059, 5800, 7888), (9512,
    -725, 3016), (2320,
    8120, -5365)), 4, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0278 : BasePool := (.leaf ⟨((-2005, -9800, -200), (200,
    -245, 10000), (-9800, 2000,
    245)), 4, 0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0279 : BasePool := (.node gPool8p68_pool68_part_0277
    gPool8p68_pool68_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0280 : BasePool := (.leaf ⟨((3303, 5454, 7710), (6390,
    -7305, 2430), (6954, 4122,
    -5895)), 0, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0281 : BasePool := (.leaf ⟨((-8649, -4050, -2982),
    (-4410,
    3255, 8370), (-2418, 8550,
    -4599)), 0, 2, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0282 : BasePool := (.node gPool8p68_pool68_part_0280
    gPool8p68_pool68_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0283 : BasePool := (.node gPool8p68_pool68_part_0279
    gPool8p68_pool68_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0284 : BasePool := (.node gPool8p68_pool68_part_0276
    gPool8p68_pool68_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0285 : BasePool := (.node gPool8p68_pool68_part_0269
    gPool8p68_pool68_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0286 : BasePool := (.leaf ⟨((77, 8236, 5680), (8236,
    -3277, 4640), (5680, 4640, -6805)), 4, 1, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0287 : BasePool := (.leaf ⟨((955, 9940, 620), (9892,
    -1019,
    1100), (1156, 508, -9925)), 2, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0288 : BasePool := (.node gPool8p68_pool68_part_0286
    gPool8p68_pool68_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0289 : BasePool := (.leaf ⟨((955, 620, 9940), (-1156,
    9925,
    -508), (-9892, -1100, 1019)), 3, 2, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0290 : BasePool := (.leaf ⟨((5125, 8380, -1900), (-7900,
    3725,
    -4880), (-3380, 4000, 8525)), 2, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0291 : BasePool := (.node gPool8p68_pool68_part_0289
    gPool8p68_pool68_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0292 : BasePool := (.node gPool8p68_pool68_part_0288
    gPool8p68_pool68_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0293 : BasePool := (.leaf ⟨((3955, 6820, -6160),
    (9020, -4165, 1180), (-1760, -6020, -7795)), 2, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0294 : BasePool := (.leaf ⟨((6805, -3280, -6560),
    (7216, 4595, 5188), (1312, -8260, 5491)), 3, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0295 : BasePool := (.node gPool8p68_pool68_part_0293
    gPool8p68_pool68_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0296 : BasePool := (.leaf ⟨((5125, -1900, 8380),
    (-3380, 8525, 4000), (-7900, -4880, 3725)), 3, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0297 : BasePool := (.leaf ⟨((6805, -6560, -3280),
    (-1312, -5491, 8260), (-7216, -5188, -4595)), 2, 1, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0298 : BasePool := (.node gPool8p68_pool68_part_0296
    gPool8p68_pool68_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0299 : BasePool := (.node gPool8p68_pool68_part_0295
    gPool8p68_pool68_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0300 : BasePool := (.node gPool8p68_pool68_part_0292
    gPool8p68_pool68_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0301 : BasePool := (.leaf ⟨((7015, -2530, 6670), (-4462,
    -8855, 1334), (5566, -3910, -7337)), 3, 2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0302 : BasePool := (.leaf ⟨((2555, 1340, 9580), (4060,
    8845,
    -2320), (-8780, 4480, 1715)), 2, 0, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0303 : BasePool := (.node gPool8p68_pool68_part_0301
    gPool8p68_pool68_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0304 : BasePool := (.leaf ⟨((7047, -6930, 1554), (3654,
    5415, 7578), (-6090, -4770, 6345)), 0, 3, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0305 : BasePool := (.leaf ⟨((4089, 8802, 2430), (4698,
    -4311, 7710), (7830, -2010, -5895)), 0, 1, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0306 : BasePool := (.node gPool8p68_pool68_part_0304
    gPool8p68_pool68_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0307 : BasePool := (.node gPool8p68_pool68_part_0303
    gPool8p68_pool68_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0308 : BasePool := (.leaf ⟨((7785, 6030, -1770), (6282,
    -7545, 1926), (-174, -2610, -9657)), 0, 2, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0309 : BasePool := (.leaf ⟨((2871, 6570, -6978), (2610,
    -7545, -6030), (-9222, -90, -3879)), 0, 3, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0310 : BasePool := (.node gPool8p68_pool68_part_0308
    gPool8p68_pool68_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0311 : BasePool := (.leaf ⟨((7977, -3186, 5130), (-1350,
    -9225, -3630), (5886, 2202, -7785)), 0, 4, 24,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0312 : BasePool := (.leaf ⟨((-7545, 3258, 5706), (-3870,
    -9225, 150), (5310, -2094, 8217)), 0, 6, 1,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0313 : BasePool := (.node gPool8p68_pool68_part_0311
    gPool8p68_pool68_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0314 : BasePool := (.node gPool8p68_pool68_part_0310
    gPool8p68_pool68_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0315 : BasePool := (.node gPool8p68_pool68_part_0307
    gPool8p68_pool68_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0316 : BasePool := (.node gPool8p68_pool68_part_0300
    gPool8p68_pool68_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0317 : BasePool := (.node gPool8p68_pool68_part_0285
    gPool8p68_pool68_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0318 : BasePool := (.leaf ⟨((-5655, -8082, -1674),
    (-7830,
    5895,
    -2010), (2610, 174, -9657)), 0, 6, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0319 : BasePool := (.leaf ⟨((-197, 7204, -6940), (-6796,
    4997, 5380),
    (7340, 4820, 4795)), 2, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0320 : BasePool := (.node gPool8p68_pool68_part_0318
    gPool8p68_pool68_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0321 : BasePool := (.leaf ⟨((-9293, -224, -3700), (3424,
    3307,
    -8800), (1420, -9440, -2995)), 2, 1, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0322 : BasePool := (.leaf ⟨((1861, 9820, 452), (4652,
    -1285,
    8764),
    (8660, -1420, -4805)), 2, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0323 : BasePool := (.node gPool8p68_pool68_part_0321
    gPool8p68_pool68_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0324 : BasePool := (.node gPool8p68_pool68_part_0320
    gPool8p68_pool68_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0325 : BasePool := (.leaf ⟨((-2989, 3752, -8780), (-40,
    -9205, -3920), (-9548, -1136, 2765)), 2, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0326 : BasePool := (.leaf ⟨((-1421, 9628, -2320), (6500,
    2675, 7120), (7472, -496, -6635)), 2, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0327 : BasePool := (.node gPool8p68_pool68_part_0325
    gPool8p68_pool68_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0328 : BasePool := (.leaf ⟨((-7531, 5408, 3760),
    (-6560, -5645, -5020), (-592, -6244, 7795)), 2, 4, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0329 : BasePool := (.leaf ⟨((-9995, -80, 440), (-400,
    -2803, -9596), (200, -9604, 2797)), 2, 6, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0330 : BasePool := (.node gPool8p68_pool68_part_0328
    gPool8p68_pool68_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0331 : BasePool := (.node gPool8p68_pool68_part_0327
    gPool8p68_pool68_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0332 : BasePool := (.node gPool8p68_pool68_part_0324
    gPool8p68_pool68_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0333 : BasePool := (.leaf ⟨((-4469,
    -4000, 8008), (1408, 8525, 5044), (-8840, 3380, -3245)), 3, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0334 : BasePool := (.leaf ⟨((-883, 4960,
    -8644), (-9920, 395, 1240), (956, 8680, 4883)), 3, 2, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0335 : BasePool := (.node gPool8p68_pool68_part_0333
    gPool8p68_pool68_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0336 : BasePool := (.leaf ⟨((5779, -7960,
    1828), (-2072, -3595, -9104), (7900, 4880, -3725)), 3, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0337 : BasePool := (.leaf ⟨((-7795, -6020,
    1760), (4220, -2957, 8576), (-4640, 7424, 4843)), 3, 6, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0338 : BasePool := (.node gPool8p68_pool68_part_0336
    gPool8p68_pool68_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0339 : BasePool := (.node gPool8p68_pool68_part_0335
    gPool8p68_pool68_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0340 : BasePool := (.leaf ⟨((-4595, -8260, 3280), (8380,
    -2797, 4696), (-2960, 4904, 8203)), 3, 6, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0341 : BasePool := (.leaf ⟨((-8077, -1760, -5636), (1280,
    -9845, 1240), (-5764, 280, 8173)), 4, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0342 : BasePool := (.node gPool8p68_pool68_part_0340
    gPool8p68_pool68_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0343 : BasePool := (.leaf ⟨((-9715, 1180, 2080), (-2204,
    -7795, -5872), (928, -6160, 7829)), 4, 2, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0344 : BasePool := (.leaf ⟨((-9019, 1900, 3892), (4292,
    5125, 7444), (-580, 8380, -5435)), 4, 3, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0345 : BasePool := (.node gPool8p68_pool68_part_0343
    gPool8p68_pool68_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0346 : BasePool := (.node gPool8p68_pool68_part_0342
    gPool8p68_pool68_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0347 : BasePool := (.node gPool8p68_pool68_part_0339
    gPool8p68_pool68_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0348 : BasePool := (.node gPool8p68_pool68_part_0332
    gPool8p68_pool68_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0349 : BasePool := (.leaf ⟨((629, 5800, 8128), (-7528,
    -5075, 4204), (6560, -6380,
    4045)), 4, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0350 : BasePool := (.leaf ⟨((5555, -6740, -4880), (7340,
    6733, -944), (3920, -3056, 8683)),
    4, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0351 : BasePool := (.node gPool8p68_pool68_part_0349
    gPool8p68_pool68_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0352 : BasePool := (.leaf ⟨((3245, 280, 9460), (-9400,
    -1067, 3256), (1100, -9944, -83)),
    4, 6, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0353 : BasePool := (.leaf ⟨((-8435, 1796, 5072), (-5380,
    -2675, -8000), (-80, -9472, 3221)), 4, 6,
    23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0354 : BasePool := (.node gPool8p68_pool68_part_0352
    gPool8p68_pool68_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0355 : BasePool := (.node gPool8p68_pool68_part_0351
    gPool8p68_pool68_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0356 : BasePool := (.leaf ⟨((6899, -7132, -1280), (-1060,
    755, -9920), (7168, 6976,
    -235)), 2, 4, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0357 : BasePool := (.leaf ⟨((2125, 9716, -1088), (-5620,
    2125, 8000), (8000, -1088,
    5909)), 3, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0358 : BasePool := (.node gPool8p68_pool68_part_0356
    gPool8p68_pool68_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0359 : BasePool := (.leaf ⟨((1595, 7540, -6380), (-9628,
    2629, 700), (2204, 6028,
    7675)), 4, 4, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0360 : BasePool := (.leaf ⟨((-5771, -8000, -1672), (928,
    -2675, 9596), (-8120, 5380,
    2285)), 2, 3, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0361 : BasePool := (.node gPool8p68_pool68_part_0359
    gPool8p68_pool68_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0362 : BasePool := (.node gPool8p68_pool68_part_0358
    gPool8p68_pool68_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0363 : BasePool := (.node gPool8p68_pool68_part_0355
    gPool8p68_pool68_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0364 : BasePool := (.leaf ⟨((-3323, -8260, 4564), (-140,
    -4795,
    -8780), (9436, -2980, 1477)), 3, 3, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0365 : BasePool := (.leaf ⟨((9995, -200, -400), (-200,
    6005,
    -8000),
    (400, 8000, 5995)), 3, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0366 : BasePool := (.node gPool8p68_pool68_part_0364
    gPool8p68_pool68_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0367 : BasePool := (.leaf ⟨((2995, -4820, 8240), (8404,
    -2765, -4672),
    (4528, 8320, 3221)), 2, 3, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0368 : BasePool := (.leaf ⟨((-4205, -8120, -4060),
    (-4984,
    -1675, 8512),
    (-7588, 5600, -3341)), 2, 3, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0369 : BasePool := (.node gPool8p68_pool68_part_0367
    gPool8p68_pool68_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0370 : BasePool := (.node gPool8p68_pool68_part_0366
    gPool8p68_pool68_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0371 : BasePool := (.leaf ⟨((1747, 9800, 1004), (-7960,
    2005, -5720), (-5804, 200, 8147)), 4, 3, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0372 : BasePool := (.leaf ⟨((1595, 7540, -6380), (-6380,
    -4147,
    -6496), (-7540, 5104, 4147)), 4, 5, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0373 : BasePool := (.node gPool8p68_pool68_part_0371
    gPool8p68_pool68_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0374 : BasePool := (.leaf ⟨((7337, -5566, 3910), (6670,
    7015,
    -2530), (-1334, 4462, 8855)), 2, 4, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0375 : BasePool := (.leaf ⟨((-9715, -928, -2204), (2320,
    -1421,
    -9628), (580, -9860, 1595)), 2, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0376 : BasePool := (.node gPool8p68_pool68_part_0374
    gPool8p68_pool68_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0377 : BasePool := (.node gPool8p68_pool68_part_0373
    gPool8p68_pool68_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0378 : BasePool := (.node gPool8p68_pool68_part_0370
    gPool8p68_pool68_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0379 : BasePool := (.node gPool8p68_pool68_part_0363
    gPool8p68_pool68_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0380 : BasePool := (.node gPool8p68_pool68_part_0348
    gPool8p68_pool68_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0381 : BasePool := (.node gPool8p68_pool68_part_0317
    gPool8p68_pool68_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0382 : BasePool := (.leaf ⟨((-2059, 9512, 2320), (-5800,
    725, -8120), (-7888, -3016, 5365)), 2, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0383 : BasePool := (.leaf ⟨((5655, 7470, 3510), (7830,
    -6201, 582), (2610, 2418, -9351)), 0, 5, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0384 : BasePool := (.node gPool8p68_pool68_part_0382
    gPool8p68_pool68_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0385 : BasePool := (.leaf ⟨((1065, 8730, 4770), (6570,
    2985,
    -6930), (-7470, 3870, -5415)), 0, 0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0386 : BasePool := (.leaf ⟨((9205, -3440, 1880), (-560,
    3595, 9320), (-3880, -8680, 3115)), 2, 0, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0387 : BasePool := (.node gPool8p68_pool68_part_0385
    gPool8p68_pool68_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0388 : BasePool := (.node gPool8p68_pool68_part_0384
    gPool8p68_pool68_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0389 : BasePool := (.leaf ⟨((-2199, -6282, -7470),
    (-7218,
    6201, -3090), (6570, 4710, -5895)), 0, 1, 18,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0390 : BasePool := (.leaf ⟨((9657, 2610, -174), (1674,
    -5655, 8082), (2010, -7830, -5895)), 0, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0391 : BasePool := (.node gPool8p68_pool68_part_0389
    gPool8p68_pool68_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0392 : BasePool := (.leaf ⟨((-2745, 3630, -8910), (8250,
    -3879, -4122), (-4950, -8478, -1929)), 0, 5, 12,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0393 : BasePool := (.leaf ⟨((2555, 9572, 1396), (9460,
    -2171, -2428), (-2020, 1940, -9605)), 2, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0394 : BasePool := (.node gPool8p68_pool68_part_0392
    gPool8p68_pool68_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0395 : BasePool := (.node gPool8p68_pool68_part_0391
    gPool8p68_pool68_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0396 : BasePool := (.node gPool8p68_pool68_part_0388
    gPool8p68_pool68_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0397 : BasePool := (.leaf ⟨((8005, 5356, 2708), (-4420,
    8315, -3380), (-4060, 1508, 9019)),
    2, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0398 : BasePool := (.leaf ⟨((-4595, 3280, -8260), (-2960,
    8203, 4904), (8380, 4696, -2797)), 2, 5,
    12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0399 : BasePool := (.node gPool8p68_pool68_part_0397
    gPool8p68_pool68_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0400 : BasePool := (.leaf ⟨((-8645, 52, 5036), (-4540,
    -4411, -7748), (2180, -8980, 3835)), 2,
    5, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0401 : BasePool := (.leaf ⟨((-7795, 1760, -6020), (-4640,
    4843, 7424), (4220, 8576, -2957)), 2, 5,
    20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0402 : BasePool := (.node gPool8p68_pool68_part_0400
    gPool8p68_pool68_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0403 : BasePool := (.node gPool8p68_pool68_part_0399
    gPool8p68_pool68_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0404 : BasePool := (.leaf ⟨((9205, -3880, -560), (1624,
    5075, -8468), (3568, 7700,
    5299)), 3, 2, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0405 : BasePool := (.leaf ⟨((1595, 9820, -1060), (8236,
    -1915, -5348), (-5452, -20,
    -8389)), 3, 3, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0406 : BasePool := (.node gPool8p68_pool68_part_0404
    gPool8p68_pool68_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0407 : BasePool := (.leaf ⟨((-7531, 3760, 5408), (-592,
    7795, -6244), (-6560,
    -5020, -5645)), 3, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0408 : BasePool := (.leaf ⟨((-2989, -8780, 3752), (-9548,
    2765, -1136), (-40, -3920,
    -9205)), 3, 3, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0409 : BasePool := (.node gPool8p68_pool68_part_0407
    gPool8p68_pool68_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0410 : BasePool := (.node gPool8p68_pool68_part_0406
    gPool8p68_pool68_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0411 : BasePool := (.node gPool8p68_pool68_part_0403
    gPool8p68_pool68_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0412 : BasePool := (.node gPool8p68_pool68_part_0396
    gPool8p68_pool68_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0413 : BasePool := (.leaf ⟨((-7675, -3500, -5380), (3268,
    -9349, 1420), (-5524, -668, 8315)), 3, 4, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0414 : BasePool := (.leaf ⟨((3539, -1352, 9260), (-8120,
    -5365,
    2320), (4652, -8336, -2995)), 3, 4, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0415 : BasePool := (.node gPool8p68_pool68_part_0413
    gPool8p68_pool68_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0416 : BasePool := (.leaf ⟨((8555, -4640, -2320), (2848,
    461, 9580), (-4336, -8852, 1715)), 3, 4, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0417 : BasePool := (.leaf ⟨((-9995, 440, -80), (200,
    2797,
    -9604), (-400, -9596, -2803)), 3, 5, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0418 : BasePool := (.node gPool8p68_pool68_part_0416
    gPool8p68_pool68_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0419 : BasePool := (.node gPool8p68_pool68_part_0415
    gPool8p68_pool68_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0420 : BasePool := (.leaf ⟨((-8845, 580, 4640),
    (4540, 3443, 8224), (-1120, 9376, -3307)), 3, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0421 : BasePool := (.leaf ⟨((-133, 4156, 9100), (-5644,
    7483, -3500), (-8260, -5180, 2245)), 4, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0422 : BasePool := (.node gPool8p68_pool68_part_0420
    gPool8p68_pool68_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0423 : BasePool := (.leaf ⟨((-9101, -3868, 1520),
    (-2020, 7315, 6520), (-3632, 5624, -7435)), 4, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0424 : BasePool := (.leaf ⟨((-9715, 2080, 1180), (928,
    7829, -6160), (-2204, -5872, -7795)), 4, 1, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0425 : BasePool := (.node gPool8p68_pool68_part_0423
    gPool8p68_pool68_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0426 : BasePool := (.node gPool8p68_pool68_part_0422
    gPool8p68_pool68_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0427 : BasePool := (.node gPool8p68_pool68_part_0419
    gPool8p68_pool68_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0428 : BasePool := (.leaf ⟨((-8077,
    -5636, -1760), (-5764, 8173, 280), (1280, 1240, -9845)), 4, 1, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0429 : BasePool := (.leaf ⟨((-1675,
    -8120, -5600), (-4984, -4205, 7588), (-8512, 4060, -3341)), 4, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0430 : BasePool := (.node gPool8p68_pool68_part_0428
    gPool8p68_pool68_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0431 : BasePool := (.leaf ⟨((6707, -20, -7424), (-2540,
    9395, -2320), (6976, 3440, 6293)), 4, 2, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0432 : BasePool := (.leaf ⟨((3851,
    9232, -200), (3280, -1165, 9380), (8632, -3676, -3475)), 4, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0433 : BasePool := (.node gPool8p68_pool68_part_0431
    gPool8p68_pool68_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0434 : BasePool := (.node gPool8p68_pool68_part_0430
    gPool8p68_pool68_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0435 : BasePool := (.leaf ⟨((-9019, 3892, 1900), (580,
    5435,
    -8380), (-4292, -7444, -5125)), 4, 4, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0436 : BasePool := (.leaf ⟨((5555, -4880, -6740), (3920,
    8683, -3056), (7340, -944, 6733)), 4, 5, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0437 : BasePool := (.node gPool8p68_pool68_part_0435
    gPool8p68_pool68_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0438 : BasePool := (.leaf ⟨((5165, -7832, -3476), (7480,
    6101, -2632), (4180, -1240, 9005)), 4, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0439 : BasePool := (.leaf ⟨((-6035, 6248, 4964), (-7480,
    -2261, -6248), (-2780, -7480, 6035)), 4, 5, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0440 : BasePool := (.node gPool8p68_pool68_part_0438
    gPool8p68_pool68_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0441 : BasePool := (.node gPool8p68_pool68_part_0437
    gPool8p68_pool68_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0442 : BasePool := (.node gPool8p68_pool68_part_0434
    gPool8p68_pool68_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0443 : BasePool := (.node gPool8p68_pool68_part_0427
    gPool8p68_pool68_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0444 : BasePool := (.node gPool8p68_pool68_part_0412
    gPool8p68_pool68_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0445 : BasePool := (.leaf ⟨((5075, -7700, 3880), (-6380,
    -325, 7700), (-5800,
    -6380, -5075)), 4, 0, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0446 : BasePool := (.leaf ⟨((1305, -9810, 1470), (-7830,
    -1929, -5922), (6090,
    -378, -7929)), 0, 5, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0447 : BasePool := (.node gPool8p68_pool68_part_0445
    gPool8p68_pool68_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0448 : BasePool := (.leaf ⟨((2125, -1088, 9716), (8000,
    5909, -1088),
    (-5620, 8000, 2125)), 2, 5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0449 : BasePool := (.leaf ⟨((-5075, -2900, 8120), (7252,
    3661, 5840),
    (-4664, 8848, 245)), 2, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0450 : BasePool := (.node gPool8p68_pool68_part_0448
    gPool8p68_pool68_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0451 : BasePool := (.node gPool8p68_pool68_part_0447
    gPool8p68_pool68_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0452 : BasePool := (.leaf ⟨((-1575, 9870, -450), (8370,
    1575,
    5250), (5250, 450, -8505)), 0, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0453 : BasePool := (.leaf ⟨((7641, 2010, -6138), (5790,
    -6345, 5130),
    (-2862, -7470, -6009)), 0, 3, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0454 : BasePool := (.node gPool8p68_pool68_part_0452
    gPool8p68_pool68_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0455 : BasePool := (.leaf ⟨((2995, 8240, -4820), (-4528,
    -3221,
    -8320), (-8404, 4672, 2765)), 3, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0456 : BasePool := (.leaf ⟨((1747, 1004, 9800), (5804,
    -8147, -200),
    (7960, 5720, -2005)), 4, 4, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0457 : BasePool := (.node gPool8p68_pool68_part_0455
    gPool8p68_pool68_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0458 : BasePool := (.node gPool8p68_pool68_part_0454
    gPool8p68_pool68_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0459 : BasePool := (.node gPool8p68_pool68_part_0451
    gPool8p68_pool68_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0460 : BasePool := (.leaf ⟨((7047, -6846, 1890),
    (-6090, -4455, 6570), (-3654, -5778, -7305)), 0, 4, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0461 : BasePool := (.leaf ⟨((-2985, 9306, -2142),
    (6930, 567, -7194), (-6570, -3630, -6615)), 0, 5, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0462 : BasePool := (.node gPool8p68_pool68_part_0460
    gPool8p68_pool68_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0463 : BasePool := (.leaf ⟨((-5771, -1672,
    -8000), (8120, -2285, -5380), (-928, -9596, 2675)), 3, 4, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0464 : BasePool := (.leaf ⟨((9867, 1656, 0),
    (-1656, 9867, 0), (0, 0, 10005)), 0, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0465 : BasePool := (.node gPool8p68_pool68_part_0463
    gPool8p68_pool68_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0466 : BasePool := (.node gPool8p68_pool68_part_0462
    gPool8p68_pool68_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0467 : BasePool := (.leaf ⟨((-7163, -5684, 4060),
    (-5684, 1363, -8120), (4060, -8120, -4205)), 1, 1, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0468 : BasePool := (.leaf ⟨((-8845, -3364, -3248),
    (-580, 7685, -6380), (4640, -5452, -6989)), 2, 6, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0469 : BasePool := (.node gPool8p68_pool68_part_0467
    gPool8p68_pool68_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0470 : BasePool := (.leaf ⟨((7015, -6026,
    3818), (-230, -5543, -8326), (7130, 5750, -4025)), 2, 6, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0471 : BasePool := (.leaf ⟨((-9545, -2530,
    -1610), (1058, 2185, -9706), (2806, -9430, -1817)), 3, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0472 : BasePool := (.node gPool8p68_pool68_part_0470
    gPool8p68_pool68_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0473 : BasePool := (.node gPool8p68_pool68_part_0469
    gPool8p68_pool68_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0474 : BasePool := (.node gPool8p68_pool68_part_0466
    gPool8p68_pool68_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0475 : BasePool := (.node gPool8p68_pool68_part_0459
    gPool8p68_pool68_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0476 : BasePool := (.leaf ⟨((8845, 1120, 4540), (-2320,
    9485, 2180), (-4060, -2980, 8645)), 1, 0, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0477 : BasePool := (.leaf ⟨((-365, 6520, -7580), (-1880,
    7405, 6460), (9820, 1660, 955)), 1, 0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0478 : BasePool := (.node gPool8p68_pool68_part_0476
    gPool8p68_pool68_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0479 : BasePool := (.leaf ⟨((9605, -2020, 1940), (-2780,
    -6035, 7480), (-340, -7720, -6355)), 1, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0480 : BasePool := (.leaf ⟨((725, 8120, -5800), (-9800,
    1675, 1120), (1880, 5600, 8075)), 1, 0, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0481 : BasePool := (.node gPool8p68_pool68_part_0479
    gPool8p68_pool68_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0482 : BasePool := (.node gPool8p68_pool68_part_0478
    gPool8p68_pool68_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0483 : BasePool := (.leaf ⟨((-8645, 2180, -4540), (-2980,
    -9485, 1120), (-4060, 2320, 8845)), 4, 0, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0484 : BasePool := (.leaf ⟨((-8649, 2418, 4410), (2982,
    -4599, 8370), (4050, 8550, 3255)), 0, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0485 : BasePool := (.node gPool8p68_pool68_part_0483
    gPool8p68_pool68_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0486 : BasePool := (.leaf ⟨((1305, 7062, -6966), (-9570,
    2745, 990), (2610, 6534, 7113)), 0, 6, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0487 : BasePool := (.leaf ⟨((3205, 3940, -8620), (6140,
    -7795, -1280), (-7220, -4880, -4915)), 2, 0, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0488 : BasePool := (.node gPool8p68_pool68_part_0486
    gPool8p68_pool68_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0489 : BasePool := (.node gPool8p68_pool68_part_0485
    gPool8p68_pool68_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0490 : BasePool := (.node gPool8p68_pool68_part_0482
    gPool8p68_pool68_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0491 : BasePool := (.leaf ⟨((5755, 8060, 1420), (260,
    1555,
    -9880), (-8180, 5720, 685)), 3, 0, 5,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0492 : BasePool := (.leaf ⟨((5817, 7506, 3150), (6570,
    -6615, 3630), (4806, -42, -8775)), 0, 1, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0493 : BasePool := (.node gPool8p68_pool68_part_0491
    gPool8p68_pool68_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0494 : BasePool := (.leaf ⟨((2745, 8910, -3630), (9306,
    -3417, -1350), (-2442, -3006, -9225)), 0, 1, 13,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0495 : BasePool := (.leaf ⟨((2631, 9558, 1350), (9342,
    -2169, -2850), (-2430, 2010, -9495)), 0, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0496 : BasePool := (.node gPool8p68_pool68_part_0494
    gPool8p68_pool68_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0497 : BasePool := (.node gPool8p68_pool68_part_0493
    gPool8p68_pool68_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0498 : BasePool := (.leaf ⟨((-5481, 5742, 6090), (-7542,
    -231, -6570), (-3630, -8190, 4455)), 0, 1,
    15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0499 : BasePool := (.leaf ⟨((3225, 9450, -630), (-5166,
    2313, 8250), (7938, -2334, 5625)), 0, 4, 13,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0500 : BasePool := (.node gPool8p68_pool68_part_0498
    gPool8p68_pool68_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0501 : BasePool := (.leaf ⟨((5415, -2682, -7974), (7470,
    5895, 3090), (3870, -7626, 5193)), 0, 6, 3,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0502 : BasePool := (.leaf ⟨((-7785, -3762, -5034), (5130,
    825, -8550), (3630, -9234, 1287)), 0, 6, 17,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0503 : BasePool := (.node gPool8p68_pool68_part_0501
    gPool8p68_pool68_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0504 : BasePool := (.node gPool8p68_pool68_part_0500
    gPool8p68_pool68_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0505 : BasePool := (.node gPool8p68_pool68_part_0497
    gPool8p68_pool68_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0506 : BasePool := (.node gPool8p68_pool68_part_0490
    gPool8p68_pool68_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0507 : BasePool := (.node gPool8p68_pool68_part_0475
    gPool8p68_pool68_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0508 : BasePool := (.node gPool8p68_pool68_part_0444
    gPool8p68_pool68_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0509 : BasePool := (.node gPool8p68_pool68_part_0381
    gPool8p68_pool68_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p68_pool68_part_0510 : BasePool := (.node gPool8p68_pool68_part_0254
    gPool8p68_pool68_part_0509)

/-- Generated certificate root. -/
noncomputable def pool68 : BasePool := gPool8p68_pool68_part_0510

theorem pool68_ok : poolValid 23 29 dirs23 dirs29 pool68 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
