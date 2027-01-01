/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p66 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool66` for the quad geo pool8p66 case. -/
noncomputable abbrev gPool8p66_pool66Part0000 : BasePool := (.leaf ⟨((-461, 8852, 4640), (-9580,
    -1715, 2320), (2848, -4336, 8555)), 4, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0001 : BasePool := (.leaf ⟨((-461, 4640, 8852), (2848,
    8555,
    -4336), (-9580, 2320, -1715)), 4, 2, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0002 : BasePool := (.node gPool8p66_pool66Part0000
    gPool8p66_pool66Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0003 : BasePool := (.leaf ⟨((-1495, -2990, 9430), (230,
    -9545, -2990), (9890, -230, 1495)), 4, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0004 : BasePool := (.leaf ⟨((-3335, -6670, -6670), (7406,
    -6233, 2530), (-5842, -4094, 7015)), 4, 4, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0005 : BasePool := (.node gPool8p66_pool66Part0003
    gPool8p66_pool66Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0006 : BasePool := (.node gPool8p66_pool66Part0002
    gPool8p66_pool66Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0007 : BasePool := (.leaf ⟨((5895, 2430,
    -7710), (-4122, -7305, -5454), (-6954, 6390, -3303)), 0, 3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0008 : BasePool := (.leaf ⟨((1305, -7830,
    -6090), (-4158, 5145, -7506), (9006, 3510, -2583)), 0, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0009 : BasePool := (.node gPool8p66_pool66Part0007
    gPool8p66_pool66Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0010 : BasePool := (.leaf ⟨((-1165,
    -9820, 1520), (8284, -1805, -5312), (5488, 640, 8341)), 1, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0011 : BasePool := (.leaf ⟨((-9595, -2380,
    -1540), (2716, -9275, -2588), (-812, -2900, 9541)), 1, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0012 : BasePool := (.node gPool8p66_pool66Part0010
    gPool8p66_pool66Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0013 : BasePool := (.node gPool8p66_pool66Part0009
    gPool8p66_pool66Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0014 : BasePool := (.node gPool8p66_pool66Part0006
    gPool8p66_pool66Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0015 : BasePool := (.leaf ⟨((-83, 4840, -8756), (7480,
    5845,
    3160), (6644, -6520, -3667)), 1, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0016 : BasePool := (.leaf ⟨((-2299, 9332, 2780), (9020,
    965,
    4220), (3668, 3476, -8635)), 1, 4, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0017 : BasePool := (.node gPool8p66_pool66Part0015
    gPool8p66_pool66Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0018 : BasePool := (.leaf ⟨((8635, -2780, 4220), (4364,
    8315, -3452), (-2548, 4820, 8389)), 2, 3, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0019 : BasePool := (.leaf ⟨((4795, 6940, -5380), (2572,
    -6971, -6700), (-8396, 1828, -5125)), 2, 4, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0020 : BasePool := (.node gPool8p66_pool66Part0018
    gPool8p66_pool66Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0021 : BasePool := (.node gPool8p66_pool66Part0017
    gPool8p66_pool66Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0022 : BasePool := (.leaf ⟨((307, 9260, -3776), (6700,
    -2995, -6800), (-7424, -2320, -6293)), 3, 3, 16,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0023 : BasePool := (.leaf ⟨((811, -9640, 2552), (5048,
    2605,
    8236), (-8600, 620, 5075)), 4, 3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0024 : BasePool := (.node gPool8p66_pool66Part0022
    gPool8p66_pool66Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0025 : BasePool := (.leaf ⟨((2185, 6670, -7130), (-3634,
    7337, 5750), (9062, 1334, 4025)), 1, 4, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0026 : BasePool := (.leaf ⟨((8775, 2850, 3870), (-4794,
    4617, 7470), (342, -8406, 5415)), 0, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0027 : BasePool := (.node gPool8p66_pool66Part0025
    gPool8p66_pool66Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0028 : BasePool := (.node gPool8p66_pool66Part0024
    gPool8p66_pool66Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0029 : BasePool := (.node gPool8p66_pool66Part0021
    gPool8p66_pool66Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0030 : BasePool := (.node gPool8p66_pool66Part0014
    gPool8p66_pool66Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0031 : BasePool := (.leaf ⟨((-3225, 9450, -630), (-6174,
    -1593, 7710), (7182, 2874,
    6345)), 0, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0032 : BasePool := (.leaf ⟨((1305, -6090, -7830), (-9006,
    2583, -3510), (4158, 7506,
    -5145)), 0, 4, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0033 : BasePool := (.node gPool8p66_pool66Part0031
    gPool8p66_pool66Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0034 : BasePool := (.leaf ⟨((-83, -8756, 4840), (6644,
    -3667, -6520), (7480,
    3160, 5845)), 1, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0035 : BasePool := (.leaf ⟨((2605, -6740, -6920), (-1772,
    -7379, 6520), (-9496, -472,
    -3115)), 1, 4, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0036 : BasePool := (.node gPool8p66_pool66Part0034
    gPool8p66_pool66Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0037 : BasePool := (.node gPool8p66_pool66Part0033
    gPool8p66_pool66Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0038 : BasePool := (.leaf ⟨((-1165, 1520, -9820), (5488,
    8341, 640),
    (8284, -5312, -1805)), 1, 4, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0039 : BasePool := (.leaf ⟨((-9595, -1540, -2380), (-812,
    9541, -2900),
    (2716, -2588, -9275)), 1, 4, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0040 : BasePool := (.node gPool8p66_pool66Part0038
    gPool8p66_pool66Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0041 : BasePool := (.leaf ⟨((1477, -836, 9860), (7564,
    6523,
    -580),
    (-6380, 7540, 1595)), 2, 4, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0042 : BasePool := (.leaf ⟨((8635, 4220, -2780), (2548,
    -8389, -4820),
    (-4364, 3452, -8315)), 3, 4, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0043 : BasePool := (.node gPool8p66_pool66Part0041
    gPool8p66_pool66Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0044 : BasePool := (.node gPool8p66_pool66Part0040
    gPool8p66_pool66Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0045 : BasePool := (.node gPool8p66_pool66Part0037
    gPool8p66_pool66Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0046 : BasePool := (.leaf ⟨((6293, -2320, -7424),
    (2320, -8555, 4640), (-7424, -4640, -4843)), 2, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0047 : BasePool := (.leaf ⟨((-7163, 4060, 5684),
    (-4060, 4205, -8120), (-5684, -8120, -1363)), 2, 3, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0048 : BasePool := (.node gPool8p66_pool66Part0046
    gPool8p66_pool66Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0049 : BasePool := (.leaf ⟨((2555, -8780,
    -4060), (9580, 1715, 2320), (-1340, -4480, 8845)), 3, 0, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0050 : BasePool := (.leaf ⟨((2605, -6920,
    -6740), (4280, 7085, -5620), (8660, -1420, 4805)), 1, 0, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0051 : BasePool := (.node gPool8p66_pool66Part0049
    gPool8p66_pool66Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0052 : BasePool := (.node gPool8p66_pool66Part0048
    gPool8p66_pool66Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0053 : BasePool := (.leaf ⟨((7435, 1520, 6520), (-2320,
    -8555, 4640), (6280, -4960, -6005)), 3, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0054 : BasePool := (.leaf ⟨((-9205, 3160, 2320), (40,
    -5845,
    8120), (3920, 7480, 5365)), 4, 0, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0055 : BasePool := (.node gPool8p66_pool66Part0053
    gPool8p66_pool66Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0056 : BasePool := (.leaf ⟨((6345, -4770, -6090), (-630,
    -8169, 5742), (-7710, -3258, -5481)), 0, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0057 : BasePool := (.leaf ⟨((-9705, -1890, -1530),
    (-1530,
    9639, -2202), (1890, -1902, -9639)), 0, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0058 : BasePool := (.node gPool8p66_pool66Part0056
    gPool8p66_pool66Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0059 : BasePool := (.node gPool8p66_pool66Part0055
    gPool8p66_pool66Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0060 : BasePool := (.node gPool8p66_pool66Part0052
    gPool8p66_pool66Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0061 : BasePool := (.node gPool8p66_pool66Part0045
    gPool8p66_pool66Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0062 : BasePool := (.node gPool8p66_pool66Part0030
    gPool8p66_pool66Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0063 : BasePool := (.leaf ⟨((-9495, 3066, -738), (3090,
    9513, -234), (630,
    -450, -9975)), 0, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0064 : BasePool := (.leaf ⟨((7885, 5680, 2380), (-6080,
    7795, 1540), (-980, -2660,
    9595)), 1, 0, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0065 : BasePool := (.node gPool8p66_pool66Part0063
    gPool8p66_pool66Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0066 : BasePool := (.leaf ⟨((-9715, -580, 2320), (2020,
    3205, 9260), (-1280, 9460,
    -2995)), 2, 0, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0067 : BasePool := (.leaf ⟨((-9355, -440, -3520), (440,
    -9995, 80), (-3520, -80, 9365)),
    3, 0, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0068 : BasePool := (.node gPool8p66_pool66Part0066
    gPool8p66_pool66Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0069 : BasePool := (.node gPool8p66_pool66Part0065
    gPool8p66_pool66Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0070 : BasePool := (.leaf ⟨((9205, 3440, 1880), (560,
    3595,
    -9320), (-3880, 8680,
    3115)), 4, 0, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0071 : BasePool := (.leaf ⟨((-8631, -1470, -4842), (150,
    9495, -3150), (5058, -2790,
    -8169)), 0, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0072 : BasePool := (.node gPool8p66_pool66Part0070
    gPool8p66_pool66Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0073 : BasePool := (.leaf ⟨((1305, 7830, -6090), (4158,
    5145, 7506), (9006, -3510,
    -2583)), 0, 3, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0074 : BasePool := (.leaf ⟨((-5895, -2682, 7626), (7470,
    -5415, 3870), (3090, 7974,
    5193)), 0, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0075 : BasePool := (.node gPool8p66_pool66Part0073
    gPool8p66_pool66Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0076 : BasePool := (.node gPool8p66_pool66Part0072
    gPool8p66_pool66Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0077 : BasePool := (.node gPool8p66_pool66Part0069
    gPool8p66_pool66Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0078 : BasePool := (.leaf ⟨((-855, -7302, 6786), (-9570,
    -1305,
    -2610), (2790, -6714, -6873)), 0, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0079 : BasePool := (.leaf ⟨((-4717, -5020, 7256), (1180,
    7795, 6160),
    (-8744, 3760, -3083)), 1, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0080 : BasePool := (.node gPool8p66_pool66Part0078
    gPool8p66_pool66Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0081 : BasePool := (.leaf ⟨((1069, 9940, -392), (-1708,
    -205,
    -9856), (-9800, 1120, 1675)), 1, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0082 : BasePool := (.leaf ⟨((-301, 9368, 3500), (5320,
    3115,
    -7880),
    (-8468, 1624, -5075)), 1, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0083 : BasePool := (.node gPool8p66_pool66Part0081
    gPool8p66_pool66Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0084 : BasePool := (.node gPool8p66_pool66Part0080
    gPool8p66_pool66Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0085 : BasePool := (.leaf ⟨((8645, 1724, -4732), (980,
    8645,
    4940), (4940, -4732, 7301)), 1, 6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0086 : BasePool := (.leaf ⟨((-6005, -200, -8000), (6520,
    5677, -5036),
    (4640, -8236, -3277)), 1, 6, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0087 : BasePool := (.node gPool8p66_pool66Part0085
    gPool8p66_pool66Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0088 : BasePool := (.leaf ⟨((9005, -2632, 3476), (-1240,
    6101,
    7832), (-4180, -7480, 5165)), 1, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0089 : BasePool := (.leaf ⟨((395, 6944, -7192), (-9920,
    1165, 580),
    (1240, 7108, 6931)), 1, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0090 : BasePool := (.node gPool8p66_pool66Part0088
    gPool8p66_pool66Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0091 : BasePool := (.node gPool8p66_pool66Part0087
    gPool8p66_pool66Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0092 : BasePool := (.node gPool8p66_pool66Part0084
    gPool8p66_pool66Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0093 : BasePool := (.node gPool8p66_pool66Part0077
    gPool8p66_pool66Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0094 : BasePool := (.leaf ⟨((-755, 7300,
    -6800), (4220, 6413, 6416), (9040, -2384, -3563)), 1, 6, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0095 : BasePool := (.leaf ⟨((-9395, -2540,
    2320), (-20, -6707, -7424), (3440, -6976, 6293)), 1, 6, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0096 : BasePool := (.node gPool8p66_pool66Part0094
    gPool8p66_pool66Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0097 : BasePool := (.leaf ⟨((9355, 1408,
    3256), (1760, 6131, -7708), (-3080, 7780, 5485)), 1, 6, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0098 : BasePool := (.leaf ⟨((-9845, 1768, -224),
    (-1240, -7699, -6268), (-1280, -6140, 7795)), 1, 6, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0099 : BasePool := (.node gPool8p66_pool66Part0097
    gPool8p66_pool66Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0100 : BasePool := (.node gPool8p66_pool66Part0096
    gPool8p66_pool66Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0101 : BasePool := (.leaf ⟨((-6635,
    7120, -2320), (-496, 2675, 9628), (7472, 6500, -1421)), 2, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0102 : BasePool := (.leaf ⟨((4019, -8660,
    -2992), (-1492, 2605, -9544), (9040, 4280, -245)), 3, 3, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0103 : BasePool := (.node gPool8p66_pool66Part0101
    gPool8p66_pool66Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0104 : BasePool := (.leaf ⟨((965, -9932,
    -724), (4220, -251, 9068), (-9020, -1180, 4165)), 3, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0105 : BasePool := (.leaf ⟨((-755, 1760, 9820),
    (8800, 4757, -176), (-4700, 8624, -1907)), 3, 6, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0106 : BasePool := (.node gPool8p66_pool66Part0104
    gPool8p66_pool66Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0107 : BasePool := (.node gPool8p66_pool66Part0103
    gPool8p66_pool66Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0108 : BasePool := (.node gPool8p66_pool66Part0100
    gPool8p66_pool66Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0109 : BasePool := (.leaf ⟨((-1043, 9800, 1724), (-7880,
    245, -6160), (-6076, -2000, 7693)), 4, 3, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0110 : BasePool := (.leaf ⟨((-5387, -4984, 6800), (-1784,
    -7213, -6700), (8240, -4820, 2995)), 4, 4, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0111 : BasePool := (.node gPool8p66_pool66Part0109
    gPool8p66_pool66Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0112 : BasePool := (.leaf ⟨((2125, 1088, 9716), (-8000,
    5909, 1088), (-5620, -8000, 2125)), 4, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0113 : BasePool := (.leaf ⟨((-7795, -4220, -4640),
    (-6020,
    2957, 7424), (-1760, 8576, -4843)), 4, 6, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0114 : BasePool := (.node gPool8p66_pool66Part0112
    gPool8p66_pool66Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0115 : BasePool := (.node gPool8p66_pool66Part0111
    gPool8p66_pool66Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0116 : BasePool := (.leaf ⟨((-4205, -8932, -1624),
    (-8540,
    4499, -2632), (3080, 280, -9515)), 4, 6, 22,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0117 : BasePool := (.leaf ⟨((-3725, 4304, 8228), (-4880,
    6635, -5680), (-7900, -6128, -371)), 4, 6, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0118 : BasePool := (.node gPool8p66_pool66Part0116
    gPool8p66_pool66Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0119 : BasePool := (.leaf ⟨((-557, 8980, 4376), (7340,
    -2605, 6280), (6776, 3560, -6443)), 2, 3, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0120 : BasePool := (.leaf ⟨((1235, -4052, -9064), (980,
    9139, -3952), (9880, -400, 1525)), 3, 6, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0121 : BasePool := (.node gPool8p66_pool66Part0119
    gPool8p66_pool66Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0122 : BasePool := (.node gPool8p66_pool66Part0118
    gPool8p66_pool66Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0123 : BasePool := (.node gPool8p66_pool66Part0115
    gPool8p66_pool66Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0124 : BasePool := (.node gPool8p66_pool66Part0108
    gPool8p66_pool66Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0125 : BasePool := (.node gPool8p66_pool66Part0093
    gPool8p66_pool66Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0126 : BasePool := (.node gPool8p66_pool66Part0062
    gPool8p66_pool66Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0127 : BasePool := (.leaf ⟨((5075, 8236, 2552), (6380,
    -1595, -7540),
    (-5800, 5452, -6061)), 3, 6, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0128 : BasePool := (.leaf ⟨((2745, -8250, -4950), (-4950,
    -5625, 6630),
    (-8250, 630, -5625)), 0, 0, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0129 : BasePool := (.node gPool8p66_pool66Part0127
    gPool8p66_pool66Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0130 : BasePool := (.leaf ⟨((2185, 9706, -1058), (9430,
    -1817,
    2806), (2530, -1610, -9545)), 1, 6, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0131 : BasePool := (.leaf ⟨((6035, 7720, 2020), (7480,
    -6355, 1940),
    (2780, 340, -9605)), 4, 0, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0132 : BasePool := (.node gPool8p66_pool66Part0130
    gPool8p66_pool66Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0133 : BasePool := (.node gPool8p66_pool66Part0129
    gPool8p66_pool66Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0134 : BasePool := (.leaf ⟨((-1305, 7830, -6090), (-990,
    6009, 7938), (9870, 1638, -9)), 0, 6, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0135 : BasePool := (.leaf ⟨((-955, -7220, 6860), (-7580,
    4997,
    4204), (-6460, -4796, -5947)), 3, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0136 : BasePool := (.node gPool8p66_pool66Part0134
    gPool8p66_pool66Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0137 : BasePool := (.leaf ⟨((6293, -7424, -2320), (7424,
    4843, 4640), (-2320, -4640, 8555)), 3, 4, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0138 : BasePool := (.leaf ⟨((-6233, 4094, -6670), (2530,
    -7015,
    -6670), (-7406, -5842, 3335)), 4, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0139 : BasePool := (.node gPool8p66_pool66Part0137
    gPool8p66_pool66Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0140 : BasePool := (.node gPool8p66_pool66Part0136
    gPool8p66_pool66Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0141 : BasePool := (.node gPool8p66_pool66Part0133
    gPool8p66_pool66Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0142 : BasePool := (.leaf ⟨((2555, -4060,
    -8780), (-1340, 8845, -4480), (9580, 2320, 1715)), 2, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0143 : BasePool := (.leaf ⟨((-3605, 2320, -9040),
    (7280, -5365, -4280), (-5840, -8120, 245)), 2, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0144 : BasePool := (.node gPool8p66_pool66Part0142
    gPool8p66_pool66Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0145 : BasePool := (.leaf ⟨((2605, -6740,
    -6920), (8660, 4805, -1420), (4280, -5620, 7085)), 1, 0, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0146 : BasePool := (.leaf ⟨((-1925, -4700,
    8620), (9380, -3475, 200), (2900, 8120, 5075)), 1, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0147 : BasePool := (.node gPool8p66_pool66Part0145
    gPool8p66_pool66Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0148 : BasePool := (.node gPool8p66_pool66Part0144
    gPool8p66_pool66Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0149 : BasePool := (.leaf ⟨((7435,
    6520, 1520), (6280, -6005, -4960), (-2320, 4640, -8555)), 2, 0, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0150 : BasePool := (.leaf ⟨((-9705,
    -1530, -1890), (-1890, 9639, 1902), (1530, 2202, -9639)), 0, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0151 : BasePool := (.node gPool8p66_pool66Part0149
    gPool8p66_pool66Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0152 : BasePool := (.leaf ⟨((-9495, -738, 3066), (-630,
    9975, 450), (-3090, 234, -9513)), 0, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0153 : BasePool := (.leaf ⟨((-3321,
    -1422, -9330), (4122, 8679, -2790), (8490, -4770, -2295)), 0, 4, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0154 : BasePool := (.node gPool8p66_pool66Part0152
    gPool8p66_pool66Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0155 : BasePool := (.node gPool8p66_pool66Part0151
    gPool8p66_pool66Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0156 : BasePool := (.node gPool8p66_pool66Part0148
    gPool8p66_pool66Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0157 : BasePool := (.node gPool8p66_pool66Part0141
    gPool8p66_pool66Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0158 : BasePool := (.leaf ⟨((-8631, -4842, -1470), (5058,
    -8169, -2790), (150, -3150, 9495)), 0, 4,
    19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0159 : BasePool := (.leaf ⟨((5481, -2958, 7830), (-42,
    -9369, -3510), (8370, 1890, -5145)), 0, 4, 22,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0160 : BasePool := (.node gPool8p66_pool66Part0158
    gPool8p66_pool66Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0161 : BasePool := (.leaf ⟨((-9705, -1386, -1998),
    (-1890,
    -873, 9786), (-1530, 9870, 585)), 0, 5,
    3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0162 : BasePool := (.leaf ⟨((4455, -4374, 7818), (8910,
    1257, -4374), (930, 8910, 4455)), 0, 5, 21,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0163 : BasePool := (.node gPool8p66_pool66Part0161
    gPool8p66_pool66Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0164 : BasePool := (.node gPool8p66_pool66Part0160
    gPool8p66_pool66Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0165 : BasePool := (.leaf ⟨((-9043, 4280, -76), (200,
    245,
    -10000), (-4276, -9040, -307)),
    1, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0166 : BasePool := (.leaf ⟨((-4717, 7256, -5020), (-8744,
    -3083, 3760), (1180, 6160, 7795)), 1, 4,
    20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0167 : BasePool := (.node gPool8p66_pool66Part0165
    gPool8p66_pool66Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0168 : BasePool := (.leaf ⟨((-9205, -3880, 560), (-3880,
    8813, -2716), (560, -2716, -9613)), 1,
    5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0169 : BasePool := (.leaf ⟨((9355, 3256, 1408), (-3080,
    5485, 7780), (1760, -7708, 6131)), 1, 5, 3,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0170 : BasePool := (.node gPool8p66_pool66Part0168
    gPool8p66_pool66Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0171 : BasePool := (.node gPool8p66_pool66Part0167
    gPool8p66_pool66Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0172 : BasePool := (.node gPool8p66_pool66Part0164
    gPool8p66_pool66Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0173 : BasePool := (.leaf ⟨((-9845, -224, 1768), (-1280,
    7795, -6140), (-1240,
    -6268, -7699)), 1, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0174 : BasePool := (.leaf ⟨((-755, -6800, 7300), (9040,
    -3563, -2384), (4220, 6416,
    6413)), 1, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0175 : BasePool := (.node gPool8p66_pool66Part0173
    gPool8p66_pool66Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0176 : BasePool := (.leaf ⟨((9005, 3476, -2632), (-4180,
    5165, -7480), (-1240, 7832,
    6101)), 1, 5, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0177 : BasePool := (.leaf ⟨((8645, -4732, 1724), (4940,
    7301, -4732), (980, 4940, 8645)),
    1, 5, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0178 : BasePool := (.node gPool8p66_pool66Part0176
    gPool8p66_pool66Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0179 : BasePool := (.node gPool8p66_pool66Part0175
    gPool8p66_pool66Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0180 : BasePool := (.leaf ⟨((-557, -7340, 6776), (8980,
    2605, 3560), (-4376, 6280,
    6443)), 2, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0181 : BasePool := (.leaf ⟨((3541, -8600, -3688), (-1912,
    -4525, 8716), (-9160, -2380,
    -3245)), 2, 3, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0182 : BasePool := (.node gPool8p66_pool66Part0180
    gPool8p66_pool66Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0183 : BasePool := (.leaf ⟨((-755, 9820, 1760), (-4700,
    -1907, 8624), (8800, -176,
    4757)), 2, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0184 : BasePool := (.leaf ⟨((-3245, -8180, 4760), (-5900,
    5683, 5744), (-7400, -944,
    -6667)), 2, 5, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0185 : BasePool := (.node gPool8p66_pool66Part0183
    gPool8p66_pool66Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0186 : BasePool := (.node gPool8p66_pool66Part0182
    gPool8p66_pool66Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0187 : BasePool := (.node gPool8p66_pool66Part0179
    gPool8p66_pool66Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0188 : BasePool := (.node gPool8p66_pool66Part0172
    gPool8p66_pool66Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0189 : BasePool := (.node gPool8p66_pool66Part0157
    gPool8p66_pool66Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0190 : BasePool := (.leaf ⟨((3605, -3568, -8624),
    (-5840, 6349, -5068), (7280, 6860, 205)), 2, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0191 : BasePool := (.leaf ⟨((-1555, -6136, -7748),
    (5720, -6955, 4360), (-8060, -3752, 4589)), 2, 5, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0192 : BasePool := (.node gPool8p66_pool66Part0190
    gPool8p66_pool66Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0193 : BasePool := (.leaf ⟨((-6635, -2320,
    7120), (-7472, 1421, -6500), (496, -9628, -2675)), 3, 4, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0194 : BasePool := (.leaf ⟨((2827, 2864, 9160),
    (-1936, 9523, -2380), (-9400, -1100, 3245)), 3, 4, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0195 : BasePool := (.node gPool8p66_pool66Part0193
    gPool8p66_pool66Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0196 : BasePool := (.node gPool8p66_pool66Part0192
    gPool8p66_pool66Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0197 : BasePool := (.leaf ⟨((-5387,
    6800, -4984), (-8240, -2995, 4820), (1784, 6700, 7213)), 4, 3, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0198 : BasePool := (.leaf ⟨((-4205, -1624,
    -8932), (-3080, 9515, -280), (8540, 2632, -4499)), 4, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0199 : BasePool := (.node gPool8p66_pool66Part0197
    gPool8p66_pool66Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0200 : BasePool := (.leaf ⟨((9605, 2020,
    -1940), (1940, -9797, -596), (-2020, 196, -9797)), 4, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0201 : BasePool := (.leaf ⟨((2125, 9716, 1088),
    (-5620, 2125, -8000), (-8000, 1088, 5909)), 4, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0202 : BasePool := (.node gPool8p66_pool66Part0200
    gPool8p66_pool66Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0203 : BasePool := (.node gPool8p66_pool66Part0199
    gPool8p66_pool66Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0204 : BasePool := (.node gPool8p66_pool66Part0196
    gPool8p66_pool66Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0205 : BasePool := (.leaf ⟨((3795, -4140, 8280), (-4140,
    -8763, -2484), (8280, -2484, -5037)), 0, 5, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0206 : BasePool := (.leaf ⟨((-4025, -8050, 4370), (-2254,
    5497, 8050), (-8878, 2254, -4025)), 4, 4, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0207 : BasePool := (.node gPool8p66_pool66Part0205
    gPool8p66_pool66Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0208 : BasePool := (.leaf ⟨((4455, -930, -8910), (-8190,
    -4455, -3630), (-3630, 8910, -2745)), 0, 0, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0209 : BasePool := (.leaf ⟨((9995, -400, 200), (400,
    5995,
    -8000), (200, 8000, 6005)), 1, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0210 : BasePool := (.node gPool8p66_pool66Part0208
    gPool8p66_pool66Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0211 : BasePool := (.node gPool8p66_pool66Part0207
    gPool8p66_pool66Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0212 : BasePool := (.leaf ⟨((7867, 3044, 5380), (-1844,
    9467, -2660), (-5900, 1100, 8005)), 3, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0213 : BasePool := (.leaf ⟨((-5145, 7830, -3510), (-3510,
    -5655, -7470), (-7830, -2610, 5655)), 0, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0214 : BasePool := (.node gPool8p66_pool66Part0212
    gPool8p66_pool66Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0215 : BasePool := (.leaf ⟨((7955, 580, 6040), (4220,
    -7685,
    -4820), (4360, 6380, -6355)), 4, 0, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0216 : BasePool := (.leaf ⟨((7955, -4360, -4220), (6040,
    6355, 4820), (580, -6380, 7685)), 2, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0217 : BasePool := (.node gPool8p66_pool66Part0215
    gPool8p66_pool66Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0218 : BasePool := (.node gPool8p66_pool66Part0214
    gPool8p66_pool66Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0219 : BasePool := (.node gPool8p66_pool66Part0211
    gPool8p66_pool66Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0220 : BasePool := (.node gPool8p66_pool66Part0204
    gPool8p66_pool66Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0221 : BasePool := (.leaf ⟨((4089, 4698, 7830), (-4698,
    8439, -2610), (-7830, -2610,
    5655)), 0, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0222 : BasePool := (.leaf ⟨((-7163, 5684, -4060), (5684,
    1363, -8120), (-4060, -8120,
    -4205)), 4, 4, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0223 : BasePool := (.node gPool8p66_pool66Part0221
    gPool8p66_pool66Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0224 : BasePool := (.leaf ⟨((3465, 1470, -9270), (6930,
    -7065, 1470), (-6330,
    -6930, -3465)), 0, 0, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0225 : BasePool := (.leaf ⟨((2185, -1058, 9706), (2530,
    -9545, -1610), (9430,
    2806, -1817)), 1, 5, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0226 : BasePool := (.node gPool8p66_pool66Part0224
    gPool8p66_pool66Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0227 : BasePool := (.node gPool8p66_pool66Part0223
    gPool8p66_pool66Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0228 : BasePool := (.leaf ⟨((6035, 2020, 7720), (2780,
    -9605, 340),
    (7480, 1940, -6355)), 4, 0, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0229 : BasePool := (.leaf ⟨((-955, 6860, -7220), (-6460,
    -5947, -4796),
    (-7580, 4204, 4997)), 2, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0230 : BasePool := (.node gPool8p66_pool66Part0228
    gPool8p66_pool66Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0231 : BasePool := (.leaf ⟨((4347, -6900, -5796), (4140,
    7245, -5520),
    (8004, 0, 6003)), 0, 3, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0232 : BasePool := (.leaf ⟨((6061, -5452, -5800), (-7540,
    -1595, -6380), (2552,
    8236, -5075)), 4, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0233 : BasePool := (.node gPool8p66_pool66Part0231
    gPool8p66_pool66Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0234 : BasePool := (.node gPool8p66_pool66Part0230
    gPool8p66_pool66Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0235 : BasePool := (.node gPool8p66_pool66Part0227
    gPool8p66_pool66Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0236 : BasePool := (.leaf ⟨((-4147, 7540, 5104), (6380,
    -1595, 7540), (6496, 6380, -4147)), 4, 2, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0237 : BasePool := (.leaf ⟨((-9019, 4060, -1508), (4292,
    8845,
    -1856), (580, -2320, -9715)), 4, 3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0238 : BasePool := (.node gPool8p66_pool66Part0236
    gPool8p66_pool66Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0239 : BasePool := (.leaf ⟨((-725, -8120, -5800), (9976,
    -725, -232), (-232, -5800, 8149)), 2, 2, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0240 : BasePool := (.leaf ⟨((-5075, 812, 8584), (-2900,
    -9541,
    -812), (8120, -2900, 5075)), 3, 6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0241 : BasePool := (.node gPool8p66_pool66Part0239
    gPool8p66_pool66Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0242 : BasePool := (.node gPool8p66_pool66Part0238
    gPool8p66_pool66Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0243 : BasePool := (.leaf ⟨((8845, 4640, 580), (2320,
    -3277, -9164), (-4060, 8236, -3973)), 3, 6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0244 : BasePool := (.leaf ⟨((7335, 6630, -1530), (1530,
    585,
    9870), (6630, -7470, -585)), 0, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0245 : BasePool := (.node gPool8p66_pool66Part0243
    gPool8p66_pool66Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0246 : BasePool := (.leaf ⟨((7337, -5750, -3634), (1334,
    -4025, 9062), (-6670, -7130, -2185)), 3, 2, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0247 : BasePool := (.leaf ⟨((-9913, 1334, -230), (-230,
    -3335, -9430), (-1334, -9338, 3335)), 2, 4, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0248 : BasePool := (.node gPool8p66_pool66Part0246
    gPool8p66_pool66Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0249 : BasePool := (.node gPool8p66_pool66Part0245
    gPool8p66_pool66Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0250 : BasePool := (.node gPool8p66_pool66Part0242
    gPool8p66_pool66Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0251 : BasePool := (.node gPool8p66_pool66Part0235
    gPool8p66_pool66Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0252 : BasePool := (.node gPool8p66_pool66Part0220
    gPool8p66_pool66Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0253 : BasePool := (.node gPool8p66_pool66Part0189
    gPool8p66_pool66Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0254 : BasePool := (.node gPool8p66_pool66Part0126
    gPool8p66_pool66Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0255 : BasePool := (.leaf ⟨((-5075, 6380, 5800), (-8236,
    -1595, -5452), (-2552, -7540, 6061)), 3,
    3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0256 : BasePool := (.leaf ⟨((-8855, 3910, -2530), (3910,
    3289, -8602), (-2530, -8602, -4439)), 2, 6,
    0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0257 : BasePool := (.node gPool8p66_pool66Part0255
    gPool8p66_pool66Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0258 : BasePool := (.leaf ⟨((4455, 930, -8910), (8190,
    -4455, 3630), (-3630, -8910, -2745)), 0, 0,
    18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0259 : BasePool := (.leaf ⟨((-6125, 5800, 5380), (7880,
    5075, 3500), (-700, 6380, -7675)), 1, 0, 6,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0260 : BasePool := (.node gPool8p66_pool66Part0258
    gPool8p66_pool66Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0261 : BasePool := (.node gPool8p66_pool66Part0257
    gPool8p66_pool66Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0262 : BasePool := (.leaf ⟨((595, -8680, -4940), (-9880,
    -1235, 980), (-1460, 4820, -8645)),
    3, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0263 : BasePool := (.leaf ⟨((2555, -1340, -9580), (-4060,
    8845, -2320), (8780, 4480, 1715)), 3, 0,
    7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0264 : BasePool := (.node gPool8p66_pool66Part0262
    gPool8p66_pool66Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0265 : BasePool := (.leaf ⟨((-4595, -3280, 8260), (-8480,
    -1165, -5180), (2660, -9380, -2245)),
    3, 0, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0266 : BasePool := (.leaf ⟨((-9715, 2020, -1280), (580,
    -3205, -9460), (-2320, -9260, 2995)), 4, 0,
    24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0267 : BasePool := (.node gPool8p66_pool66Part0265
    gPool8p66_pool66Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0268 : BasePool := (.node gPool8p66_pool66Part0264
    gPool8p66_pool66Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0269 : BasePool := (.node gPool8p66_pool66Part0261
    gPool8p66_pool66Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0270 : BasePool := (.leaf ⟨((-8555, -1520, 4960), (-2320,
    -7435, -6280), (4640,
    -6520, 6005)), 1, 0, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0271 : BasePool := (.leaf ⟨((-5485, 8120, -2020), (-3080,
    -4205, -8540), (-7780,
    -4060, 4805)), 1, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0272 : BasePool := (.node gPool8p66_pool66Part0270
    gPool8p66_pool66Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0273 : BasePool := (.leaf ⟨((-6035, -2780, 7480), (-2020,
    9605, 1940),
    (-7720, -340, -6355)), 1, 0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0274 : BasePool := (.leaf ⟨((-7795, 6020, 1760), (-1180,
    -4165, 9020),
    (6160, 6820, 3955)), 1, 0, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0275 : BasePool := (.node gPool8p66_pool66Part0273
    gPool8p66_pool66Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0276 : BasePool := (.node gPool8p66_pool66Part0272
    gPool8p66_pool66Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0277 : BasePool := (.leaf ⟨((3475, -9380, -200), (4700,
    1925,
    -8620), (8120, 2900, 5075)), 1, 0, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0278 : BasePool := (.leaf ⟨((-5485, -2020, 8120), (-7780,
    4805,
    -4060), (-3080, -8540, -4205)), 1, 0, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0279 : BasePool := (.node gPool8p66_pool66Part0277
    gPool8p66_pool66Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0280 : BasePool := (.leaf ⟨((-1595, 7540, 6380), (-7540,
    3245, -5720), (-6380, -5720, 5165)), 2, 0, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0281 : BasePool := (.leaf ⟨((-9005, -4360, -20), (-1240,
    2605, -9580), (4180, -8620, -2885)), 3, 0, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0282 : BasePool := (.node gPool8p66_pool66Part0280
    gPool8p66_pool66Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0283 : BasePool := (.node gPool8p66_pool66Part0279
    gPool8p66_pool66Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0284 : BasePool := (.node gPool8p66_pool66Part0276
    gPool8p66_pool66Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0285 : BasePool := (.node gPool8p66_pool66Part0269
    gPool8p66_pool66Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0286 : BasePool := (.leaf ⟨((1925, -9380, -2900), (-4700,
    -3475, 8120), (-8620, -200, -5075)), 4, 0, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0287 : BasePool := (.leaf ⟨((-9205, 40, -3920), (-3160,
    5845, 7480), (2320, 8120, -5365)), 4, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0288 : BasePool := (.node gPool8p66_pool66Part0286
    gPool8p66_pool66Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0289 : BasePool := (.leaf ⟨((-5845, -40, 8120), (-3160,
    -9205, -2320), (7480, -3920, 5365)), 1, 0, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0290 : BasePool := (.leaf ⟨((9485, 2180, -2320), (-2980,
    8645, -4060), (1120, 4540, 8845)), 1, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0291 : BasePool := (.node gPool8p66_pool66Part0289
    gPool8p66_pool66Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0292 : BasePool := (.node gPool8p66_pool66Part0288
    gPool8p66_pool66Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0293 : BasePool := (.leaf ⟨((7435, -1520, 6520), (2320,
    -8555, -4640), (6280, 4960, -6005)), 1, 0, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0294 : BasePool := (.leaf ⟨((-7795, -5680, -2660), (6080,
    -7885, -980), (-1540, -2380, 9595)), 2, 0, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0295 : BasePool := (.node gPool8p66_pool66Part0293
    gPool8p66_pool66Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0296 : BasePool := (.leaf ⟨((3245, -7540, -5720), (7540,
    -1595, 6380), (-5720, -6380, 5165)), 2, 0, 19,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0297 : BasePool := (.leaf ⟨((-2125, 5620, 8000), (-6700,
    5125, -5380), (-7120, -6500, 2675)), 3, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0298 : BasePool := (.node gPool8p66_pool66Part0296
    gPool8p66_pool66Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0299 : BasePool := (.node gPool8p66_pool66Part0295
    gPool8p66_pool66Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0300 : BasePool := (.node gPool8p66_pool66Part0292
    gPool8p66_pool66Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0301 : BasePool := (.leaf ⟨((1675, -1120, -9800), (-5600,
    8075, -1880), (8120, 5800, 725)),
    3, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0302 : BasePool := (.leaf ⟨((-9925, -620, 1100), (1100,
    -8525, 5120), (620, 5200, 8525)), 3, 0, 22,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0303 : BasePool := (.node gPool8p66_pool66Part0301
    gPool8p66_pool66Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0304 : BasePool := (.leaf ⟨((-7885, -980, -6080), (-2380,
    9595, 1540), (5680, 2660, -7795)), 4, 0,
    1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0305 : BasePool := (.leaf ⟨((8635, 2780, 4220), (580,
    -8845,
    4640), (5020, -3760, -7795)), 4, 0, 5,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0306 : BasePool := (.node gPool8p66_pool66Part0304
    gPool8p66_pool66Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0307 : BasePool := (.node gPool8p66_pool66Part0303
    gPool8p66_pool66Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0308 : BasePool := (.leaf ⟨((7955, 3160, -5180), (760,
    7955,
    6020), (6020, -5180, 6085)), 4,
    0, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0309 : BasePool := (.leaf ⟨((3955, -6160, -6820), (-1760,
    -7795, 6020), (-9020, -1180, -4165)), 4, 0,
    10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0310 : BasePool := (.node gPool8p66_pool66Part0308
    gPool8p66_pool66Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0311 : BasePool := (.leaf ⟨((-8845, 580, -4640), (2780,
    8635, -4220), (3760, -5020, -7795)), 4,
    0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0312 : BasePool := (.leaf ⟨((-7885, -6080, -980), (5680,
    -7795, 2660), (-2380, 1540, 9595)), 4, 0,
    22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0313 : BasePool := (.node gPool8p66_pool66Part0311
    gPool8p66_pool66Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0314 : BasePool := (.node gPool8p66_pool66Part0310
    gPool8p66_pool66Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0315 : BasePool := (.node gPool8p66_pool66Part0307
    gPool8p66_pool66Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0316 : BasePool := (.node gPool8p66_pool66Part0300
    gPool8p66_pool66Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0317 : BasePool := (.node gPool8p66_pool66Part0285
    gPool8p66_pool66Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0318 : BasePool := (.leaf ⟨((8679, -4878, 990), (-522,
    -2871,
    -9570), (4950, 8250, -2745)), 0, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0319 : BasePool := (.leaf ⟨((6777, -2850, -6786), (1014,
    -8775,
    4698), (-7290, -3870, -5655)), 0, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0320 : BasePool := (.node gPool8p66_pool66Part0318
    gPool8p66_pool66Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0321 : BasePool := (.leaf ⟨((2361, -3150, -9198), (-630,
    -9495, 3090), (-9702, -150, -2439)), 0, 3, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0322 : BasePool := (.leaf ⟨((-8679, 522, -4950), (4878,
    2871,
    -8250), (990, -9570, -2745)), 0, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0323 : BasePool := (.node gPool8p66_pool66Part0321
    gPool8p66_pool66Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0324 : BasePool := (.node gPool8p66_pool66Part0320
    gPool8p66_pool66Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0325 : BasePool := (.leaf ⟨((-7335, -6222, -2754),
    (-6630, 5625, 4950), (-1530, 5454, -8247)), 0, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0326 : BasePool := (.leaf ⟨((-5755, 7780, -2540),
    (3620, -365, -9320), (-7340, -6280, -2605)), 4, 0, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0327 : BasePool := (.node gPool8p66_pool66Part0325
    gPool8p66_pool66Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0328 : BasePool := (.leaf ⟨((231, -5742,
    -8190), (-7542, -5481, 3630), (-6570, 6090, -4455)), 0, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0329 : BasePool := (.leaf ⟨((-9369, 2958,
    -1890), (42, 5481, 8370), (3510, 7830, -5145)), 0, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0330 : BasePool := (.node gPool8p66_pool66Part0328
    gPool8p66_pool66Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0331 : BasePool := (.node gPool8p66_pool66Part0327
    gPool8p66_pool66Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0332 : BasePool := (.node gPool8p66_pool66Part0324
    gPool8p66_pool66Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0333 : BasePool := (.leaf ⟨((-6873, -6714, 2790), (2610,
    1305, 9570), (-6786, 7302, 855)), 0, 1, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0334 : BasePool := (.leaf ⟨((-8775, -2850, 3870), (1014,
    6777, 7290), (-4698, 6786, -5655)), 0, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0335 : BasePool := (.node gPool8p66_pool66Part0333
    gPool8p66_pool66Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0336 : BasePool := (.leaf ⟨((9495, 2610, -1770), (3114,
    -6873, 6570), (498, -6786, -7335)), 0, 1, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0337 : BasePool := (.leaf ⟨((8169, 4842, 3150), (5058,
    -8631, 150), (2790, 1470, -9495)), 0, 1, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0338 : BasePool := (.node gPool8p66_pool66Part0336
    gPool8p66_pool66Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0339 : BasePool := (.node gPool8p66_pool66Part0335
    gPool8p66_pool66Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0340 : BasePool := (.leaf ⟨((-8775, 3870, -2850), (-4698,
    -5655, 6786), (1014, 7290, 6777)), 0, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0341 : BasePool := (.leaf ⟨((-4089, 7830, -4698), (2430,
    5895, 7710), (8802, 2010, -4311)), 0, 3, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0342 : BasePool := (.node gPool8p66_pool66Part0340
    gPool8p66_pool66Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0343 : BasePool := (.leaf ⟨((7623, -4770, 4386), (-1386,
    5415, 8298), (-6330, -6930, 3465)), 0, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0344 : BasePool := (.leaf ⟨((3063, -8910, 3366), (3366,
    -2295, -9138), (8910, 3930, 2295)), 0, 3, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0345 : BasePool := (.node gPool8p66_pool66Part0343
    gPool8p66_pool66Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0346 : BasePool := (.node gPool8p66_pool66Part0342
    gPool8p66_pool66Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0347 : BasePool := (.node gPool8p66_pool66Part0339
    gPool8p66_pool66Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0348 : BasePool := (.node gPool8p66_pool66Part0332
    gPool8p66_pool66Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0349 : BasePool := (.leaf ⟨((-8439, -5130, 1602), (2610,
    -1305, 9570), (-4698, 8490, 2439)),
    0, 3, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0350 : BasePool := (.leaf ⟨((9975, 630, -450), (738,
    -9495,
    3066), (-234, -3090, -9513)), 0, 3, 19,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0351 : BasePool := (.node gPool8p66_pool66Part0349
    gPool8p66_pool66Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0352 : BasePool := (.leaf ⟨((6873, -6570, -3114), (-6786,
    -7335, 498), (-2610, 1770, -9495)), 0, 3,
    22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0353 : BasePool := (.leaf ⟨((-7767, -4194, -4710), (90,
    -7545, 6570), (-6306, 5058, 5895)), 0, 4, 12,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0354 : BasePool := (.node gPool8p66_pool66Part0352
    gPool8p66_pool66Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0355 : BasePool := (.node gPool8p66_pool66Part0351
    gPool8p66_pool66Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0356 : BasePool := (.leaf ⟨((-9513, -3066, -450), (3090,
    -9495, -630), (-234, -738, 9975)),
    0, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0357 : BasePool := (.leaf ⟨((-7335, 4194, -5358), (5130,
    -1767, -8406), (-4470, -8910, -855)), 0,
    5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0358 : BasePool := (.node gPool8p66_pool66Part0356
    gPool8p66_pool66Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0359 : BasePool := (.leaf ⟨((2745, -6534, -7062), (-990,
    7113, -6966), (9570, 2610, 1305)),
    0, 5, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0360 : BasePool := (.leaf ⟨((-9495, 738, 3066), (630,
    9975,
    -450), (-3090, -234, -9513)), 0, 6,
    14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0361 : BasePool := (.node gPool8p66_pool66Part0359
    gPool8p66_pool66Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0362 : BasePool := (.node gPool8p66_pool66Part0358
    gPool8p66_pool66Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0363 : BasePool := (.node gPool8p66_pool66Part0355
    gPool8p66_pool66Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0364 : BasePool := (.leaf ⟨((7785, -174, 6282), (1770,
    9657,
    -1926), (-6030,
    2610, 7545)), 0, 6, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0365 : BasePool := (.leaf ⟨((-8845, -4640, -580), (-2960,
    4595, 8380), (-3620, 7580,
    -5435)), 3, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0366 : BasePool := (.node gPool8p66_pool66Part0364
    gPool8p66_pool66Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0367 : BasePool := (.leaf ⟨((-5895, -2010, 7830), (-174,
    -9657, -2610), (8082,
    -1674, 5655)), 0, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0368 : BasePool := (.leaf ⟨((9351, 2418, -2610), (582,
    6201,
    7830), (3510, -7470,
    5655)), 0, 1, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0369 : BasePool := (.node gPool8p66_pool66Part0367
    gPool8p66_pool66Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0370 : BasePool := (.node gPool8p66_pool66Part0366
    gPool8p66_pool66Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0371 : BasePool := (.leaf ⟨((2745, -990, -9570), (-6534,
    7113, -2610),
    (7062, 6966, 1305)), 0, 1, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0372 : BasePool := (.leaf ⟨((5481, -7542, -3630), (-5742,
    -231, -8190), (6090,
    6570, -4455)), 0, 1, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0373 : BasePool := (.node gPool8p66_pool66Part0371
    gPool8p66_pool66Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0374 : BasePool := (.leaf ⟨((9801, -1782, -930), (-18,
    4551,
    -8910), (2010,
    8730, 4455)), 0, 1, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0375 : BasePool := (.leaf ⟨((4455, -6570, 6090), (-5778,
    -7305, -3654), (6846,
    -1890, -7047)), 0, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0376 : BasePool := (.node gPool8p66_pool66Part0374
    gPool8p66_pool66Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0377 : BasePool := (.node gPool8p66_pool66Part0373
    gPool8p66_pool66Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0378 : BasePool := (.node gPool8p66_pool66Part0370
    gPool8p66_pool66Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0379 : BasePool := (.node gPool8p66_pool66Part0363
    gPool8p66_pool66Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0380 : BasePool := (.node gPool8p66_pool66Part0348
    gPool8p66_pool66Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0381 : BasePool := (.node gPool8p66_pool66Part0317
    gPool8p66_pool66Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0382 : BasePool := (.leaf ⟨((3609,
    -9330, 162), (1770, 855, 9810), (-9162, -3510, 1959)), 0, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0383 : BasePool := (.leaf ⟨((-7911, -5790,
    1998), (3930, -2295, 8910), (-4698, 7830, 4089)), 0, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0384 : BasePool := (.node gPool8p66_pool66Part0382
    gPool8p66_pool66Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0385 : BasePool := (.leaf ⟨((9783, -90,
    -2094), (-594, -9705, -2358), (-2010, 2430, -9495)), 0, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0386 : BasePool := (.leaf ⟨((3753, 2010,
    -9054), (-6546, -6345, -4122), (-6570, 7470, -1065)), 0, 3, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0387 : BasePool := (.node gPool8p66_pool66Part0385
    gPool8p66_pool66Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0388 : BasePool := (.node gPool8p66_pool66Part0384
    gPool8p66_pool66Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0389 : BasePool := (.leaf ⟨((3753, -9054, 2010), (-6570,
    -1065, 7470), (-6546, -4122, -6345)), 0, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0390 : BasePool := (.leaf ⟨((-7113, 6534, 2610), (990,
    -2745, 9570), (6966, 7062, 1305)), 0, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0391 : BasePool := (.node gPool8p66_pool66Part0389
    gPool8p66_pool66Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0392 : BasePool := (.leaf ⟨((9783, -2094, -90), (-2010,
    -9495, 2430), (-594, -2358, -9705)), 0, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0393 : BasePool := (.leaf ⟨((3255, -7290, -6030), (-8946,
    -297, -4470), (3078, 6846, -6615)), 0, 4, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0394 : BasePool := (.node gPool8p66_pool66Part0392
    gPool8p66_pool66Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0395 : BasePool := (.node gPool8p66_pool66Part0391
    gPool8p66_pool66Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0396 : BasePool := (.node gPool8p66_pool66Part0388
    gPool8p66_pool66Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0397 : BasePool := (.leaf ⟨((-2985, 9486, 1098), (-8730,
    -3177, 3714), (3870, 150, 9225)), 0, 5, 5,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0398 : BasePool := (.leaf ⟨((-4455, 6090, 6570), (-3630,
    5481, -7542), (-8190, -5742, -231)), 0, 5, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0399 : BasePool := (.node gPool8p66_pool66Part0397
    gPool8p66_pool66Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0400 : BasePool := (.leaf ⟨((3255, -4050, -8550), (-4410,
    -8649, 2418), (-8370, 2982, -4599)), 0, 5, 10,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0401 : BasePool := (.leaf ⟨((8505, 4914, 1902), (3510,
    -7977, 4914), (3930, -3510, -8505)), 0, 5, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0402 : BasePool := (.node gPool8p66_pool66Part0400
    gPool8p66_pool66Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0403 : BasePool := (.node gPool8p66_pool66Part0399
    gPool8p66_pool66Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0404 : BasePool := (.leaf ⟨((9495, 498, 3114), (1770,
    7335,
    -6570), (-2610, 6786, 6873)), 0, 5, 19,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0405 : BasePool := (.leaf ⟨((-6345, 4122, -6546), (7470,
    1065, -6570), (-2010, -9054, -3753)), 0, 6, 3,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0406 : BasePool := (.node gPool8p66_pool66Part0404
    gPool8p66_pool66Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0407 : BasePool := (.leaf ⟨((9975, -18, 774), (630,
    -5625,
    -8250), (450, 8274, -5607)), 0, 6, 16,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0408 : BasePool := (.leaf ⟨((-7785, -5034, 3762), (-3630,
    -1287, -9234), (5130, -8550, -825)), 0, 6, 20,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0409 : BasePool := (.node gPool8p66_pool66Part0407
    gPool8p66_pool66Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0410 : BasePool := (.node gPool8p66_pool66Part0406
    gPool8p66_pool66Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0411 : BasePool := (.node gPool8p66_pool66Part0403
    gPool8p66_pool66Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0412 : BasePool := (.node gPool8p66_pool66Part0396
    gPool8p66_pool66Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0413 : BasePool := (.leaf ⟨((-3753, 6570, 6546), (-9054,
    -1065, -4122),
    (-2010, -7470, 6345)), 0, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0414 : BasePool := (.leaf ⟨((-7335, -4386, 5202), (6630,
    -6327, 4014),
    (1530, 6390, 7545)), 0, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0415 : BasePool := (.node gPool8p66_pool66Part0413
    gPool8p66_pool66Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0416 : BasePool := (.leaf ⟨((7685, 3980, -5020), (4292,
    -9019, -580),
    (-4756, -1708, -8635)), 1, 1, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0417 : BasePool := (.leaf ⟨((-7181, -2108, 6640), (6460,
    1555, 7480),
    (-2608, 9656, 245)), 1, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0418 : BasePool := (.node gPool8p66_pool66Part0416
    gPool8p66_pool66Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0419 : BasePool := (.node gPool8p66_pool66Part0415
    gPool8p66_pool66Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0420 : BasePool := (.leaf ⟨((-4997, 7204, -4820), (6796,
    -197,
    -7340), (-5380, -6940, -4795)), 1, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0421 : BasePool := (.leaf ⟨((3451, -3332, -8780), (-2900,
    -9275,
    2380), (-8932, 1724, -4165)), 1, 1, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0422 : BasePool := (.node gPool8p66_pool66Part0420
    gPool8p66_pool66Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0423 : BasePool := (.leaf ⟨((4717, -8744, 1180), (-7256,
    -3083, 6160), (-5020, -3760, -7795)), 1, 1, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0424 : BasePool := (.leaf ⟨((4045, -8240, -3980), (1168,
    -3851, 9160), (-9076, -4168, -595)), 1, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0425 : BasePool := (.node gPool8p66_pool66Part0423
    gPool8p66_pool66Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0426 : BasePool := (.node gPool8p66_pool66Part0422
    gPool8p66_pool66Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0427 : BasePool := (.node gPool8p66_pool66Part0419
    gPool8p66_pool66Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0428 : BasePool := (.leaf ⟨((-6971,
    2572, 6700), (6940, 4795, 5380), (-1828, 8396, -5125)), 1, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0429 : BasePool := (.leaf ⟨((7085, -1420,
    6920), (52, 9811, 1960), (-7064, -1352, 6955)), 1, 1, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0430 : BasePool := (.node gPool8p66_pool66Part0428
    gPool8p66_pool66Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0431 : BasePool := (.leaf ⟨((3091, -9512,
    -260), (-1400, -725, 9880), (-9412, -3016, -1555)), 1, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0432 : BasePool := (.leaf ⟨((1555, -8060,
    -5720), (-7748, -4589, 4360), (-6136, 3752, -6955)), 1, 1, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0433 : BasePool := (.node gPool8p66_pool66Part0431
    gPool8p66_pool66Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0434 : BasePool := (.node gPool8p66_pool66Part0430
    gPool8p66_pool66Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0435 : BasePool := (.leaf ⟨((-9221, -2828, -2660), (2660,
    -9595, 980), (-2828, 196, 9595)), 1, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0436 : BasePool := (.leaf ⟨((-827, 2764, 9580), (-9764,
    1723, -1340), (-2020, -9460, 2555)), 1, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0437 : BasePool := (.node gPool8p66_pool66Part0435
    gPool8p66_pool66Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0438 : BasePool := (.leaf ⟨((965, 4220, 9020), (-9932,
    -251,
    1180), (724, -9068, 4165)), 1, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0439 : BasePool := (.leaf ⟨((-1165, 8480, 5180), (-9472,
    629, -3160), (-3004, -5272, 7955)), 1, 1, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0440 : BasePool := (.node gPool8p66_pool66Part0438
    gPool8p66_pool66Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0441 : BasePool := (.node gPool8p66_pool66Part0437
    gPool8p66_pool66Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0442 : BasePool := (.node gPool8p66_pool66Part0434
    gPool8p66_pool66Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0443 : BasePool := (.node gPool8p66_pool66Part0427
    gPool8p66_pool66Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0444 : BasePool := (.node gPool8p66_pool66Part0412
    gPool8p66_pool66Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0445 : BasePool := (.leaf ⟨((-9845, 1240, -1280), (1768,
    7699, -6140), (224, -6268,
    -7795)), 1, 1, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0446 : BasePool := (.leaf ⟨((6637, -7484, -200), (316,
    13,
    10000), (-7480, -6640, 245)),
    1, 1, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0447 : BasePool := (.node gPool8p66_pool66Part0445
    gPool8p66_pool66Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0448 : BasePool := (.leaf ⟨((4411, -7652, -4700), (4180,
    -2885, 8620), (-7948, -5764,
    1925)), 1, 1, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0449 : BasePool := (.leaf ⟨((-7853, 1396, 6040), (-6196,
    -1453, -7720), (-200, -9800,
    2005)), 1, 1, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0450 : BasePool := (.node gPool8p66_pool66Part0448
    gPool8p66_pool66Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0451 : BasePool := (.node gPool8p66_pool66Part0447
    gPool8p66_pool66Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0452 : BasePool := (.leaf ⟨((-7853, 6040, 1396), (200,
    -2005, 9800),
    (6196, 7720, 1453)), 1, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0453 : BasePool := (.leaf ⟨((6637, -200, -7484), (7480,
    -245, 6640), (-316,
    -10000, -13)), 1, 2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0454 : BasePool := (.node gPool8p66_pool66Part0452
    gPool8p66_pool66Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0455 : BasePool := (.leaf ⟨((4411, -4700, -7652), (7948,
    -1925, 5764),
    (-4180, -8620, 2885)), 1, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0456 : BasePool := (.leaf ⟨((-827, 9580, 2764), (2020,
    -2555, 9460), (9764,
    1340, -1723)), 1, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0457 : BasePool := (.node gPool8p66_pool66Part0455
    gPool8p66_pool66Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0458 : BasePool := (.node gPool8p66_pool66Part0454
    gPool8p66_pool66Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0459 : BasePool := (.node gPool8p66_pool66Part0451
    gPool8p66_pool66Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0460 : BasePool := (.leaf ⟨((-9221, -2660, -2828), (2828,
    -9595, -196), (-2660, -980, 9595)), 1, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0461 : BasePool := (.leaf ⟨((883, -9920, -956), (-4960,
    395,
    -8680), (8644, 1240, -4883)), 1, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0462 : BasePool := (.node gPool8p66_pool66Part0460
    gPool8p66_pool66Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0463 : BasePool := (.leaf ⟨((1555, -5720, -8060), (6136,
    6955, -3752), (7748, -4360, 4589)), 1, 2, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0464 : BasePool := (.leaf ⟨((-4469, 4000, 8008), (-1408,
    8525,
    -5044), (-8840, -3380, -3245)), 1, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0465 : BasePool := (.node gPool8p66_pool66Part0463
    gPool8p66_pool66Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0466 : BasePool := (.node gPool8p66_pool66Part0462
    gPool8p66_pool66Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0467 : BasePool := (.leaf ⟨((-7181, 6640, -2108),
    (2608, -245, -9656), (-6460, -7480, -1555)), 1, 2, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0468 : BasePool := (.leaf ⟨((-4997, -4820, 7204),
    (5380, 4795, 6940), (-6796, 7340, 197)), 1, 2, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0469 : BasePool := (.node gPool8p66_pool66Part0467
    gPool8p66_pool66Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0470 : BasePool := (.leaf ⟨((5771, -6520, 4928),
    (-6728, -365, 7396), (-4640, -7580, -4595)), 1, 2, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0471 : BasePool := (.leaf ⟨((7685, -5020, 3980),
    (4756, 8635, 1708), (-4292, 580, 9019)), 1, 2, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0472 : BasePool := (.node gPool8p66_pool66Part0470
    gPool8p66_pool66Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0473 : BasePool := (.node gPool8p66_pool66Part0469
    gPool8p66_pool66Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0474 : BasePool := (.node gPool8p66_pool66Part0466
    gPool8p66_pool66Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0475 : BasePool := (.node gPool8p66_pool66Part0459
    gPool8p66_pool66Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0476 : BasePool := (.leaf ⟨((9275, 620, -3700), (164,
    -9925,
    -1252), (-3748, 1100, -9211)), 1, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0477 : BasePool := (.leaf ⟨((-3595, 9320, 560), (-2456,
    -365, -9692), (-9008, -3620, 2419)), 1, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0478 : BasePool := (.node gPool8p66_pool66Part0476
    gPool8p66_pool66Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0479 : BasePool := (.leaf ⟨((-493, -580, -9976), (8260,
    -5645, -80), (-5624, -8240, 757)), 1, 3, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0480 : BasePool := (.leaf ⟨((-4525, 8120, -3700), (-3256,
    -5365, -7792), (-8308, -2320, 5069)), 1, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0481 : BasePool := (.node gPool8p66_pool66Part0479
    gPool8p66_pool66Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0482 : BasePool := (.node gPool8p66_pool66Part0478
    gPool8p66_pool66Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0483 : BasePool := (.leaf ⟨((-1363, 8120, 5684), (-1960,
    -5845, 7880), (9716, -40, 2387)), 1, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0484 : BasePool := (.leaf ⟨((-4165, -1180, 9020), (1844,
    9605, 2108), (-8908, 2540, -3781)), 1, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0485 : BasePool := (.node gPool8p66_pool66Part0483
    gPool8p66_pool66Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0486 : BasePool := (.leaf ⟨((8627, 4880, 1364), (560,
    -3595,
    9320), (5036, -7960, -3373)), 1, 3, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0487 : BasePool := (.leaf ⟨((-3221, 8320, 4528), (-4672,
    2765, -8404), (-8240, -4820, 2995)), 1, 3, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0488 : BasePool := (.node gPool8p66_pool66Part0486
    gPool8p66_pool66Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0489 : BasePool := (.node gPool8p66_pool66Part0485
    gPool8p66_pool66Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0490 : BasePool := (.node gPool8p66_pool66Part0482
    gPool8p66_pool66Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0491 : BasePool := (.leaf ⟨((-9941, -200, -1112), (1112,
    -3475, -9316), (-200, -9380,
    3475)), 1, 3, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0492 : BasePool := (.leaf ⟨((-3221, 4528, 8320), (-8240,
    2995, -4820), (-4672, -8404,
    2765)), 1, 4, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0493 : BasePool := (.node gPool8p66_pool66Part0491
    gPool8p66_pool66Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0494 : BasePool := (.leaf ⟨((-4165, 9020, -1180), (-8908,
    -3781, 2540), (1844,
    2108, 9605)), 1, 4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0495 : BasePool := (.leaf ⟨((-9941, -1112, -200), (-200,
    3475, -9380), (1112, -9316,
    -3475)), 1, 4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0496 : BasePool := (.node gPool8p66_pool66Part0494
    gPool8p66_pool66Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0497 : BasePool := (.node gPool8p66_pool66Part0493
    gPool8p66_pool66Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0498 : BasePool := (.leaf ⟨((-4525, -3700, 8120), (-8308,
    5069, -2320),
    (-3256, -7792, -5365)), 1, 4, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0499 : BasePool := (.leaf ⟨((-493, -9976, -580), (5624,
    -757, 8240),
    (-8260, 80, 5645)), 1, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0500 : BasePool := (.node gPool8p66_pool66Part0498
    gPool8p66_pool66Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0501 : BasePool := (.leaf ⟨((-3595, 560, 9320), (-9008,
    2419, -3620),
    (-2456, -9692, -365)), 1, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0502 : BasePool := (.leaf ⟨((-6443, -4376, 6280), (-6776,
    -557, -7340),
    (3560, -8980, -2605)), 1, 4, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0503 : BasePool := (.node gPool8p66_pool66Part0501
    gPool8p66_pool66Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0504 : BasePool := (.node gPool8p66_pool66Part0500
    gPool8p66_pool66Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0505 : BasePool := (.node gPool8p66_pool66Part0497
    gPool8p66_pool66Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0506 : BasePool := (.node gPool8p66_pool66Part0490
    gPool8p66_pool66Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0507 : BasePool := (.node gPool8p66_pool66Part0475
    gPool8p66_pool66Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0508 : BasePool := (.node gPool8p66_pool66Part0444
    gPool8p66_pool66Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0509 : BasePool := (.node gPool8p66_pool66Part0381
    gPool8p66_pool66Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p66_pool66Part0510 : BasePool := (.node gPool8p66_pool66Part0254
    gPool8p66_pool66Part0509)

/-- Generated certificate root. -/
noncomputable def pool66 : BasePool := gPool8p66_pool66Part0510

theorem pool66_ok : poolValid 23 29 dirs23 dirs29 pool66 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
