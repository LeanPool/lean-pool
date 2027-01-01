/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p34 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool34` for the quad geo pool8p34 case. -/
noncomputable abbrev gPool8p34_pool34Part0000 : BasePool := (.leaf ⟨((395, 8680, 4960), (-1240,
    -4883, 8644), (9920, -956, 883)), 4, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0001 : BasePool := (.leaf ⟨((7675, 6404, 428), (-6380,
    7685,
    -580), (-700, 172, 9979)), 4, 6, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0002 : BasePool := (.node gPool8p34_pool34Part0000
    gPool8p34_pool34Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0003 : BasePool := (.leaf ⟨((-1035, 9936, 552), (-5520,
    -1035,
    8280), (8280, 552, 5589)), 0, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0004 : BasePool := (.leaf ⟨((713, -9890, -1334), (3266,
    1495, -9338),
    (9430, 230, 3335)), 4, 3, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0005 : BasePool := (.node gPool8p34_pool34Part0003
    gPool8p34_pool34Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0006 : BasePool := (.node gPool8p34_pool34Part0002
    gPool8p34_pool34Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0007 : BasePool := (.leaf ⟨((3795, 8280, 4140), (-8280,
    5037,
    -2484), (-4140, -2484, 8763)), 0, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0008 : BasePool := (.leaf ⟨((3255, -6030, -7290), (5310,
    7545,
    -3870), (7830, -2610, 5655)), 0, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0009 : BasePool := (.node gPool8p34_pool34Part0007
    gPool8p34_pool34Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0010 : BasePool := (.leaf ⟨((7015, 4462, 5566), (2530,
    -8855,
    3910), (6670, -1334, -7337)), 1, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0011 : BasePool := (.leaf ⟨((5845, -7880, 1960), (6520,
    3115, -6920),
    (4840, 5320, 6955)), 1, 0, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0012 : BasePool := (.node gPool8p34_pool34Part0010
    gPool8p34_pool34Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0013 : BasePool := (.node gPool8p34_pool34Part0009
    gPool8p34_pool34Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0014 : BasePool := (.node gPool8p34_pool34Part0006
    gPool8p34_pool34Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0015 : BasePool := (.leaf ⟨((-3605, -7280, -5840),
    (-2320, -5365, 8120), (-9040, 4280, 245)), 1, 0, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0016 : BasePool := (.leaf ⟨((-9395, 2540, -2320),
    (2740, 9605, -580), (2080, -1180, -9715)), 4, 0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0017 : BasePool := (.node gPool8p34_pool34Part0015
    gPool8p34_pool34Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0018 : BasePool := (.leaf ⟨((-3605, 7280, 5840),
    (2320, -5365, 8120), (9040, 4280, 245)), 4, 0, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0019 : BasePool := (.leaf ⟨((6009, -5130, -6138), (-7470,
    -6345, -2010), (-2862, 5790, -7641)), 0, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0020 : BasePool := (.node gPool8p34_pool34Part0018
    gPool8p34_pool34Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0021 : BasePool := (.node gPool8p34_pool34Part0017
    gPool8p34_pool34Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0022 : BasePool := (.leaf ⟨((-4281, -2610,
    -8658), (8730, 1305, -4710), (2358, -9570, 1719)), 0, 2, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0023 : BasePool := (.leaf ⟨((-5463, 5250, 6534),
    (8166, 1575, 5562), (1890, 8370, -5145)), 0, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0024 : BasePool := (.node gPool8p34_pool34Part0022
    gPool8p34_pool34Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0025 : BasePool := (.leaf ⟨((-1767, -8910,
    -4194), (8406, 855, -5358), (5130, -4470, 7335)), 0, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0026 : BasePool := (.leaf ⟨((-393, -6030, 7974),
    (1926, 7785, 5982), (-9810, 1770, 855)), 0, 3, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0027 : BasePool := (.node gPool8p34_pool34Part0025
    gPool8p34_pool34Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0028 : BasePool := (.node gPool8p34_pool34Part0024
    gPool8p34_pool34Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0029 : BasePool := (.node gPool8p34_pool34Part0021
    gPool8p34_pool34Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0030 : BasePool := (.node gPool8p34_pool34Part0014
    gPool8p34_pool34Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0031 : BasePool := (.leaf ⟨((-8631, 1470, -4842), (-150,
    9495, 3150), (5058, 2790, -8169)), 0, 3, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0032 : BasePool := (.leaf ⟨((-6345, 2010, -7470), (5790,
    7641, -2862), (5130, -6138, -6009)), 0, 5, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0033 : BasePool := (.node gPool8p34_pool34Part0031
    gPool8p34_pool34Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0034 : BasePool := (.leaf ⟨((-2165, 8680, 4480), (-8792,
    -3731, 2980), (4256, -3292, 8435)), 1, 1, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0035 : BasePool := (.leaf ⟨((-3205, -3940, -8620),
    (-2092,
    -8581, 4700), (-9244, 3308, 1925)), 1, 1, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0036 : BasePool := (.node gPool8p34_pool34Part0034
    gPool8p34_pool34Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0037 : BasePool := (.node gPool8p34_pool34Part0033
    gPool8p34_pool34Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0038 : BasePool := (.leaf ⟨((1211, 8348, -5380), (1900,
    5125, 8380), (9748, -2036, -965)), 1, 1, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0039 : BasePool := (.leaf ⟨((1709, 5300, 8312), (-3212,
    8275, -4616), (-9320, -1880, 3115)), 1, 2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0040 : BasePool := (.node gPool8p34_pool34Part0038
    gPool8p34_pool34Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0041 : BasePool := (.leaf ⟨((-8315, -2780, -4820),
    (-4364,
    8635, 2548), (3452, 4220, -8389)), 1, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0042 : BasePool := (.leaf ⟨((-8429, 5380, 328), (-5372,
    -8435, 304), (440, 80, 9995)), 1, 2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0043 : BasePool := (.node gPool8p34_pool34Part0041
    gPool8p34_pool34Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0044 : BasePool := (.node gPool8p34_pool34Part0040
    gPool8p34_pool34Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0045 : BasePool := (.node gPool8p34_pool34Part0037
    gPool8p34_pool34Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0046 : BasePool := (.leaf ⟨((-5491, -7312, -4060), (7120,
    -6635, 2320), (-4388, -1616, 8845)), 1,
    4, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0047 : BasePool := (.leaf ⟨((4595, -8260, -3280), (-5188,
    -5491, 6560), (-7216, -1312, -6805)), 1, 4,
    10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0048 : BasePool := (.node gPool8p34_pool34Part0046
    gPool8p34_pool34Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0049 : BasePool := (.leaf ⟨((5755, 8044, -1508), (-7780,
    4805, -4060), (-2540, 3508, 9019)), 1,
    5, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0050 : BasePool := (.leaf ⟨((9355, -3080, -1760), (440,
    5933, -8044), (3520, 7444, 5683)), 1, 6, 8,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0051 : BasePool := (.node gPool8p34_pool34Part0049
    gPool8p34_pool34Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0052 : BasePool := (.node gPool8p34_pool34Part0048
    gPool8p34_pool34Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0053 : BasePool := (.leaf ⟨((-979, -6572, 7480), (-7340,
    5555, 3920), (-6728, -5104, -5365)),
    4, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0054 : BasePool := (.leaf ⟨((-6131, -7708, 1760), (-7780,
    5485, -3080), (1408, -3256, -9355)), 4,
    1, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0055 : BasePool := (.node gPool8p34_pool34Part0053
    gPool8p34_pool34Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0056 : BasePool := (.leaf ⟨((-8429, -5380, -328), (5372,
    -8435, 304), (-440, 80, 9995)), 4, 3,
    11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0057 : BasePool := (.leaf ⟨((1285, 7028, 7004), (4220,
    -6779, 6028), (8980, 2180, -3835)), 4, 5, 9,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0058 : BasePool := (.node gPool8p34_pool34Part0056
    gPool8p34_pool34Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0059 : BasePool := (.node gPool8p34_pool34Part0055
    gPool8p34_pool34Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0060 : BasePool := (.node gPool8p34_pool34Part0052
    gPool8p34_pool34Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0061 : BasePool := (.node gPool8p34_pool34Part0045
    gPool8p34_pool34Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0062 : BasePool := (.node gPool8p34_pool34Part0030
    gPool8p34_pool34Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0063 : BasePool := (.leaf ⟨((5485, -5284, 6488), (-7780,
    -365,
    6280), (-3080, -8488, -4309)), 4, 5, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0064 : BasePool := (.leaf ⟨((-5645, 8240, -580), (80,
    757,
    9976),
    (8260, 5624, -493)), 4, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0065 : BasePool := (.node gPool8p34_pool34Part0063
    gPool8p34_pool34Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0066 : BasePool := (.leaf ⟨((4595, -8576, 2332), (8480,
    3445, -4040),
    (2660, 3832, 8851)), 4, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0067 : BasePool := (.leaf ⟨((1305, -9570, -2610), (2610,
    2871, -9222), (9570,
    522, 2871)), 0, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0068 : BasePool := (.node gPool8p34_pool34Part0066
    gPool8p34_pool34Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0069 : BasePool := (.node gPool8p34_pool34Part0065
    gPool8p34_pool34Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0070 : BasePool := (.leaf ⟨((-6003, -8004, 0), (5796,
    -4347,
    6900),
    (-5520, 4140, 7245)), 0, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0071 : BasePool := (.leaf ⟨((8845, 4640, -580), (2320,
    -3277, 9164), (4060,
    -8236, -3973)), 4, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0072 : BasePool := (.node gPool8p34_pool34Part0070
    gPool8p34_pool34Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0073 : BasePool := (.leaf ⟨((-3335, 7682, 5474), (-6670,
    2185, -7130),
    (-6670, -6026, 4393)), 4, 6, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0074 : BasePool := (.leaf ⟨((1495, 9338, 3266), (-230,
    3335,
    -9430), (-9890,
    1334, 713)), 4, 6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0075 : BasePool := (.node gPool8p34_pool34Part0073
    gPool8p34_pool34Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0076 : BasePool := (.node gPool8p34_pool34Part0072
    gPool8p34_pool34Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0077 : BasePool := (.node gPool8p34_pool34Part0069
    gPool8p34_pool34Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0078 : BasePool := (.leaf ⟨((-5543, -7774, 2990), (2990,
    1495,
    9430), (-7774, 6118, 1495)), 4, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0079 : BasePool := (.leaf ⟨((1363, -8120, -5684), (-8120,
    -4205, 4060),
    (-5684, 4060, -7163)), 1, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0080 : BasePool := (.node gPool8p34_pool34Part0078
    gPool8p34_pool34Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0081 : BasePool := (.leaf ⟨((2185, -9430, -2530), (9706,
    1817,
    1610), (-1058, -2806, 9545)), 4, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0082 : BasePool := (.leaf ⟨((7015, -4094, 5842), (2530,
    -6233, -7406),
    (6670, 6670, -3335)), 1, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0083 : BasePool := (.node gPool8p34_pool34Part0081
    gPool8p34_pool34Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0084 : BasePool := (.node gPool8p34_pool34Part0080
    gPool8p34_pool34Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0085 : BasePool := (.leaf ⟨((8845, 4060, 2320), (-4292,
    9019,
    580), (-1856, -1508, 9715)), 1, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0086 : BasePool := (.leaf ⟨((-3703, -4646, 8050), (-1610,
    8855, 4370),
    (-9154, 322, -4025)), 4, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0087 : BasePool := (.node gPool8p34_pool34Part0085
    gPool8p34_pool34Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0088 : BasePool := (.leaf ⟨((3795, -8280, -4140), (8280,
    5037,
    -2484), (4140, -2484, 8763)), 0, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0089 : BasePool := (.leaf ⟨((-2295, -8490, 4770), (7830,
    1305, 6090),
    (-5790, 5130, 6345)), 0, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0090 : BasePool := (.node gPool8p34_pool34Part0088
    gPool8p34_pool34Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0091 : BasePool := (.node gPool8p34_pool34Part0087
    gPool8p34_pool34Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0092 : BasePool := (.node gPool8p34_pool34Part0084
    gPool8p34_pool34Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0093 : BasePool := (.node gPool8p34_pool34Part0077
    gPool8p34_pool34Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0094 : BasePool := (.leaf ⟨((-5543, 7774,
    -2990), (-2990, 1495, 9430), (7774, 6118, 1495)), 1, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0095 : BasePool := (.leaf ⟨((6647, 2990, 6854),
    (2254, -9545, 1978), (7130, 230, -7015)), 1, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0096 : BasePool := (.node gPool8p34_pool34Part0094
    gPool8p34_pool34Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0097 : BasePool := (.leaf ⟨((245, -6640, -7480),
    (6160, 5995, -5120), (7880, -4480, 4235)), 1, 0, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0098 : BasePool := (.leaf ⟨((955, 9940, -620), (6860,
    -205, 7280), (7220, -1120, -6835)), 1, 0, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0099 : BasePool := (.node gPool8p34_pool34Part0097
    gPool8p34_pool34Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0100 : BasePool := (.node gPool8p34_pool34Part0096
    gPool8p34_pool34Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0101 : BasePool := (.leaf ⟨((-3255, 8550,
    4050), (8550, 825, 5130), (4050, 5130, -7575)), 0, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0102 : BasePool := (.leaf ⟨((4045, 8980, -1760),
    (-1420, -1285, -9820), (-9040, 4220, 755)), 1, 0, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0103 : BasePool := (.node gPool8p34_pool34Part0101
    gPool8p34_pool34Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0104 : BasePool := (.leaf ⟨((-8005, -2660,
    5380), (4060, 4205, 8120), (-4420, 8680, -2285)), 4, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0105 : BasePool := (.leaf ⟨((-5755, -3620,
    -7340), (-7780, -365, 6280), (-2540, 9320, -2605)), 4, 0, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0106 : BasePool := (.node gPool8p34_pool34Part0104
    gPool8p34_pool34Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0107 : BasePool := (.node gPool8p34_pool34Part0103
    gPool8p34_pool34Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0108 : BasePool := (.node gPool8p34_pool34Part0100
    gPool8p34_pool34Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0109 : BasePool := (.leaf ⟨((5075, -7880, -3500), (-5800,
    -6125, 5380), (-6380, -700, -7675)), 4, 0, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0110 : BasePool := (.leaf ⟨((-5965, -4880, -6380),
    (-3520,
    -5555, 7540), (-7220, 6740, 1595)), 4, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0111 : BasePool := (.node gPool8p34_pool34Part0109
    gPool8p34_pool34Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0112 : BasePool := (.leaf ⟨((245, 9800, 2000), (200,
    -2005,
    9800), (10000, -200, -245)), 1, 0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0113 : BasePool := (.leaf ⟨((2995, 8800, 3700), (6800,
    755,
    -7300), (-6700, 4700, -5755)), 1, 0, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0114 : BasePool := (.node gPool8p34_pool34Part0112
    gPool8p34_pool34Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0115 : BasePool := (.node gPool8p34_pool34Part0111
    gPool8p34_pool34Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0116 : BasePool := (.leaf ⟨((-5845, -3160, -7480), (40,
    9205, -3920), (8120, -2320, -5365)), 1, 0,
    24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0117 : BasePool := (.leaf ⟨((-9395, -2320, 2540), (2080,
    -9715, -1180), (2740, -580, 9605)), 4, 0, 6,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0118 : BasePool := (.node gPool8p34_pool34Part0116
    gPool8p34_pool34Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0119 : BasePool := (.leaf ⟨((-245, -9040, 4280), (-5840,
    3605, 7280), (-8120, -2320, -5365)), 4, 0,
    17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0120 : BasePool := (.leaf ⟨((4595, -7580, -4640), (-8380,
    -5435, 580), (-2960, 3620, -8845)), 4, 0, 22,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0121 : BasePool := (.node gPool8p34_pool34Part0119
    gPool8p34_pool34Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0122 : BasePool := (.node gPool8p34_pool34Part0118
    gPool8p34_pool34Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0123 : BasePool := (.node gPool8p34_pool34Part0115
    gPool8p34_pool34Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0124 : BasePool := (.node gPool8p34_pool34Part0108
    gPool8p34_pool34Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0125 : BasePool := (.node gPool8p34_pool34Part0093
    gPool8p34_pool34Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0126 : BasePool := (.node gPool8p34_pool34Part0062
    gPool8p34_pool34Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0127 : BasePool := (.leaf ⟨((245, 6640, 7480), (-6160,
    5995,
    -5120), (-7880, -4480, 4235)), 4, 0, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0128 : BasePool := (.leaf ⟨((5895, 3090, 7470), (-2430,
    9495,
    -2010), (-7710, -630, 6345)), 0, 0, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0129 : BasePool := (.node gPool8p34_pool34Part0127
    gPool8p34_pool34Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0130 : BasePool := (.leaf ⟨((-5415, 6930, 4770), (-3870,
    2985, -8730), (-7470, -6570, 1065)), 0, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0131 : BasePool := (.leaf ⟨((2995, -8800, -3700), (-6800,
    755, -7300), (6700, 4700, -5755)), 4, 0, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0132 : BasePool := (.node gPool8p34_pool34Part0130
    gPool8p34_pool34Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0133 : BasePool := (.node gPool8p34_pool34Part0129
    gPool8p34_pool34Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0134 : BasePool := (.leaf ⟨((-595, -4760,
    -8780), (-9160, -3245, 2380), (-3980, 8180, -4165)), 4, 0, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0135 : BasePool := (.leaf ⟨((-2199, -6282,
    7470), (-7218, 6201, 3090), (-6570, -4710, -5895)), 0, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0136 : BasePool := (.node gPool8p34_pool34Part0134
    gPool8p34_pool34Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0137 : BasePool := (.leaf ⟨((-1431,
    -5310, -8358), (-9450, 3255, -450), (2958, 7830, -5481)), 0, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0138 : BasePool := (.leaf ⟨((4281, 8730,
    2358), (-2610, -1305, 9570), (8658, -4710, 1719)), 0, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0139 : BasePool := (.node gPool8p34_pool34Part0137
    gPool8p34_pool34Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0140 : BasePool := (.node gPool8p34_pool34Part0136
    gPool8p34_pool34Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0141 : BasePool := (.node gPool8p34_pool34Part0133
    gPool8p34_pool34Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0142 : BasePool := (.leaf ⟨((7047, -6090, -3654), (-6846,
    -4455, -5778), (1890, 6570, -7305)), 0, 2, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0143 : BasePool := (.leaf ⟨((-3465, -9270, 1470), (-9342,
    3255, -1494), (906, -1890, -9783)), 0, 3, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0144 : BasePool := (.node gPool8p34_pool34Part0142
    gPool8p34_pool34Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0145 : BasePool := (.leaf ⟨((2727, 3870, 8814), (9414,
    -2985, -1602), (2010, 8730, -4455)), 0, 3, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0146 : BasePool := (.leaf ⟨((4599, -2982, 8370), (-2418,
    8649, 4410), (-8550, -4050, 3255)), 0, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0147 : BasePool := (.node gPool8p34_pool34Part0145
    gPool8p34_pool34Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0148 : BasePool := (.node gPool8p34_pool34Part0144
    gPool8p34_pool34Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0149 : BasePool := (.leaf ⟨((585, -6630, 7470), (-8814,
    3177, 3510), (-4698, -6786, -5655)), 0, 4,
    11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0150 : BasePool := (.leaf ⟨((-8775, 4698, 1014), (3870,
    5655, 7290), (2850, 6786, -6777)), 0, 5, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0151 : BasePool := (.node gPool8p34_pool34Part0149
    gPool8p34_pool34Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0152 : BasePool := (.leaf ⟨((5415, 3654, -7578), (-6930,
    7047, -1554), (4770, 6090, 6345)), 0, 5, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0153 : BasePool := (.leaf ⟨((-5895, -7830, 2010), (-2430,
    4089, 8802), (-7710, 4698, -4311)), 0, 5, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0154 : BasePool := (.node gPool8p34_pool34Part0152
    gPool8p34_pool34Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0155 : BasePool := (.node gPool8p34_pool34Part0151
    gPool8p34_pool34Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0156 : BasePool := (.node gPool8p34_pool34Part0148
    gPool8p34_pool34Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0157 : BasePool := (.node gPool8p34_pool34Part0141
    gPool8p34_pool34Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0158 : BasePool := (.leaf ⟨((-1305, 9918, -174), (5130,
    825,
    8550), (8490, 1026,
    -5193)), 0, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0159 : BasePool := (.leaf ⟨((-9705, -594, -2358), (-90,
    9783, -2094), (2430, -2010,
    -9495)), 0, 6, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0160 : BasePool := (.node gPool8p34_pool34Part0158
    gPool8p34_pool34Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0161 : BasePool := (.leaf ⟨((-7335, -5202, 4386), (1530,
    -7545, -6390), (6630,
    -4014, 6327)), 0, 6, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0162 : BasePool := (.leaf ⟨((-5365, 8120, -2320), (-4280,
    -245, 9040), (7280, 5840,
    3605)), 1, 0, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0163 : BasePool := (.node gPool8p34_pool34Part0161
    gPool8p34_pool34Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0164 : BasePool := (.node gPool8p34_pool34Part0160
    gPool8p34_pool34Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0165 : BasePool := (.leaf ⟨((-5365, -8120, 2320), (4280,
    -245, 9040),
    (-7280, 5840, 3605)), 4, 0, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0166 : BasePool := (.leaf ⟨((4455, 8190, -3630), (7686,
    -5577, -3150),
    (-4602, -1386, -8775)), 0, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0167 : BasePool := (.node gPool8p34_pool34Part0165
    gPool8p34_pool34Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0168 : BasePool := (.leaf ⟨((1929, -8478, -4950), (-4122,
    3879,
    -8250), (8910, 3630, -2745)), 0, 1, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0169 : BasePool := (.leaf ⟨((-8649, -2982, -4050),
    (-2418,
    -4599,
    8550), (-4410, 8370, 3255)), 0, 1, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0170 : BasePool := (.node gPool8p34_pool34Part0168
    gPool8p34_pool34Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0171 : BasePool := (.node gPool8p34_pool34Part0167
    gPool8p34_pool34Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0172 : BasePool := (.node gPool8p34_pool34Part0164
    gPool8p34_pool34Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0173 : BasePool := (.leaf ⟨((-7545, 6390,
    1530), (4014, 6327, -6630), (-5202, -4386, -7335)), 0, 1, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0174 : BasePool := (.leaf ⟨((2439, 7602,
    -6030), (-2202, 6489, 7290), (9450, -450, 3255)), 0, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0175 : BasePool := (.node gPool8p34_pool34Part0173
    gPool8p34_pool34Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0176 : BasePool := (.leaf ⟨((1575,
    -9870, 450), (-9222, -1305, 3654), (-3546, -990, -9303)), 0, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0177 : BasePool := (.leaf ⟨((1929, -9810,
    -378), (-7830, -1305, -6090), (5922, 1470, -7929)), 0, 2, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0178 : BasePool := (.node gPool8p34_pool34Part0176
    gPool8p34_pool34Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0179 : BasePool := (.node gPool8p34_pool34Part0175
    gPool8p34_pool34Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0180 : BasePool := (.leaf ⟨((8775, 3870, -2850), (342,
    5415,
    8406), (4794, -7470, 4617)), 0, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0181 : BasePool := (.leaf ⟨((-393,
    6030, -7974), (-1926, 7785, 5982), (9810, 1770, 855)), 0, 2, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0182 : BasePool := (.node gPool8p34_pool34Part0180
    gPool8p34_pool34Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0183 : BasePool := (.leaf ⟨((-5193,
    8550, -174), (-1026, -825, -9918), (-8490, -5130, 1305)), 0, 2, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0184 : BasePool := (.leaf ⟨((7545, -6570,
    -90), (5058, 5895, -6306), (4194, 4710, 7767)), 0, 2, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0185 : BasePool := (.node gPool8p34_pool34Part0183
    gPool8p34_pool34Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0186 : BasePool := (.node gPool8p34_pool34Part0182
    gPool8p34_pool34Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0187 : BasePool := (.node gPool8p34_pool34Part0179
    gPool8p34_pool34Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0188 : BasePool := (.node gPool8p34_pool34Part0172
    gPool8p34_pool34Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0189 : BasePool := (.node gPool8p34_pool34Part0157
    gPool8p34_pool34Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0190 : BasePool := (.leaf ⟨((8505, 4470, -2790), (1038,
    -6615, -7434), (-5166, 6030, -6087)), 0, 3,
    2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0191 : BasePool := (.leaf ⟨((8439, 2610, 4698), (-1350,
    9495, -2850), (-5202, 1770, 8361)), 0, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0192 : BasePool := (.node gPool8p34_pool34Part0190
    gPool8p34_pool34Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0193 : BasePool := (.leaf ⟨((-7767, 4710, -4194), (6306,
    5895, -5058), (90, -6570, -7545)), 0, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0194 : BasePool := (.leaf ⟨((7545, 6570, 90), (-5058,
    5895,
    -6306), (-4194, 4710, 7767)), 0, 3, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0195 : BasePool := (.node gPool8p34_pool34Part0193
    gPool8p34_pool34Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0196 : BasePool := (.node gPool8p34_pool34Part0192
    gPool8p34_pool34Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0197 : BasePool := (.leaf ⟨((-2871, -9222, 2610), (-6978,
    3879, 6030), (-6570, -90, -7545)), 0, 4, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0198 : BasePool := (.leaf ⟨((-3879, 4122, 8250), (8478,
    -1929, 4950), (3630, 8910, -2745)), 0, 4, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0199 : BasePool := (.node gPool8p34_pool34Part0197
    gPool8p34_pool34Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0200 : BasePool := (.leaf ⟨((4455, -6090, -6570), (-6846,
    -7047, 1890), (-5778, 3654, -7305)), 0, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0201 : BasePool := (.leaf ⟨((7641, -6138, -2010), (-2862,
    -6009, 7470), (-5790, -5130, -6345)), 0, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0202 : BasePool := (.node gPool8p34_pool34Part0200
    gPool8p34_pool34Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0203 : BasePool := (.node gPool8p34_pool34Part0199
    gPool8p34_pool34Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0204 : BasePool := (.node gPool8p34_pool34Part0196
    gPool8p34_pool34Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0205 : BasePool := (.leaf ⟨((-3879, -6978, -6030),
    (-9222,
    2871, 2610), (-90, 6570, -7545)),
    0, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0206 : BasePool := (.leaf ⟨((-1305, -3654, -9222),
    (-9810,
    -903, 1746), (-1470, 9270, -3465)), 0,
    5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0207 : BasePool := (.node gPool8p34_pool34Part0205
    gPool8p34_pool34Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0208 : BasePool := (.leaf ⟨((5895, 7710, 2430), (-2010,
    4311, -8802), (-7830, 4698, 4089)), 0,
    5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0209 : BasePool := (.leaf ⟨((1575, 7626, -6282), (-5250,
    -4743, -7074), (-8370, 4410, 3255)), 0, 5,
    17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0210 : BasePool := (.node gPool8p34_pool34Part0208
    gPool8p34_pool34Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0211 : BasePool := (.node gPool8p34_pool34Part0207
    gPool8p34_pool34Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0212 : BasePool := (.leaf ⟨((2745, -8250, -4950), (-3630,
    3879, -8478), (8910, 4122,
    -1929)), 0, 5, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0213 : BasePool := (.leaf ⟨((-5655, -6786, 4698), (3510,
    3177, 8814), (-7470, 6630,
    585)), 0, 6, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0214 : BasePool := (.node gPool8p34_pool34Part0212
    gPool8p34_pool34Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0215 : BasePool := (.leaf ⟨((8505, 1038, 5166), (-4470,
    6615, 6030), (-2790, -7434,
    6087)), 0, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0216 : BasePool := (.leaf ⟨((5145, 4158, 7506), (7830,
    1305,
    -6090), (-3510, 9006,
    -2583)), 0, 6, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0217 : BasePool := (.node gPool8p34_pool34Part0215
    gPool8p34_pool34Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0218 : BasePool := (.node gPool8p34_pool34Part0214
    gPool8p34_pool34Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0219 : BasePool := (.node gPool8p34_pool34Part0211
    gPool8p34_pool34Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0220 : BasePool := (.node gPool8p34_pool34Part0204
    gPool8p34_pool34Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0221 : BasePool := (.leaf ⟨((-7545, 5202, 4014), (1530,
    7335, -6630), (-6390, -4386, -6327)), 0, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0222 : BasePool := (.leaf ⟨((5145, -4158, -7506), (-7830,
    1305, -6090), (3510, 9006, -2583)), 0, 6, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0223 : BasePool := (.node gPool8p34_pool34Part0221
    gPool8p34_pool34Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0224 : BasePool := (.leaf ⟨((6283, -6656, -4040),
    (-4256, -7283, 5380), (-6520, -1660, -7405)), 1, 1, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0225 : BasePool := (.leaf ⟨((5683, 7444, 3520),
    (8044, -5933, -440), (1760, 3080, -9355)), 1, 1, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0226 : BasePool := (.node gPool8p34_pool34Part0224
    gPool8p34_pool34Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0227 : BasePool := (.node gPool8p34_pool34Part0223
    gPool8p34_pool34Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0228 : BasePool := (.leaf ⟨((5261,
    2048, -8260), (-3520, 9365, 80), (7748, 2864, 5645)), 1, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0229 : BasePool := (.leaf ⟨((-3667, 6644,
    -6520), (-8756, -83, 4840), (3160, 7480, 5845)), 1, 1, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0230 : BasePool := (.node gPool8p34_pool34Part0228
    gPool8p34_pool34Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0231 : BasePool := (.leaf ⟨((-4205,
    -8120, 4060), (7336, -5675, -3752), (5348, 1400, 8339)), 1, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0232 : BasePool := (.leaf ⟨((-3947, -6080,
    -6896), (-1280, 7795, -6140), (9104, -1540, -3853)), 1, 2, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0233 : BasePool := (.node gPool8p34_pool34Part0231
    gPool8p34_pool34Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0234 : BasePool := (.node gPool8p34_pool34Part0230
    gPool8p34_pool34Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0235 : BasePool := (.node gPool8p34_pool34Part0227
    gPool8p34_pool34Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0236 : BasePool := (.leaf ⟨((2797, 9220, -2696), (9020,
    -1555, 4040), (3304, -3560, -8747)), 1, 3, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0237 : BasePool := (.leaf ⟨((-811, 8600, 5048), (2552,
    5075,
    -8236), (-9640, 620, -2605)), 1, 3, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0238 : BasePool := (.node gPool8p34_pool34Part0236
    gPool8p34_pool34Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0239 : BasePool := (.leaf ⟨((8315, 4820, 2780), (5156,
    -4795, -7108), (-2092, 7340, -6469)), 1, 3, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0240 : BasePool := (.leaf ⟨((7955, -6040, -580), (-5992,
    -7669, -2320), (956, 2192, -9715)), 1, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0241 : BasePool := (.node gPool8p34_pool34Part0239
    gPool8p34_pool34Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0242 : BasePool := (.node gPool8p34_pool34Part0238
    gPool8p34_pool34Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0243 : BasePool := (.leaf ⟨((7469, -5992, 2900), (1400,
    5675, 8120), (-6508, -5656, 5075)), 1, 4, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0244 : BasePool := (.leaf ⟨((-1925, 7948, 5764), (-4700,
    4411, -7652), (-8620, -4180, 2885)), 1, 5, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0245 : BasePool := (.node gPool8p34_pool34Part0243
    gPool8p34_pool34Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0246 : BasePool := (.leaf ⟨((5555, 8144, -1708), (-4880,
    1525, -8600), (-6740, 5608, 4819)), 1, 5, 11,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0247 : BasePool := (.leaf ⟨((1285, -7028, -7004), (-4220,
    -6779, 6028), (-8980, 2180, -3835)), 1, 5, 12,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0248 : BasePool := (.node gPool8p34_pool34Part0246
    gPool8p34_pool34Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0249 : BasePool := (.node gPool8p34_pool34Part0245
    gPool8p34_pool34Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0250 : BasePool := (.node gPool8p34_pool34Part0242
    gPool8p34_pool34Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0251 : BasePool := (.node gPool8p34_pool34Part0235
    gPool8p34_pool34Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0252 : BasePool := (.node gPool8p34_pool34Part0220
    gPool8p34_pool34Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0253 : BasePool := (.node gPool8p34_pool34Part0189
    gPool8p34_pool34Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0254 : BasePool := (.node gPool8p34_pool34Part0126
    gPool8p34_pool34Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0255 : BasePool := (.leaf ⟨((7795, 1540, -6080),
    (6140, -3853, 6896), (-1280, -9104, -3947)), 1, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0256 : BasePool := (.leaf ⟨((5485, 5284, -6488),
    (7780, -365, 6280), (3080, -8488, -4309)), 1, 5, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0257 : BasePool := (.node gPool8p34_pool34Part0255
    gPool8p34_pool34Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0258 : BasePool := (.leaf ⟨((955, 9820, 1660),
    (-620, 1723, -9836), (-9940, 836, 773)), 1, 5, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0259 : BasePool := (.leaf ⟨((-245, 10000, -200), (6640,
    13, -7484), (-7480, -316, -6637)), 1, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0260 : BasePool := (.node gPool8p34_pool34Part0258
    gPool8p34_pool34Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0261 : BasePool := (.node gPool8p34_pool34Part0257
    gPool8p34_pool34Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0262 : BasePool := (.leaf ⟨((-9275, 2716,
    -2588), (-2380, -9595, -1540), (-2900, -812, 9541)), 1, 6, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0263 : BasePool := (.leaf ⟨((-685, 7052,
    7064), (-8180, 3661, -4448), (-5720, -6080, 5515)), 1, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0264 : BasePool := (.node gPool8p34_pool34Part0262
    gPool8p34_pool34Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0265 : BasePool := (.leaf ⟨((-3445,
    4040, 8480), (-7160, 4717, -5156), (-6080, -7844, 1267)), 1, 6, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0266 : BasePool := (.leaf ⟨((9605, 2740,
    580), (2468, -7301, -6380), (-1324, 6268, -7685)), 4, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0267 : BasePool := (.node gPool8p34_pool34Part0265
    gPool8p34_pool34Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0268 : BasePool := (.node gPool8p34_pool34Part0264
    gPool8p34_pool34Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0269 : BasePool := (.node gPool8p34_pool34Part0261
    gPool8p34_pool34Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0270 : BasePool := (.leaf ⟨((2539, -8848, 3920), (3920,
    -2765, -8780), (8848, 3764, 2765)), 4, 1, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0271 : BasePool := (.leaf ⟨((-5771, 8072, 1280), (8120,
    5485, 2020), (928, 2204, -9715)), 4, 1, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0272 : BasePool := (.node gPool8p34_pool34Part0270
    gPool8p34_pool34Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0273 : BasePool := (.leaf ⟨((-9019, -4292, 580), (-3980,
    7685, -5020), (1708, -4756, -8635)), 4, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0274 : BasePool := (.leaf ⟨((6443, -6776, -3560), (4376,
    -557, 8980), (-6280, -7340, 2605)), 4, 1, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0275 : BasePool := (.node gPool8p34_pool34Part0273
    gPool8p34_pool34Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0276 : BasePool := (.node gPool8p34_pool34Part0272
    gPool8p34_pool34Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0277 : BasePool := (.leaf ⟨((5075, -8120, -2900), (5656,
    5675, -5992), (6508, 1400, 7469)), 4, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0278 : BasePool := (.leaf ⟨((5491, -7120, 4388), (-7312,
    -6635, -1616), (4060, -2320, -8845)), 4, 2, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0279 : BasePool := (.node gPool8p34_pool34Part0277
    gPool8p34_pool34Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0280 : BasePool := (.leaf ⟨((-1141, -9440, 3112), (-1088,
    -2995, -9484), (9880, -1420, -685)), 4, 2, 11,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0281 : BasePool := (.leaf ⟨((-3973, 580, -9164), (-8620,
    3205, 3940), (3164, 9460, -773)), 4, 2, 17,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0282 : BasePool := (.node gPool8p34_pool34Part0280
    gPool8p34_pool34Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0283 : BasePool := (.node gPool8p34_pool34Part0279
    gPool8p34_pool34Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0284 : BasePool := (.node gPool8p34_pool34Part0276
    gPool8p34_pool34Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0285 : BasePool := (.node gPool8p34_pool34Part0269
    gPool8p34_pool34Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0286 : BasePool := (.leaf ⟨((8557, 2780, 4376), (4060,
    -8845, -2320), (3224,
    3760, -8693)), 4, 2, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0287 : BasePool := (.leaf ⟨((-6773, -2080, 7064), (640,
    9395, 3380), (-7336, 2740,
    -6227)), 4, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0288 : BasePool := (.node gPool8p34_pool34Part0286
    gPool8p34_pool34Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0289 : BasePool := (.leaf ⟨((-6635, -2320, -7120),
    (-1616,
    -8845, 4388), (-7312,
    4060, 5491)), 4, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0290 : BasePool := (.leaf ⟨((-4805, -2020, 8540), (7916,
    3205, 5212), (-3788, 9260,
    59)), 4, 3, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0291 : BasePool := (.node gPool8p34_pool34Part0289
    gPool8p34_pool34Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0292 : BasePool := (.node gPool8p34_pool34Part0288
    gPool8p34_pool34Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0293 : BasePool := (.leaf ⟨((-8909, -4480, 812), (-2912,
    4235, -8584), (3500,
    -7880, -5075)), 4, 3, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0294 : BasePool := (.leaf ⟨((-2765, -8320, 4820), (9376,
    -3445, -568), (2132, 4360,
    8749)), 4, 3, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0295 : BasePool := (.node gPool8p34_pool34Part0293
    gPool8p34_pool34Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0296 : BasePool := (.leaf ⟨((5515, -8320, 680), (8224,
    5555,
    1268), (-1432, -140,
    9901)), 4, 3, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0297 : BasePool := (.leaf ⟨((-6835, -7280, -620), (-5104,
    5365, -6728), (5228, -4280,
    -7379)), 4, 3, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0298 : BasePool := (.node gPool8p34_pool34Part0296
    gPool8p34_pool34Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0299 : BasePool := (.node gPool8p34_pool34Part0295
    gPool8p34_pool34Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0300 : BasePool := (.node gPool8p34_pool34Part0292
    gPool8p34_pool34Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0301 : BasePool := (.leaf ⟨((-2797, 4696, 8380), (-4904,
    -8203,
    2960), (8260, -3280, 4595)), 4, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0302 : BasePool := (.leaf ⟨((1805, -9440, -2780), (-9248,
    -661,
    -3760), (3364, 3248, -8845)), 4, 4, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0303 : BasePool := (.node gPool8p34_pool34Part0301
    gPool8p34_pool34Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0304 : BasePool := (.leaf ⟨((-6035, -2020, -7720),
    (-7652,
    4211, 4880), (2264, 8848, -4085)), 4, 4, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0305 : BasePool := (.leaf ⟨((2699, 5368, -8000), (-200,
    -8275,
    -5620), (-9632, 1676, -2125)), 4, 4, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0306 : BasePool := (.node gPool8p34_pool34Part0304
    gPool8p34_pool34Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0307 : BasePool := (.node gPool8p34_pool34Part0303
    gPool8p34_pool34Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0308 : BasePool := (.leaf ⟨((-7237, -6884, 580),
    (1516, -763, 9860), (-6740, 7220, 1595)), 4, 4, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0309 : BasePool := (.leaf ⟨((-1715, 7604, 6272), (8780,
    -1715, 4480), (4480, 6272, -6379)), 4, 5, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0310 : BasePool := (.node gPool8p34_pool34Part0308
    gPool8p34_pool34Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0311 : BasePool := (.leaf ⟨((4595, 7216, 5188), (-3280,
    6805, -6560), (-8260, 1312, 5491)), 4, 5, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0312 : BasePool := (.leaf ⟨((-685, -7064, -7052), (5720,
    5515,
    -6080), (8180, -4448, 3661)), 4, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0313 : BasePool := (.node gPool8p34_pool34Part0311
    gPool8p34_pool34Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0314 : BasePool := (.node gPool8p34_pool34Part0310
    gPool8p34_pool34Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0315 : BasePool := (.node gPool8p34_pool34Part0307
    gPool8p34_pool34Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0316 : BasePool := (.node gPool8p34_pool34Part0300
    gPool8p34_pool34Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0317 : BasePool := (.node gPool8p34_pool34Part0285
    gPool8p34_pool34Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0318 : BasePool := (.leaf ⟨((9395, -332, 3424), (-2740,
    5299, 8032), (-2080, -8480, 4885)), 4, 5, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0319 : BasePool := (.leaf ⟨((4795, 8468, 2324), (8260,
    -3451, -4468), (-2980, 4060, -8645)), 4, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0320 : BasePool := (.node gPool8p34_pool34Part0318
    gPool8p34_pool34Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0321 : BasePool := (.leaf ⟨((4795, -7108, 5156), (-7340,
    -6469, -2092), (4820, -2780, -8315)), 4, 5, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0322 : BasePool := (.leaf ⟨((6835, -4864, -5452), (1120,
    8075, -5800), (7220, 3352, 6061)), 4, 5, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0323 : BasePool := (.node gPool8p34_pool34Part0321
    gPool8p34_pool34Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0324 : BasePool := (.node gPool8p34_pool34Part0320
    gPool8p34_pool34Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0325 : BasePool := (.leaf ⟨((-2995, -6800, 6700), (-2320,
    -6293, -7424), (9260, -3776, 307)), 4, 5,
    24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0326 : BasePool := (.leaf ⟨((5965, -7888, -1516), (4880,
    2059, 8488), (-6380, -5800, 5075)), 4, 6, 2,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0327 : BasePool := (.node gPool8p34_pool34Part0325
    gPool8p34_pool34Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0328 : BasePool := (.leaf ⟨((6835, 5228, -5104), (-620,
    7379, 6728), (7280, -4280, 5365)), 4, 6, 10,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0329 : BasePool := (.leaf ⟨((-5485, 7132, -4376), (-2020,
    3949, 8968), (8120, 5800, -725)), 4, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0330 : BasePool := (.node gPool8p34_pool34Part0328
    gPool8p34_pool34Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0331 : BasePool := (.node gPool8p34_pool34Part0327
    gPool8p34_pool34Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0332 : BasePool := (.node gPool8p34_pool34Part0324
    gPool8p34_pool34Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0333 : BasePool := (.leaf ⟨((-9485, 1712, 2684), (2320,
    -2059, 9512), (2180, 9640, 1555)),
    4, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0334 : BasePool := (.leaf ⟨((6955, -5320, -4840), (5720,
    8173, -764), (4360, -2236, 8723)), 4, 6,
    12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0335 : BasePool := (.node gPool8p34_pool34Part0333
    gPool8p34_pool34Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0336 : BasePool := (.leaf ⟨((-1675, 8512, 4984), (5600,
    -3341, 7588), (8120, 4060, -4205)), 4,
    6, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0337 : BasePool := (.leaf ⟨((-3445, -4040, -8480), (7160,
    4717, -5156), (6080, -7844, 1267)), 4, 6,
    17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0338 : BasePool := (.node gPool8p34_pool34Part0336
    gPool8p34_pool34Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0339 : BasePool := (.node gPool8p34_pool34Part0335
    gPool8p34_pool34Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0340 : BasePool := (.leaf ⟨((-1525, -1256, 9808), (-9880,
    595, -1460), (-400, -9908,
    -1331)), 4, 6, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0341 : BasePool := (.leaf ⟨((1305, 9570, 2610), (-2610,
    2871, -9222), (-9570, 522,
    2871)), 0, 5, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0342 : BasePool := (.node gPool8p34_pool34Part0340
    gPool8p34_pool34Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0343 : BasePool := (.leaf ⟨((-1035, 3312, -9384), (5520,
    -7659, -3312), (-8280,
    -5520, -1035)), 0, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0344 : BasePool := (.leaf ⟨((-1035, -9936, -552), (5520,
    -1035, 8280), (-8280, 552,
    5589)), 0, 6, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0345 : BasePool := (.node gPool8p34_pool34Part0343
    gPool8p34_pool34Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0346 : BasePool := (.node gPool8p34_pool34Part0342
    gPool8p34_pool34Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0347 : BasePool := (.node gPool8p34_pool34Part0339
    gPool8p34_pool34Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0348 : BasePool := (.node gPool8p34_pool34Part0332
    gPool8p34_pool34Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0349 : BasePool := (.leaf ⟨((6647, -2990, -6854), (-2254,
    -9545, 1978), (-7130, 230, -7015)), 4, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0350 : BasePool := (.leaf ⟨((-1595, 7540, -6380), (5452,
    6061,
    5800), (8236, -2552, -5075)), 1, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0351 : BasePool := (.node gPool8p34_pool34Part0349
    gPool8p34_pool34Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0352 : BasePool := (.leaf ⟨((-9395, 2320, -2540), (-2080,
    -9715, -1180), (-2740, -580, 9605)), 1, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0353 : BasePool := (.leaf ⟨((-2995, 9440, -1420), (-8240,
    -1805, 5380), (4820, 2780, 8315)), 1, 0, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0354 : BasePool := (.node gPool8p34_pool34Part0352
    gPool8p34_pool34Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0355 : BasePool := (.node gPool8p34_pool34Part0351
    gPool8p34_pool34Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0356 : BasePool := (.leaf ⟨((5755, 8060,
    -1420), (260, 1555, 9880), (8180, -5720, 685)), 4, 0, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0357 : BasePool := (.leaf ⟨((5655, -7830, -2610),
    (-3510, -5145, 7830), (-7470, -3510, -5655)), 0, 0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0358 : BasePool := (.node gPool8p34_pool34Part0356
    gPool8p34_pool34Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0359 : BasePool := (.leaf ⟨((5895, -3090,
    -7470), (2430, 9495, -2010), (7710, -630, 6345)), 0, 0, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0360 : BasePool := (.leaf ⟨((-4915, 1280,
    -8620), (4880, -7795, -3940), (-7220, -6140, 3205)), 1, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0361 : BasePool := (.node gPool8p34_pool34Part0359
    gPool8p34_pool34Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0362 : BasePool := (.node gPool8p34_pool34Part0358
    gPool8p34_pool34Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0363 : BasePool := (.node gPool8p34_pool34Part0355
    gPool8p34_pool34Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0364 : BasePool := (.leaf ⟨((-2995, 6800, -6700), (8800,
    -755, -4700), (-3700, -7300, -5755)), 1, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0365 : BasePool := (.leaf ⟨((-595, -3980, 9160), (8780,
    4165, 2380), (-4760, 8180, 3245)), 4, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0366 : BasePool := (.node gPool8p34_pool34Part0364
    gPool8p34_pool34Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0367 : BasePool := (.leaf ⟨((755, -9860, -1520), (1060,
    1595, -9820), (9920, 580, 1165)), 4, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0368 : BasePool := (.leaf ⟨((3245, -8180, -4760), (-2380,
    4165, -8780), (9160, 3980, -595)), 4, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0369 : BasePool := (.node gPool8p34_pool34Part0367
    gPool8p34_pool34Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0370 : BasePool := (.node gPool8p34_pool34Part0366
    gPool8p34_pool34Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0371 : BasePool := (.leaf ⟨((4435, 7220, -5320), (7220,
    -6395, -2660), (-5320, -2660, -8045)), 4, 0, 14,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0372 : BasePool := (.leaf ⟨((-2995, -9440, 1420), (8240,
    -1805, 5380), (-4820, 2780, 8315)), 4, 0, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0373 : BasePool := (.node gPool8p34_pool34Part0371
    gPool8p34_pool34Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0374 : BasePool := (.leaf ⟨((-2995, -6800, 6700), (-8800,
    -755, -4700), (3700, -7300, -5755)), 4, 0, 24,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0375 : BasePool := (.leaf ⟨((2439, -4698, 8490), (1602,
    -8439, -5130), (9570, 2610, -1305)), 0, 1, 3,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0376 : BasePool := (.node gPool8p34_pool34Part0374
    gPool8p34_pool34Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0377 : BasePool := (.node gPool8p34_pool34Part0373
    gPool8p34_pool34Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0378 : BasePool := (.node gPool8p34_pool34Part0370
    gPool8p34_pool34Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0379 : BasePool := (.node gPool8p34_pool34Part0363
    gPool8p34_pool34Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0380 : BasePool := (.node gPool8p34_pool34Part0348
    gPool8p34_pool34Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0381 : BasePool := (.node gPool8p34_pool34Part0317
    gPool8p34_pool34Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0382 : BasePool := (.leaf ⟨((-279, -9222, 3870), (-6222,
    -2871, -7290), (7830, -2610, -5655)), 0, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0383 : BasePool := (.leaf ⟨((2727, -3870, -8814), (-9414,
    -2985, -1602), (-2010, 8730, -4455)), 0, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0384 : BasePool := (.node gPool8p34_pool34Part0382
    gPool8p34_pool34Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0385 : BasePool := (.leaf ⟨((1929, 9810, 378),
    (7830, -1305, -6090), (-5922, 1470, -7929)), 0, 3, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0386 : BasePool := (.leaf ⟨((5895, -7470, 3090),
    (2682, 5415, 7974), (-7626, -3870, 5193)), 0, 3, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0387 : BasePool := (.node gPool8p34_pool34Part0385
    gPool8p34_pool34Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0388 : BasePool := (.node gPool8p34_pool34Part0384
    gPool8p34_pool34Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0389 : BasePool := (.leaf ⟨((1929,
    8478, 4950), (4122, 3879, -8250), (-8910, 3630, -2745)), 0, 4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0390 : BasePool := (.leaf ⟨((4455, -8190,
    3630), (-7686, -5577, -3150), (4602, -1386, -8775)), 0, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0391 : BasePool := (.node gPool8p34_pool34Part0389
    gPool8p34_pool34Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0392 : BasePool := (.leaf ⟨((-5895,
    7830, -2010), (2430, 4089, 8802), (7710, 4698, -4311)), 0, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0393 : BasePool := (.leaf ⟨((9845, -280,
    1760), (1576, -3245, -9332), (832, 9460, -3149)), 1, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0394 : BasePool := (.node gPool8p34_pool34Part0392
    gPool8p34_pool34Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0395 : BasePool := (.node gPool8p34_pool34Part0391
    gPool8p34_pool34Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0396 : BasePool := (.node gPool8p34_pool34Part0388
    gPool8p34_pool34Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0397 : BasePool := (.leaf ⟨((4909, -812, 8680), (7700,
    5075,
    -3880), (-4088, 8584, 3115)), 1, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0398 : BasePool := (.leaf ⟨((-755, -1760, 9820), (2048,
    9611, 1880), (-9764, 2152, -365)), 1, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0399 : BasePool := (.node gPool8p34_pool34Part0397
    gPool8p34_pool34Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0400 : BasePool := (.leaf ⟨((965, -9748, 2036), (-5380,
    1211, 8348), (-8380, -1900, -5125)), 1, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0401 : BasePool := (.leaf ⟨((-9605, 580, 2740), (-2740,
    -3973, -8764), (580, -9164, 3973)), 1, 5, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0402 : BasePool := (.node gPool8p34_pool34Part0400
    gPool8p34_pool34Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0403 : BasePool := (.node gPool8p34_pool34Part0399
    gPool8p34_pool34Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0404 : BasePool := (.leaf ⟨((-4205, -8120, 4060), (3080,
    2933, 9056), (-8540, 5056, 1267)), 1, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0405 : BasePool := (.leaf ⟨((-4805, 1420, -8660), (2020,
    9787, 484), (8540, -1516, -4987)), 1, 6, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0406 : BasePool := (.node gPool8p34_pool34Part0404
    gPool8p34_pool34Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0407 : BasePool := (.leaf ⟨((-13, 6640, -7484), (10000,
    245,
    200), (316, -7480, -6637)), 4, 2, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0408 : BasePool := (.leaf ⟨((-4205, 8120, -4060), (-7336,
    -5675, -3752), (-5348, 1400, 8339)), 4, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0409 : BasePool := (.node gPool8p34_pool34Part0407
    gPool8p34_pool34Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0410 : BasePool := (.node gPool8p34_pool34Part0406
    gPool8p34_pool34Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0411 : BasePool := (.node gPool8p34_pool34Part0403
    gPool8p34_pool34Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0412 : BasePool := (.node gPool8p34_pool34Part0396
    gPool8p34_pool34Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0413 : BasePool := (.leaf ⟨((3475, 8120, 4700), (-7384,
    -725, 6712), (5788, -5800, 5741)),
    4, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0414 : BasePool := (.leaf ⟨((-3205, 3940, 8620), (2092,
    -8581, 4700), (9244, 3308, 1925)), 4, 4,
    19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0415 : BasePool := (.node gPool8p34_pool34Part0413
    gPool8p34_pool34Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0416 : BasePool := (.leaf ⟨((-2765, -8404, -4672), (4820,
    2995, -8240), (8320, -4528, 3221)), 4,
    5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0417 : BasePool := (.leaf ⟨((7675, -4684, 4388), (5380,
    965,
    -8380), (3500, 8788, 3259)), 4, 5, 12,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0418 : BasePool := (.node gPool8p34_pool34Part0416
    gPool8p34_pool34Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0419 : BasePool := (.node gPool8p34_pool34Part0415
    gPool8p34_pool34Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0420 : BasePool := (.leaf ⟨((-4205, 8120, -4060), (-3080,
    2933, 9056), (8540, 5056, 1267)),
    4, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0421 : BasePool := (.leaf ⟨((1555, 260, -9880), (260,
    9997,
    304), (9880, -304, 1547)), 4, 6, 12,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0422 : BasePool := (.node gPool8p34_pool34Part0420
    gPool8p34_pool34Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0423 : BasePool := (.leaf ⟨((-6635, -7312, 1616), (-7120,
    5491, -4388), (2320, -4060, -8845)), 4, 6,
    13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0424 : BasePool := (.leaf ⟨((-955, 4564, -8852), (-7580,
    5435, 3620), (6460, 7052, 2939)), 4, 6, 24,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0425 : BasePool := (.node gPool8p34_pool34Part0423
    gPool8p34_pool34Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0426 : BasePool := (.node gPool8p34_pool34Part0422
    gPool8p34_pool34Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0427 : BasePool := (.node gPool8p34_pool34Part0419
    gPool8p34_pool34Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0428 : BasePool := (.leaf ⟨((-3277, 2320, -9164), (4640,
    8845, 580), (8236, -4060,
    -3973)), 4, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0429 : BasePool := (.leaf ⟨((4025, -8878, -2254), (-4370,
    -4025, 8050), (-8050, -2254,
    -5497)), 1, 5, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0430 : BasePool := (.node gPool8p34_pool34Part0428
    gPool8p34_pool34Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0431 : BasePool := (.leaf ⟨((7337, -6670, 1334), (3634,
    2185, -9062), (5750, 7130,
    4025)), 1, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0432 : BasePool := (.leaf ⟨((-6233, 2530, -7406), (-4094,
    7015, 5842), (6670, 6670,
    -3335)), 1, 3, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0433 : BasePool := (.node gPool8p34_pool34Part0431
    gPool8p34_pool34Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0434 : BasePool := (.node gPool8p34_pool34Part0430
    gPool8p34_pool34Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0435 : BasePool := (.leaf ⟨((3289, -8602, -3910), (8602,
    4439, -2530),
    (3910, -2530, 8855)), 4, 4, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0436 : BasePool := (.leaf ⟨((4455, -8730, -2010), (6090,
    1305, 7830), (-6570,
    -4710, 5895)), 0, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0437 : BasePool := (.node gPool8p34_pool34Part0435
    gPool8p34_pool34Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0438 : BasePool := (.leaf ⟨((7785, -6030, -1770), (3630,
    6615, -6570),
    (5130, 4470, 7335)), 0, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0439 : BasePool := (.leaf ⟨((-5075, 5800, -6380), (-7880,
    -6125, 700), (-3500,
    5380, 7675)), 1, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0440 : BasePool := (.node gPool8p34_pool34Part0438
    gPool8p34_pool34Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0441 : BasePool := (.node gPool8p34_pool34Part0437
    gPool8p34_pool34Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0442 : BasePool := (.node gPool8p34_pool34Part0434
    gPool8p34_pool34Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0443 : BasePool := (.node gPool8p34_pool34Part0427
    gPool8p34_pool34Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0444 : BasePool := (.node gPool8p34_pool34Part0412
    gPool8p34_pool34Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0445 : BasePool := (.leaf ⟨((7955, -760,
    6020), (-3160, 7955, 5180), (-5180, -6020, 6085)), 1, 0, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0446 : BasePool := (.leaf ⟨((2555, -9460,
    -2020), (6860, 3245, -6520), (6820, 280, 7315)), 1, 0, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0447 : BasePool := (.node gPool8p34_pool34Part0445
    gPool8p34_pool34Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0448 : BasePool := (.leaf ⟨((1595, -9820,
    -1060), (580, 1165, -9920), (9860, 1520, 755)), 1, 0, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0449 : BasePool := (.leaf ⟨((-8555, 2320, -4640),
    (4880, 6635, -5680), (1760, -7120, -6805)), 1, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0450 : BasePool := (.node gPool8p34_pool34Part0448
    gPool8p34_pool34Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0451 : BasePool := (.node gPool8p34_pool34Part0447
    gPool8p34_pool34Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0452 : BasePool := (.leaf ⟨((725,
    8120, -5800), (1400, 5675, 8120), (9880, -1400, -725)), 1, 0, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0453 : BasePool := (.leaf ⟨((4205, -4060,
    8120), (-8540, -4805, 2020), (3080, -7780, -5485)), 1, 0, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0454 : BasePool := (.node gPool8p34_pool34Part0452
    gPool8p34_pool34Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0455 : BasePool := (.leaf ⟨((595,
    4940, -8680), (1460, -8645, -4820), (-9880, -980, -1235)), 4, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0456 : BasePool := (.leaf ⟨((3245,
    -2600, 9100), (-2600, 9005, 3500), (-9100, -3500, 2245)), 4, 0, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0457 : BasePool := (.node gPool8p34_pool34Part0455
    gPool8p34_pool34Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0458 : BasePool := (.node gPool8p34_pool34Part0454
    gPool8p34_pool34Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0459 : BasePool := (.node gPool8p34_pool34Part0451
    gPool8p34_pool34Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0460 : BasePool := (.leaf ⟨((4085, 7720, -4880), (5720,
    2005, 7960), (7120, -6040, -3595)), 4, 0, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0461 : BasePool := (.leaf ⟨((3205, -6140, -7220), (-3940,
    -7795, 4880), (-8620, 1280, -4915)), 1, 0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0462 : BasePool := (.node gPool8p34_pool34Part0460
    gPool8p34_pool34Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0463 : BasePool := (.leaf ⟨((-7795, 6140, 1280), (3940,
    3205, 8620), (4880, 7220, -4915)), 1, 0, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0464 : BasePool := (.leaf ⟨((-6355, 6380, -4360), (-4820,
    -7685, -4220), (-6040, -580, 7955)), 1, 0, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0465 : BasePool := (.node gPool8p34_pool34Part0463
    gPool8p34_pool34Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0466 : BasePool := (.node gPool8p34_pool34Part0462
    gPool8p34_pool34Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0467 : BasePool := (.leaf ⟨((-8645, 4540, -2180), (4060,
    8845, 2320), (2980, 1120, -9485)), 1, 0,
    24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0468 : BasePool := (.leaf ⟨((-2245, -9380, -2660),
    (-5180,
    -1165, 8480), (-8260, 3280, -4595)), 4, 0, 2,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0469 : BasePool := (.node gPool8p34_pool34Part0467
    gPool8p34_pool34Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0470 : BasePool := (.leaf ⟨((1555, 8840, -4420), (8840,
    -3245, -3380), (-4420, -3380, -8315)), 4, 0,
    3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0471 : BasePool := (.leaf ⟨((-1805, 8240, -5380), (-9440,
    -2995, -1420), (-2780, 4820, 8315)), 4, 0, 12,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0472 : BasePool := (.node gPool8p34_pool34Part0470
    gPool8p34_pool34Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0473 : BasePool := (.node gPool8p34_pool34Part0469
    gPool8p34_pool34Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0474 : BasePool := (.node gPool8p34_pool34Part0466
    gPool8p34_pool34Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0475 : BasePool := (.node gPool8p34_pool34Part0459
    gPool8p34_pool34Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0476 : BasePool := (.leaf ⟨((1675, 9800, -1120), (-8120,
    725, -5800),
    (-5600, 1880, 8075)), 4, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0477 : BasePool := (.leaf ⟨((325, 7700, 6380), (6380,
    -5075,
    5800), (7700,
    3880, -5075)), 4, 0, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0478 : BasePool := (.node gPool8p34_pool34Part0476
    gPool8p34_pool34Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0479 : BasePool := (.leaf ⟨((-1805, -9220, 3440), (9820,
    -1915, 20), (640,
    3380, 9395)), 4, 0, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0480 : BasePool := (.leaf ⟨((8439, -4698, 2610), (-1602,
    2439, 9570), (-5130, -8490,
    1305)), 0, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0481 : BasePool := (.node gPool8p34_pool34Part0479
    gPool8p34_pool34Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0482 : BasePool := (.node gPool8p34_pool34Part0478
    gPool8p34_pool34Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0483 : BasePool := (.leaf ⟨((-6345, 6090, -4770), (-1554,
    -7047, -6930),
    (-7578, -3654, 5415)), 0, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0484 : BasePool := (.leaf ⟨((2439, 9702, 150), (9198,
    -2361,
    3150), (3090,
    -630, -9495)), 0, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0485 : BasePool := (.node gPool8p34_pool34Part0483
    gPool8p34_pool34Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0486 : BasePool := (.leaf ⟨((-6489, -7602, 450), (2202,
    -2439, -9450),
    (7290, -6030, 3255)), 0, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0487 : BasePool := (.leaf ⟨((8505, -3510, 3930), (4914,
    7977, -3510),
    (-1902, 4914, 8505)), 0, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0488 : BasePool := (.node gPool8p34_pool34Part0486
    gPool8p34_pool34Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0489 : BasePool := (.node gPool8p34_pool34Part0485
    gPool8p34_pool34Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0490 : BasePool := (.node gPool8p34_pool34Part0482
    gPool8p34_pool34Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0491 : BasePool := (.leaf ⟨((-4089, 4698, -7830),
    (-1998, 7911, 5790), (8910, 3930, -2295)), 0, 1, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0492 : BasePool := (.leaf ⟨((-5145, -3510, 7830),
    (7506, 2583, 6090), (-4158, 9006, 1305)), 0, 1, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0493 : BasePool := (.node gPool8p34_pool34Part0491
    gPool8p34_pool34Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0494 : BasePool := (.leaf ⟨((5751, 7818, -2430),
    (5118, -5751, -6390), (-6390, 2430, -7305)), 0, 1, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0495 : BasePool := (.leaf ⟨((-4743, 5250, -7074),
    (-7626, 1575, 6282), (4410, 8370, 3255)), 0, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0496 : BasePool := (.node gPool8p34_pool34Part0494
    gPool8p34_pool34Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0497 : BasePool := (.node gPool8p34_pool34Part0493
    gPool8p34_pool34Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0498 : BasePool := (.leaf ⟨((-3609,
    -8550, 3738), (1890, 3255, 9270), (-9138, 4050, 441)), 0, 2, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0499 : BasePool := (.leaf ⟨((1287, 8550,
    -5034), (-9234, -825, -3762), (-3630, 5130, 7785)), 0, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0500 : BasePool := (.node gPool8p34_pool34Part0498
    gPool8p34_pool34Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0501 : BasePool := (.leaf ⟨((3321,
    -8490, -4122), (-9330, -2295, -2790), (1422, 4770, -8679)), 0, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0502 : BasePool := (.leaf ⟨((-1767,
    -8910, 4194), (8406, 855, 5358), (-5130, 4470, 7335)), 0, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0503 : BasePool := (.node gPool8p34_pool34Part0501
    gPool8p34_pool34Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0504 : BasePool := (.node gPool8p34_pool34Part0500
    gPool8p34_pool34Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0505 : BasePool := (.node gPool8p34_pool34Part0497
    gPool8p34_pool34Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0506 : BasePool := (.node gPool8p34_pool34Part0490
    gPool8p34_pool34Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0507 : BasePool := (.node gPool8p34_pool34Part0475
    gPool8p34_pool34Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0508 : BasePool := (.node gPool8p34_pool34Part0444
    gPool8p34_pool34Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0509 : BasePool := (.node gPool8p34_pool34Part0381
    gPool8p34_pool34Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p34_pool34Part0510 : BasePool := (.node gPool8p34_pool34Part0254
    gPool8p34_pool34Part0509)

/-- Generated certificate root. -/
noncomputable def pool34 : BasePool := gPool8p34_pool34Part0510

theorem pool34_ok : poolValid 23 29 dirs23 dirs29 pool34 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
