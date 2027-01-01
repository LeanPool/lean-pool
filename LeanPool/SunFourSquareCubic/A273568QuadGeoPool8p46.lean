/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p46 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool46` for the quad geo pool8p46 case. -/
noncomputable abbrev gPool8p46_pool46_part_0000 : BasePool := (.leaf ⟨((9485, -2320, -2180), (1120,
    8845, -4540), (2980, 4060, 8645)), 2, 0, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0001 : BasePool := (.leaf ⟨((8645, -4940, 980), (-1460,
    -595,
    9880), (-4820, -8680, -1235)), 3, 0, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0002 : BasePool := (.node gPool8p46_pool46_part_0000
    gPool8p46_pool46_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0003 : BasePool := (.leaf ⟨((5817, 4806, 6570), (-3150,
    8775, -3630), (-7506, 42, 6615)), 0, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0004 : BasePool := (.leaf ⟨((-5895, 7830, -2010), (8082,
    5655,
    -1674), (-174, -2610, -9657)), 0, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0005 : BasePool := (.node gPool8p46_pool46_part_0003
    gPool8p46_pool46_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0006 : BasePool := (.node gPool8p46_pool46_part_0002
    gPool8p46_pool46_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0007 : BasePool := (.leaf ⟨((9495, 2430, -2010),
    (2358, -9705, -594), (-2094, 90, -9783)), 0, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0008 : BasePool := (.leaf ⟨((8361, -1770, 5202), (-2850,
    -9495, 1350), (4698, -2610, -8439)), 0, 3, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0009 : BasePool := (.node gPool8p46_pool46_part_0007
    gPool8p46_pool46_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0010 : BasePool := (.leaf ⟨((1929, 4950, 8478),
    (-8910, -2745, 3630), (4122, -8250, 3879)), 0, 3, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0011 : BasePool := (.leaf ⟨((8169, 5058, 2790),
    (-4842, 8631, -1470), (-3150, -150, 9495)), 0, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0012 : BasePool := (.node gPool8p46_pool46_part_0010
    gPool8p46_pool46_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0013 : BasePool := (.node gPool8p46_pool46_part_0009
    gPool8p46_pool46_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0014 : BasePool := (.node gPool8p46_pool46_part_0006
    gPool8p46_pool46_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0015 : BasePool := (.leaf ⟨((9705, -1890, 1530), (-1386,
    873, 9870), (-1998, -9786, 585)), 0, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0016 : BasePool := (.leaf ⟨((-7545, -5706, 3258), (5310,
    -8217, -2094), (3870, 150, 9225)), 0, 6, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0017 : BasePool := (.node gPool8p46_pool46_part_0015
    gPool8p46_pool46_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0018 : BasePool := (.leaf ⟨((-8429, -5372, -440), (-5380,
    8435, 80), (328, 304, -9995)), 1, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0019 : BasePool := (.leaf ⟨((4027,
    1036, 9100), (-8764, 3323, 3500), (-2660, -9380, 2245)), 1, 1, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0020 : BasePool := (.node gPool8p46_pool46_part_0018
    gPool8p46_pool46_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0021 : BasePool := (.node gPool8p46_pool46_part_0017
    gPool8p46_pool46_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0022 : BasePool := (.leaf ⟨((757, 9976, -80), (-5624,
    493,
    8260), (8240, -580, 5645)), 1, 1, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0023 : BasePool := (.leaf ⟨((-2605,
    -6280, 7340), (-7624, 6005, 2432), (-5932, -4960, -6349)), 1, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0024 : BasePool := (.node gPool8p46_pool46_part_0022
    gPool8p46_pool46_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0025 : BasePool := (.leaf ⟨((7405, 6520, 1660), (-6296,
    5845, 5128), (2372, -4840, 8429)), 1, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0026 : BasePool := (.leaf ⟨((-3341, -5600, 7588), (-8512,
    -1675, -4984), (4060, -8120, -4205)), 1, 3, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0027 : BasePool := (.node gPool8p46_pool46_part_0025
    gPool8p46_pool46_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0028 : BasePool := (.node gPool8p46_pool46_part_0024
    gPool8p46_pool46_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0029 : BasePool := (.node gPool8p46_pool46_part_0021
    gPool8p46_pool46_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0030 : BasePool := (.node gPool8p46_pool46_part_0014
    gPool8p46_pool46_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0031 : BasePool := (.leaf ⟨((493, 8260, -5624), (-580,
    5645,
    8240), (9976, -80, 757)), 1, 3,
    22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0032 : BasePool := (.leaf ⟨((9589, 2848, -200), (-1280,
    4915, 8620), (2552, -8236, 5075)), 1, 4, 5,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0033 : BasePool := (.node gPool8p46_pool46_part_0031
    gPool8p46_pool46_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0034 : BasePool := (.leaf ⟨((8555, 3056, -4192), (2320,
    -9485, -2180), (-4640, 892, -8819)), 1, 5,
    2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0035 : BasePool := (.leaf ⟨((-4085, -3248, 8536), (7120,
    -6989, 748), (5720, 6380, 5165)), 1, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0036 : BasePool := (.node gPool8p46_pool46_part_0034
    gPool8p46_pool46_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0037 : BasePool := (.node gPool8p46_pool46_part_0033
    gPool8p46_pool46_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0038 : BasePool := (.leaf ⟨((4805, -5620, 6740), (7780,
    -827, -6236), (4060, 8236, 3973)), 1, 5,
    11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0039 : BasePool := (.leaf ⟨((-7795, 5636, -2752), (6020,
    7955, -760), (1760, -2248, -9589)), 1, 5, 12,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0040 : BasePool := (.node gPool8p46_pool46_part_0038
    gPool8p46_pool46_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0041 : BasePool := (.leaf ⟨((4235, 9056, 392), (4480,
    -1715,
    -8780), (-7880, 3892, -4781)), 1, 6,
    22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0042 : BasePool := (.leaf ⟨((-10003, -40, 196), (-40,
    -9205,
    -3920), (196, -3920, 9203)), 2, 2, 2,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0043 : BasePool := (.node gPool8p46_pool46_part_0041
    gPool8p46_pool46_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0044 : BasePool := (.node gPool8p46_pool46_part_0040
    gPool8p46_pool46_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0045 : BasePool := (.node gPool8p46_pool46_part_0037
    gPool8p46_pool46_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0046 : BasePool := (.leaf ⟨((-5435, 580, -8380), (-8236,
    1595, 5452), (1652, 9860,
    -389)), 2, 2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0047 : BasePool := (.leaf ⟨((-8309, -3560, -4288), (5288,
    -2605, -8084), (1760, -8980,
    4045)), 2, 3, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0048 : BasePool := (.node gPool8p46_pool46_part_0046
    gPool8p46_pool46_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0049 : BasePool := (.leaf ⟨((2995, -9440, -1420), (-8800,
    -3307, 3424), (-3700,
    224, -9293)), 2, 5, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0050 : BasePool := (.leaf ⟨((395, -4960, 8680), (-9920,
    883,
    956), (-1240, -8644,
    -4883)), 2, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0051 : BasePool := (.node gPool8p46_pool46_part_0049
    gPool8p46_pool46_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0052 : BasePool := (.node gPool8p46_pool46_part_0048
    gPool8p46_pool46_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0053 : BasePool := (.leaf ⟨((6955, 6136, 3752), (-5720,
    1555, 8060), (4360,
    -7748, 4589)), 2, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0054 : BasePool := (.leaf ⟨((-325, -9988, 484), (7700,
    59,
    6388), (-6380, 580,
    7685)), 2, 6, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0055 : BasePool := (.node gPool8p46_pool46_part_0053
    gPool8p46_pool46_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0056 : BasePool := (.leaf ⟨((-955, 6460, 7580), (8852,
    -2939, 3620), (4564, 7052,
    -5435)), 3, 1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0057 : BasePool := (.leaf ⟨((-59, 3788, -9260), (8540,
    -4805, -2020), (-5212, -7916,
    -3205)), 3, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0058 : BasePool := (.node gPool8p46_pool46_part_0056
    gPool8p46_pool46_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0059 : BasePool := (.node gPool8p46_pool46_part_0055
    gPool8p46_pool46_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0060 : BasePool := (.node gPool8p46_pool46_part_0052
    gPool8p46_pool46_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0061 : BasePool := (.node gPool8p46_pool46_part_0045
    gPool8p46_pool46_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0062 : BasePool := (.node gPool8p46_pool46_part_0030
    gPool8p46_pool46_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0063 : BasePool := (.leaf ⟨((9589, -760, 2752),
    (-2248, -7955, 5636), (1760, -6020, -7795)), 3, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0064 : BasePool := (.leaf ⟨((-7301, 6380, -2468),
    (6268, 7685, 1324), (2740, -580, -9605)), 3, 2, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0065 : BasePool := (.node gPool8p46_pool46_part_0063
    gPool8p46_pool46_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0066 : BasePool := (.leaf ⟨((-1163, -8800,
    -4616), (-9920, 755, 1060), (-584, 4700, -8813)), 3, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0067 : BasePool := (.leaf ⟨((-7381, -4760,
    -4792), (-3592, -3245, 8756), (-5720, 8180, 685)), 3, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0068 : BasePool := (.node gPool8p46_pool46_part_0066
    gPool8p46_pool46_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0069 : BasePool := (.node gPool8p46_pool46_part_0065
    gPool8p46_pool46_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0070 : BasePool := (.leaf ⟨((-773, -1660, -9836), (9940,
    -955, -620), (-836, -9820, 1723)), 3, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0071 : BasePool := (.leaf ⟨((6637, 4220, 6184), (-6460,
    7405, 1880), (-3784, -5240, 7637)), 3, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0072 : BasePool := (.node gPool8p46_pool46_part_0070
    gPool8p46_pool46_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0073 : BasePool := (.leaf ⟨((571, -9580, -2828), (-1828,
    -2885, 9404), (-9820, -20, -1915)), 3, 3, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0074 : BasePool := (.leaf ⟨((205, 6860, -7280), (5068,
    -6349, -5840), (-8624, -3568, -3605)), 3, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0075 : BasePool := (.node gPool8p46_pool46_part_0073
    gPool8p46_pool46_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0076 : BasePool := (.node gPool8p46_pool46_part_0072
    gPool8p46_pool46_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0077 : BasePool := (.node gPool8p46_pool46_part_0069
    gPool8p46_pool46_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0078 : BasePool := (.leaf ⟨((9365, 3280, 1280), (2992,
    -9331, 2020), (1856, -1508, -9715)),
    3, 4, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0079 : BasePool := (.leaf ⟨((4717, 8744, 1180), (7256,
    -3083, -6160), (-5020, 3760, -7795)), 3, 4,
    19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0080 : BasePool := (.node gPool8p46_pool46_part_0078
    gPool8p46_pool46_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0081 : BasePool := (.leaf ⟨((7795, 224, 6268), (1280,
    -9845,
    -1240), (6140, 1768, -7699)), 3, 6,
    24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0082 : BasePool := (.leaf ⟨((5365, -2320, -8120), (5104,
    8555, 928), (6728, -4640, 5771)), 3, 3, 14,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0083 : BasePool := (.node gPool8p46_pool46_part_0081
    gPool8p46_pool46_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0084 : BasePool := (.node gPool8p46_pool46_part_0080
    gPool8p46_pool46_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0085 : BasePool := (.leaf ⟨((1495, 9430, 2990), (-6118,
    -1495, 7774), (7774, -2990, 5543)),
    2, 3, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0086 : BasePool := (.leaf ⟨((755, -1060, -9920), (9860,
    1595, 580), (1520, -9820, 1165)), 2, 0, 14,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0087 : BasePool := (.node gPool8p46_pool46_part_0085
    gPool8p46_pool46_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0088 : BasePool := (.leaf ⟨((-1715, -4480, -8780),
    (-2320,
    8845, -4060), (9580, 1340, -2555)), 3, 0,
    14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0089 : BasePool := (.leaf ⟨((9845, 1760, 280), (-832,
    3149,
    9460), (1576, -9332, 3245)), 2, 1, 12,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0090 : BasePool := (.node gPool8p46_pool46_part_0088
    gPool8p46_pool46_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0091 : BasePool := (.node gPool8p46_pool46_part_0087
    gPool8p46_pool46_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0092 : BasePool := (.node gPool8p46_pool46_part_0084
    gPool8p46_pool46_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0093 : BasePool := (.node gPool8p46_pool46_part_0077
    gPool8p46_pool46_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0094 : BasePool := (.leaf ⟨((-5555, 8320, 140), (3920,
    2765,
    -8780), (-7340,
    -4820, -4795)), 2, 0, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0095 : BasePool := (.leaf ⟨((-2933, -8120, -5056),
    (-3080,
    -4205, 8540), (-9056,
    4060, -1267)), 2, 3, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0096 : BasePool := (.node gPool8p46_pool46_part_0094
    gPool8p46_pool46_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0097 : BasePool := (.leaf ⟨((2185, -9614, -1702), (2530,
    -1127, 9614),
    (-9430, -2530, 2185)), 2, 5, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0098 : BasePool := (.leaf ⟨((-7675, -3500, -5380), (6380,
    -5075, -5800),
    (-700, -7880, 6125)), 3, 0, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0099 : BasePool := (.node gPool8p46_pool46_part_0097
    gPool8p46_pool46_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0100 : BasePool := (.node gPool8p46_pool46_part_0096
    gPool8p46_pool46_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0101 : BasePool := (.leaf ⟨((-8555, 2320, -4640), (-5104,
    -5365, 6728), (-928, 8120, 5771)), 1, 2, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0102 : BasePool := (.leaf ⟨((6601, -4370, -6118), (-4370,
    -8855,
    1610), (-6118, 1610, -7751)), 2, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0103 : BasePool := (.node gPool8p46_pool46_part_0101
    gPool8p46_pool46_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0104 : BasePool := (.leaf ⟨((7315, 280, -6820), (-6520,
    3245,
    -6860), (2020, 9460, 2555)), 2, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0105 : BasePool := (.leaf ⟨((825, 8550, -5130), (8550,
    -3255, -4050),
    (-5130, -4050, -7575)), 0, 0, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0106 : BasePool := (.node gPool8p46_pool46_part_0104
    gPool8p46_pool46_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0107 : BasePool := (.node gPool8p46_pool46_part_0103
    gPool8p46_pool46_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0108 : BasePool := (.node gPool8p46_pool46_part_0100
    gPool8p46_pool46_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0109 : BasePool := (.leaf ⟨((5075, 8120, 2900),
    (8600, -4525, -2380), (-620, 3700, -9275)), 1, 0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0110 : BasePool := (.leaf ⟨((6005, 6280, -4960), (6520,
    -7435, -1520), (-4640, -2320, -8555)), 3, 0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0111 : BasePool := (.node gPool8p46_pool46_part_0109
    gPool8p46_pool46_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0112 : BasePool := (.leaf ⟨((4599, 5982, -6570),
    (8682, -4599, 1890), (-1890, -6570, -7305)), 0, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0113 : BasePool := (.leaf ⟨((1065, -4770, -8730),
    (-774, -8793, 4710), (-9918, 174, -1305)), 0, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0114 : BasePool := (.node gPool8p46_pool46_part_0112
    gPool8p46_pool46_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0115 : BasePool := (.node gPool8p46_pool46_part_0111
    gPool8p46_pool46_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0116 : BasePool := (.leaf ⟨((1397,
    -8896, -4360), (6496, 4147, -6380), (7480, -1940, 6355)), 1, 4, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0117 : BasePool := (.leaf ⟨((-7885, 3116,
    5312), (980, -7885, 6080), (6080, 5312, 5909)), 1, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0118 : BasePool := (.node gPool8p46_pool46_part_0116
    gPool8p46_pool46_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0119 : BasePool := (.leaf ⟨((-6989, 6380,
    -3248), (-7148, -5965, 3664), (400, 4880, 8725)), 3, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0120 : BasePool := (.leaf ⟨((-1595, -5452, 8236),
    (-1060, 8389, 5348), (-9820, -20, -1915)), 3, 6, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0121 : BasePool := (.node gPool8p46_pool46_part_0119
    gPool8p46_pool46_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0122 : BasePool := (.node gPool8p46_pool46_part_0118
    gPool8p46_pool46_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0123 : BasePool := (.node gPool8p46_pool46_part_0115
    gPool8p46_pool46_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0124 : BasePool := (.node gPool8p46_pool46_part_0108
    gPool8p46_pool46_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0125 : BasePool := (.node gPool8p46_pool46_part_0093
    gPool8p46_pool46_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0126 : BasePool := (.node gPool8p46_pool46_part_0062
    gPool8p46_pool46_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0127 : BasePool := (.leaf ⟨((-5075, 5800, -6380), (-2552,
    6061, 7540), (8236, 5452, -1595)), 1, 4,
    14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0128 : BasePool := (.leaf ⟨((493, -9976, 580), (1624,
    -493,
    -9860), (9860, 580, 1595)), 3, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0129 : BasePool := (.node gPool8p46_pool46_part_0127
    gPool8p46_pool46_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0130 : BasePool := (.leaf ⟨((4393, 6670, -6026), (-5474,
    -3335, -7682), (-7130, 6670, 2185)), 1, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0131 : BasePool := (.leaf ⟨((8441, 2530, -4738), (-2990,
    9545, -230), (4462, 1610, 8809)), 3, 3, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0132 : BasePool := (.node gPool8p46_pool46_part_0130
    gPool8p46_pool46_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0133 : BasePool := (.node gPool8p46_pool46_part_0129
    gPool8p46_pool46_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0134 : BasePool := (.leaf ⟨((-3335, 230, 9430), (-9338,
    -1495, -3266), (1334, -9890, 713)), 3, 3, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0135 : BasePool := (.leaf ⟨((5911, 8050, -598), (2990,
    -1495, 9430), (7498, -5750, -3289)), 2, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0136 : BasePool := (.node gPool8p46_pool46_part_0134
    gPool8p46_pool46_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0137 : BasePool := (.leaf ⟨((855, 2790, -9570), (1770,
    -9495, -2610), (-9810, -1470, -1305)), 0, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0138 : BasePool := (.leaf ⟨((-1305, -1470, 9810), (-2610,
    -9495, -1770), (9570, -2790, 855)), 0, 0, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0139 : BasePool := (.node gPool8p46_pool46_part_0137
    gPool8p46_pool46_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0140 : BasePool := (.node gPool8p46_pool46_part_0136
    gPool8p46_pool46_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0141 : BasePool := (.node gPool8p46_pool46_part_0133
    gPool8p46_pool46_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0142 : BasePool := (.leaf ⟨((-4165, -1180, 9020), (6020,
    -7795, 1760), (6820, 6160, 3955)),
    1, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0143 : BasePool := (.leaf ⟨((-245, -4280, 9040), (8120,
    -5365, -2320), (5840, 7280, 3605)), 1, 0,
    3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0144 : BasePool := (.node gPool8p46_pool46_part_0142
    gPool8p46_pool46_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0145 : BasePool := (.leaf ⟨((4165, 2380, -8780), (8180,
    3245, 4760), (3980, -9160, -595)), 1, 0,
    3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0146 : BasePool := (.leaf ⟨((6005, -6520, 4640), (-6280,
    -7435, -2320), (4960, -1520, -8555)), 1, 0, 6,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0147 : BasePool := (.node gPool8p46_pool46_part_0145
    gPool8p46_pool46_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0148 : BasePool := (.node gPool8p46_pool46_part_0144
    gPool8p46_pool46_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0149 : BasePool := (.leaf ⟨((-8555, -4640, 2320), (-4960,
    6005, -6280), (1520, -6520,
    -7435)), 1, 0, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0150 : BasePool := (.leaf ⟨((5125, 6700, 5380), (-5620,
    -2125, 8000), (6500, -7120,
    2675)), 1, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0151 : BasePool := (.node gPool8p46_pool46_part_0149
    gPool8p46_pool46_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0152 : BasePool := (.leaf ⟨((3205, 2020, -9260), (-580,
    -9715, -2320), (-9460,
    1280, -2995)), 1, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0153 : BasePool := (.leaf ⟨((1555, 4420, -8840), (4420,
    -8315, -3380), (-8840,
    -3380, -3245)), 1, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0154 : BasePool := (.node gPool8p46_pool46_part_0152
    gPool8p46_pool46_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0155 : BasePool := (.node gPool8p46_pool46_part_0151
    gPool8p46_pool46_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0156 : BasePool := (.node gPool8p46_pool46_part_0148
    gPool8p46_pool46_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0157 : BasePool := (.node gPool8p46_pool46_part_0141
    gPool8p46_pool46_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0158 : BasePool := (.leaf ⟨((1805, -640, -9820),
    (-3440, -9395, -20), (-9220, 3380, -1915)), 1, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0159 : BasePool := (.leaf ⟨((3115, -6920, 6520), (5320,
    6955, 4840), (-7880, 1960, 5845)), 1, 0, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0160 : BasePool := (.node gPool8p46_pool46_part_0158
    gPool8p46_pool46_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0161 : BasePool := (.leaf ⟨((1715, 2320, -9580),
    (-4480, 8845, 1340), (8780, 4060, 2555)), 3, 0, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0162 : BasePool := (.leaf ⟨((-5463, -6534, -5250),
    (-1890,
    -5145, 8370), (-8166, 5562, 1575)), 0, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0163 : BasePool := (.node gPool8p46_pool46_part_0161
    gPool8p46_pool46_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0164 : BasePool := (.node gPool8p46_pool46_part_0160
    gPool8p46_pool46_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0165 : BasePool := (.leaf ⟨((-2871, 9222,
    2610), (-6222, 279, -7830), (-7290, -3870, 5655)), 0, 1, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0166 : BasePool := (.leaf ⟨((-5481, -8358, 450),
    (2958, -1431, 9450), (-7830, 5310, 3255)), 0, 1, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0167 : BasePool := (.node gPool8p46_pool46_part_0165
    gPool8p46_pool46_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0168 : BasePool := (.leaf ⟨((-7143, 6930,
    1026), (6426, 7065, -2982), (-2790, -1470, -9495)), 0, 2, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0169 : BasePool := (.leaf ⟨((-7113, 990, 6966),
    (6534, -2745, 7062), (2610, 9570, 1305)), 0, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0170 : BasePool := (.node gPool8p46_pool46_part_0168
    gPool8p46_pool46_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0171 : BasePool := (.node gPool8p46_pool46_part_0167
    gPool8p46_pool46_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0172 : BasePool := (.node gPool8p46_pool46_part_0164
    gPool8p46_pool46_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0173 : BasePool := (.leaf ⟨((-9783, -2010, -594), (-2094,
    9495, 2358), (90, 2430, -9705)), 0, 2, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0174 : BasePool := (.leaf ⟨((297,
    -4470, 8946), (-6846, -6615, -3078), (7290, -6030, -3255)), 0, 2, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0175 : BasePool := (.node gPool8p46_pool46_part_0173
    gPool8p46_pool46_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0176 : BasePool := (.leaf ⟨((-6201, 3090, -7218), (4710,
    -5895, -6570), (-6282, -7470, 2199)), 0, 2, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0177 : BasePool := (.leaf ⟨((9657, 174, -2610), (2010,
    5895,
    7830), (1674, -8082, 5655)), 0, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0178 : BasePool := (.node gPool8p46_pool46_part_0176
    gPool8p46_pool46_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0179 : BasePool := (.node gPool8p46_pool46_part_0175
    gPool8p46_pool46_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0180 : BasePool := (.leaf ⟨((1065, -6570, 7470), (-9054,
    -3753, -2010), (4122, -6546, -6345)), 0, 4, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0181 : BasePool := (.leaf ⟨((-4551, 18, 8910), (1782,
    -9801,
    930), (8730, 2010, 4455)), 0, 4, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0182 : BasePool := (.node gPool8p46_pool46_part_0180
    gPool8p46_pool46_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0183 : BasePool := (.leaf ⟨((297, 8154, -5790), (2610,
    -5655, -7830), (-9654, -1278, -2295)), 0, 4, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0184 : BasePool := (.leaf ⟨((1305, -8730, -4710), (2610,
    -4281, 8658), (-9570, -2358, 1719)), 0, 6, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0185 : BasePool := (.node gPool8p46_pool46_part_0183
    gPool8p46_pool46_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0186 : BasePool := (.node gPool8p46_pool46_part_0182
    gPool8p46_pool46_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0187 : BasePool := (.node gPool8p46_pool46_part_0179
    gPool8p46_pool46_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0188 : BasePool := (.node gPool8p46_pool46_part_0172
    gPool8p46_pool46_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0189 : BasePool := (.node gPool8p46_pool46_part_0157
    gPool8p46_pool46_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0190 : BasePool := (.leaf ⟨((-5365, -2320, 8120), (3920,
    -9205, -40), (7480,
    3160, 5845)), 1, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0191 : BasePool := (.leaf ⟨((-7315, -6520, -2020), (-280,
    3245, -9460), (6820, -6860,
    -2555)), 1, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0192 : BasePool := (.node gPool8p46_pool46_part_0190
    gPool8p46_pool46_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0193 : BasePool := (.leaf ⟨((3245, -9100, 2600), (9100,
    2245, -3500), (2600, 3500,
    9005)), 1, 0, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0194 : BasePool := (.leaf ⟨((-5845, 8120, -40), (7480,
    5365,
    -3920), (-3160, -2320,
    -9205)), 1, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0195 : BasePool := (.node gPool8p46_pool46_part_0193
    gPool8p46_pool46_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0196 : BasePool := (.node gPool8p46_pool46_part_0192
    gPool8p46_pool46_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0197 : BasePool := (.leaf ⟨((-1287, 9234, 3630), (8550,
    -825, 5130),
    (5034, 3762, -7785)), 0, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0198 : BasePool := (.leaf ⟨((297, 8946, 4470), (7290,
    -3255,
    6030), (6846,
    3078, -6615)), 0, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0199 : BasePool := (.node gPool8p46_pool46_part_0197
    gPool8p46_pool46_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0200 : BasePool := (.leaf ⟨((-6087, 7434, 2790), (-6030,
    -6615, 4470),
    (5166, 1038, 8505)), 0, 1, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0201 : BasePool := (.leaf ⟨((231, -7542, 6570), (5742,
    5481,
    6090), (-8190,
    3630, 4455)), 0, 1, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0202 : BasePool := (.node gPool8p46_pool46_part_0200
    gPool8p46_pool46_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0203 : BasePool := (.node gPool8p46_pool46_part_0199
    gPool8p46_pool46_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0204 : BasePool := (.node gPool8p46_pool46_part_0196
    gPool8p46_pool46_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0205 : BasePool := (.leaf ⟨((7767, 6306, -90), (4710,
    -5895,
    -6570), (-4194, 5058, -7545)), 0, 1, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0206 : BasePool := (.leaf ⟨((9225, 1350, -3630), (3186,
    -7977,
    5130), (-2202, -5886, -7785)), 0, 1, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0207 : BasePool := (.node gPool8p46_pool46_part_0205
    gPool8p46_pool46_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0208 : BasePool := (.leaf ⟨((-279, 7830, -6222), (-3870,
    5655, 7290), (9222, 2610, 2871)), 0, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0209 : BasePool := (.leaf ⟨((-6489, -7290, -2202), (-450,
    3255,
    -9450), (7602, -6030, -2439)), 0, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0210 : BasePool := (.node gPool8p46_pool46_part_0208
    gPool8p46_pool46_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0211 : BasePool := (.node gPool8p46_pool46_part_0207
    gPool8p46_pool46_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0212 : BasePool := (.leaf ⟨((-4617, 7470, -4794),
    (8406, 5415, 342), (2850, -3870, -8775)), 0, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0213 : BasePool := (.leaf ⟨((-3063, 6930, 6534), (6534,
    -3465, 6738), (6930, 6330, -3465)), 0, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0214 : BasePool := (.node gPool8p46_pool46_part_0212
    gPool8p46_pool46_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0215 : BasePool := (.leaf ⟨((-2871, 2610, -9222),
    (7290, -5655, -3870), (-6222, -7830, -279)), 0, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0216 : BasePool := (.leaf ⟨((2439, -3870, 8898),
    (-6390, -7545, -1530), (7302, -5310, -4311)), 0, 3, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0217 : BasePool := (.node gPool8p46_pool46_part_0215
    gPool8p46_pool46_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0218 : BasePool := (.node gPool8p46_pool46_part_0214
    gPool8p46_pool46_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0219 : BasePool := (.node gPool8p46_pool46_part_0211
    gPool8p46_pool46_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0220 : BasePool := (.node gPool8p46_pool46_part_0204
    gPool8p46_pool46_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0221 : BasePool := (.leaf ⟨((-9513, -3066, 450), (3090,
    -9495, 630), (234, 738, 9975)), 0, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0222 : BasePool := (.leaf ⟨((-4551, -1782, 8730), (18,
    9801,
    2010), (-8910, 930, -4455)), 0, 4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0223 : BasePool := (.node gPool8p46_pool46_part_0221
    gPool8p46_pool46_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0224 : BasePool := (.leaf ⟨((-1767, 8406, 5130), (8910,
    -855, 4470), (4194, 5358, -7335)), 0, 4, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0225 : BasePool := (.leaf ⟨((5895, 5058, -6306), (-6570,
    7545, -90), (4710, 4194, 7767)), 0, 5, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0226 : BasePool := (.node gPool8p46_pool46_part_0224
    gPool8p46_pool46_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0227 : BasePool := (.node gPool8p46_pool46_part_0223
    gPool8p46_pool46_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0228 : BasePool := (.leaf ⟨((-4455, -5778, 6846), (-6570,
    7305, 1890), (-6090, -3654, -7047)), 0, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0229 : BasePool := (.leaf ⟨((-8775, -4602, -1386),
    (-3630,
    4455, 8190), (-3150, 7686, -5577)), 0, 5, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0230 : BasePool := (.node gPool8p46_pool46_part_0228
    gPool8p46_pool46_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0231 : BasePool := (.leaf ⟨((-9495, -1470, 2790), (150,
    8631, 5058), (-3150, 4842, -8169)), 0, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0232 : BasePool := (.leaf ⟨((-4795, 140, 8780), (-7340,
    -5555, -3920), (4820, -8320, 2765)), 1, 0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0233 : BasePool := (.node gPool8p46_pool46_part_0231
    gPool8p46_pool46_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0234 : BasePool := (.node gPool8p46_pool46_part_0230
    gPool8p46_pool46_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0235 : BasePool := (.node gPool8p46_pool46_part_0227
    gPool8p46_pool46_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0236 : BasePool := (.leaf ⟨((-5577, -1386, 8190), (3150,
    8775, 3630), (-7686, 4602, -4455)),
    0, 1, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0237 : BasePool := (.leaf ⟨((-5751, 6282, -5250), (-7182,
    -6951, -450), (-3930, 3510, 8505)), 0,
    1, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0238 : BasePool := (.node gPool8p46_pool46_part_0236
    gPool8p46_pool46_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0239 : BasePool := (.leaf ⟨((2985, -8730, -3870), (-1602,
    -4455, 8814), (-9414, -2010,
    -2727)), 0, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0240 : BasePool := (.leaf ⟨((3303, -7710, 5454), (-6954,
    -5895, -4122), (6390, -2430,
    -7305)), 0, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0241 : BasePool := (.node gPool8p46_pool46_part_0239
    gPool8p46_pool46_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0242 : BasePool := (.node gPool8p46_pool46_part_0238
    gPool8p46_pool46_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0243 : BasePool := (.leaf ⟨((7335, -6570, 1770), (1422,
    -1065, -9846),
    (6654, 7470, 153)), 0, 3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0244 : BasePool := (.leaf ⟨((-2361, -9702, 630), (-9198,
    2439, 3090), (-3150,
    150, -9495)), 0, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0245 : BasePool := (.node gPool8p46_pool46_part_0243
    gPool8p46_pool46_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0246 : BasePool := (.leaf ⟨((2727, 8814, 3870), (2010,
    -4455, 8730), (9414,
    -1602, -2985)), 0, 4, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0247 : BasePool := (.leaf ⟨((-9351, -582, 3510), (2418,
    6201, 7470), (-2610, 7830,
    -5655)), 0, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0248 : BasePool := (.node gPool8p46_pool46_part_0246
    gPool8p46_pool46_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0249 : BasePool := (.node gPool8p46_pool46_part_0245
    gPool8p46_pool46_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0250 : BasePool := (.node gPool8p46_pool46_part_0242
    gPool8p46_pool46_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0251 : BasePool := (.node gPool8p46_pool46_part_0235
    gPool8p46_pool46_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0252 : BasePool := (.node gPool8p46_pool46_part_0220
    gPool8p46_pool46_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0253 : BasePool := (.node gPool8p46_pool46_part_0189
    gPool8p46_pool46_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0254 : BasePool := (.node gPool8p46_pool46_part_0126
    gPool8p46_pool46_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0255 : BasePool := (.leaf ⟨((-3255, -450, 9450), (7830,
    5481, 2958), (-5310, 8358, -1431)), 0, 5, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0256 : BasePool := (.leaf ⟨((-6345, -5790, 5130), (-2010,
    7641, 6138), (-7470, 2862, -6009)), 0, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0257 : BasePool := (.node gPool8p46_pool46_part_0255
    gPool8p46_pool46_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0258 : BasePool := (.leaf ⟨((3255, -8946, -3078), (-7290,
    -297, -6846), (6030, 4470, -6615)), 0, 5, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0259 : BasePool := (.leaf ⟨((-7785, -3762, 5034), (5130,
    825, 8550), (-3630, 9234, 1287)), 0, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0260 : BasePool := (.node gPool8p46_pool46_part_0258
    gPool8p46_pool46_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0261 : BasePool := (.node gPool8p46_pool46_part_0257
    gPool8p46_pool46_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0262 : BasePool := (.leaf ⟨((3255, 4410, -8370), (4050,
    -8649, -2982), (-8550, -2418, -4599)), 0, 5, 15,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0263 : BasePool := (.leaf ⟨((-5655, -6786, -4698),
    (-7290,
    6777, -1014), (3870, 2850, -8775)), 0, 5, 18,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0264 : BasePool := (.node gPool8p46_pool46_part_0262
    gPool8p46_pool46_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0265 : BasePool := (.leaf ⟨((-9225, -2442, 3006), (-3630,
    2745, -8910), (1350, -9306, -3417)), 0, 6,
    19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0266 : BasePool := (.leaf ⟨((3245, 6860, -6520), (5452,
    -6989, -4640), (-7736, -2048, -6005)), 1, 1, 2,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0267 : BasePool := (.node gPool8p46_pool46_part_0265
    gPool8p46_pool46_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0268 : BasePool := (.node gPool8p46_pool46_part_0264
    gPool8p46_pool46_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0269 : BasePool := (.node gPool8p46_pool46_part_0261
    gPool8p46_pool46_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0270 : BasePool := (.leaf ⟨((-3115, 7880, -5320), (9448,
    1939, -2660), (-1064, -5852,
    -8045)), 1, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0271 : BasePool := (.leaf ⟨((-2765, -4820, 8320), (2132,
    -8749, -4360), (9376, 568,
    3445)), 1, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0272 : BasePool := (.node gPool8p46_pool46_part_0270
    gPool8p46_pool46_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0273 : BasePool := (.leaf ⟨((-1421, -6128, 7780), (-2320,
    -7435, -6280), (9628,
    -2696, -365)), 1, 1, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0274 : BasePool := (.leaf ⟨((-1595, -9860, 580), (-5452,
    389, -8380), (8236, -1652,
    -5435)), 1, 1, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0275 : BasePool := (.node gPool8p46_pool46_part_0273
    gPool8p46_pool46_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0276 : BasePool := (.node gPool8p46_pool46_part_0272
    gPool8p46_pool46_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0277 : BasePool := (.leaf ⟨((5365, 2320, -8120), (-7792,
    5069, -3700),
    (3256, 8308, 4525)), 1, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0278 : BasePool := (.leaf ⟨((1747, 4696, -8660), (-2296,
    8747, 4280), (9580,
    1240, 2605)), 1, 1, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0279 : BasePool := (.node gPool8p46_pool46_part_0277
    gPool8p46_pool46_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0280 : BasePool := (.leaf ⟨((8341, 5488, 640), (1520,
    -1165,
    -9820), (-5312,
    8284, -1805)), 1, 1, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0281 : BasePool := (.leaf ⟨((-6989, 748, 7120), (-6380,
    -5165, -5720), (3248,
    -8536, 4085)), 1, 1, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0282 : BasePool := (.node gPool8p46_pool46_part_0280
    gPool8p46_pool46_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0283 : BasePool := (.node gPool8p46_pool46_part_0279
    gPool8p46_pool46_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0284 : BasePool := (.node gPool8p46_pool46_part_0276
    gPool8p46_pool46_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0285 : BasePool := (.node gPool8p46_pool46_part_0269
    gPool8p46_pool46_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0286 : BasePool := (.leaf ⟨((-5995, -6160, 5120),
    (7568, -6451, 1100), (2624, 4532, 8525)), 1, 1, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0287 : BasePool := (.leaf ⟨((827, 6236, -7780), (-8236,
    -3973, -4060), (-5620, 6740, 4805)), 1, 1, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0288 : BasePool := (.node gPool8p46_pool46_part_0286
    gPool8p46_pool46_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0289 : BasePool := (.leaf ⟨((-9715, -2020, 1280),
    (1508, -9331, -3280), (1856, -2992, 9365)), 1, 1, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0290 : BasePool := (.leaf ⟨((9715, 2320, 580), (2192,
    -7669, -6040), (-956, 5992, -7955)), 1, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0291 : BasePool := (.node gPool8p46_pool46_part_0289
    gPool8p46_pool46_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0292 : BasePool := (.node gPool8p46_pool46_part_0288
    gPool8p46_pool46_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0293 : BasePool := (.leaf ⟨((5893, -7676,
    -2540), (-3476, -5243, 7780), (-7300, -3700, -5755)), 1, 1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0294 : BasePool := (.leaf ⟨((2923, 4864,
    -8240), (-3136, 8627, 3980), (9040, 1420, 4045)), 1, 1, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0295 : BasePool := (.node gPool8p46_pool46_part_0293
    gPool8p46_pool46_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0296 : BasePool := (.leaf ⟨((-5491,
    -5188, 6560), (-8260, 4595, -3280), (-1312, -7216, -6805)), 1, 1, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0297 : BasePool := (.leaf ⟨((6203,
    -6196, 4820), (6404, 7547, 1460), (-4540, 2180, 8645)), 1, 1, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0298 : BasePool := (.node gPool8p46_pool46_part_0296
    gPool8p46_pool46_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0299 : BasePool := (.node gPool8p46_pool46_part_0295
    gPool8p46_pool46_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0300 : BasePool := (.node gPool8p46_pool46_part_0292
    gPool8p46_pool46_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0301 : BasePool := (.leaf ⟨((2699, 9632, 200), (8000,
    -2125,
    -5620), (-5368, 1676, -8275)), 1, 1, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0302 : BasePool := (.leaf ⟨((8917, 3256, 3160), (-1256,
    8467, -5180), (-4360, 4220, 7955)), 1, 1, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0303 : BasePool := (.node gPool8p46_pool46_part_0301
    gPool8p46_pool46_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0304 : BasePool := (.leaf ⟨((-8309, -3560, 4288), (5288,
    -2605, 8084), (-1760, 8980, 4045)), 1, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0305 : BasePool := (.leaf ⟨((1925, 9380, 2900), (-4076,
    -1925, 8932), (8932, -2900, 3451)), 1, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0306 : BasePool := (.node gPool8p46_pool46_part_0304
    gPool8p46_pool46_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0307 : BasePool := (.node gPool8p46_pool46_part_0303
    gPool8p46_pool46_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0308 : BasePool := (.leaf ⟨((-6395, -7220, -2660), (2204,
    1595, -9628), (7372, -6740, 571)), 1, 2, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0309 : BasePool := (.leaf ⟨((2197, 3520, -9104), (8320,
    -5555, -140), (-5104, -7540, -4147)), 1, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0310 : BasePool := (.node gPool8p46_pool46_part_0308
    gPool8p46_pool46_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0311 : BasePool := (.leaf ⟨((-5075, -8120, -2900), (4664,
    245, -8848), (7252, -5840, 3661)), 1, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0312 : BasePool := (.leaf ⟨((-2165, 8680, 4480), (1624,
    -4205, 8932), (9632, 2660, -499)), 1, 2, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0313 : BasePool := (.node gPool8p46_pool46_part_0311
    gPool8p46_pool46_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0314 : BasePool := (.node gPool8p46_pool46_part_0310
    gPool8p46_pool46_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0315 : BasePool := (.node gPool8p46_pool46_part_0307
    gPool8p46_pool46_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0316 : BasePool := (.node gPool8p46_pool46_part_0300
    gPool8p46_pool46_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0317 : BasePool := (.node gPool8p46_pool46_part_0285
    gPool8p46_pool46_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0318 : BasePool := (.leaf ⟨((5075, 6380, -5800), (1516,
    5965, 7888), (8488, -4880,
    2059)), 1, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0319 : BasePool := (.leaf ⟨((1675, 1120, -9800), (9856,
    205,
    1708), (392, -9940, -1069)),
    1, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0320 : BasePool := (.node gPool8p46_pool46_part_0318
    gPool8p46_pool46_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0321 : BasePool := (.leaf ⟨((8845, 580, -4640), (-4676,
    1165, -8768), (32, 9920, 1301)), 1,
    2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0322 : BasePool := (.leaf ⟨((-83, 9460, 3256), (-1100,
    -3245, 9400), (9944, -280, 1067)), 1, 2, 15,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0323 : BasePool := (.node gPool8p46_pool46_part_0321
    gPool8p46_pool46_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0324 : BasePool := (.node gPool8p46_pool46_part_0320
    gPool8p46_pool46_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0325 : BasePool := (.leaf ⟨((-3443, -9020, -2624), (9020,
    -3955, 1760), (-2624, -1760,
    9493)), 1, 2, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0326 : BasePool := (.leaf ⟨((-2989, 8600, 4148), (-6248,
    1525, -7664), (-7220, -4880,
    4915)), 1, 2, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0327 : BasePool := (.node gPool8p46_pool46_part_0325
    gPool8p46_pool46_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0328 : BasePool := (.leaf ⟨((-2125, 8000, -5620), (9632,
    2699, 200), (1676, -5368,
    -8275)), 1, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0329 : BasePool := (.leaf ⟨((-1163, -4616, 8800), (-584,
    -8813, -4700), (9920, -1060,
    755)), 1, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0330 : BasePool := (.node gPool8p46_pool46_part_0328
    gPool8p46_pool46_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0331 : BasePool := (.node gPool8p46_pool46_part_0327
    gPool8p46_pool46_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0332 : BasePool := (.node gPool8p46_pool46_part_0324
    gPool8p46_pool46_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0333 : BasePool := (.leaf ⟨((-59, 5212, -8540), (-9260,
    3205, 2020),
    (3788, 7916, 4805)), 1, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0334 : BasePool := (.leaf ⟨((-4885, 8480, -2080), (8032,
    5299, 2740), (3424,
    -332, -9395)), 1, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0335 : BasePool := (.node gPool8p46_pool46_part_0333
    gPool8p46_pool46_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0336 : BasePool := (.leaf ⟨((3725, -7900, 4880), (8228,
    371,
    -5680), (4304,
    6128, 6635)), 1, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0337 : BasePool := (.leaf ⟨((2827, -7736, 5680), (8264,
    4973, 2660), (-4880, 3940,
    7795)), 1, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0338 : BasePool := (.node gPool8p46_pool46_part_0336
    gPool8p46_pool46_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0339 : BasePool := (.node gPool8p46_pool46_part_0335
    gPool8p46_pool46_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0340 : BasePool := (.leaf ⟨((-5365, 8120, -2320), (1352,
    3539, 9260),
    (8336, 4652, -2995)), 1, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0341 : BasePool := (.leaf ⟨((9467, 1844, 2660), (-3044,
    7867, 5380), (-1100,
    -5900, 8005)), 1, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0342 : BasePool := (.node gPool8p46_pool46_part_0340
    gPool8p46_pool46_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0343 : BasePool := (.leaf ⟨((-3973, -8236, -4060), (6236,
    827, -7780),
    (6740, -5620, 4805)), 1, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0344 : BasePool := (.leaf ⟨((5947, -4796, 6460), (-4204,
    4997, 7580), (-6860,
    -7220, 955)), 1, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0345 : BasePool := (.node gPool8p46_pool46_part_0343
    gPool8p46_pool46_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0346 : BasePool := (.node gPool8p46_pool46_part_0342
    gPool8p46_pool46_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0347 : BasePool := (.node gPool8p46_pool46_part_0339
    gPool8p46_pool46_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0348 : BasePool := (.node gPool8p46_pool46_part_0332
    gPool8p46_pool46_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0349 : BasePool := (.leaf ⟨((2285, -5380, 8120),
    (-4292, 6931, 5800), (-8744, -4808, -725)), 1, 4, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0350 : BasePool := (.leaf ⟨((-5965, 7220, -3520),
    (-7732, -6349, 80), (-2176, 2768, 9365)), 1, 4, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0351 : BasePool := (.node gPool8p46_pool46_part_0349
    gPool8p46_pool46_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0352 : BasePool := (.leaf ⟨((8693, 4376, -2320),
    (-3224, 8557, 4060), (3760, -2780, 8845)), 1, 4, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0353 : BasePool := (.leaf ⟨((8075, 5600, 1880), (-5312,
    5491, 6460), (2584, -6212, 7405)), 1, 4, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0354 : BasePool := (.node gPool8p46_pool46_part_0352
    gPool8p46_pool46_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0355 : BasePool := (.node gPool8p46_pool46_part_0351
    gPool8p46_pool46_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0356 : BasePool := (.leaf ⟨((5125, -8348,
    -2036), (-1900, 1211, -9748), (8380, 5380, -965)), 1, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0357 : BasePool := (.leaf ⟨((6355, 6040, -4820),
    (7720, -5237, 3616), (-340, -6016, -7987)), 1, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0358 : BasePool := (.node gPool8p46_pool46_part_0356
    gPool8p46_pool46_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0359 : BasePool := (.leaf ⟨((-6035, -4964,
    -6248), (2780, 6035, -7480), (7480, -6248, -2261)), 1, 6, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0360 : BasePool := (.leaf ⟨((1595, -9628,
    2204), (6740, -571, -7372), (7220, 2660, 6395)), 1, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0361 : BasePool := (.node gPool8p46_pool46_part_0359
    gPool8p46_pool46_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0362 : BasePool := (.node gPool8p46_pool46_part_0358
    gPool8p46_pool46_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0363 : BasePool := (.node gPool8p46_pool46_part_0355
    gPool8p46_pool46_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0364 : BasePool := (.leaf ⟨((395, -1240, 9920), (-8680,
    4883, 956), (-4960, -8644, -883)), 1, 6, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0365 : BasePool := (.leaf ⟨((5075, -5332, 6776), (-2900,
    6349, 7168), (-8120, -5600, 1675)), 1, 6, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0366 : BasePool := (.node gPool8p46_pool46_part_0364
    gPool8p46_pool46_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0367 : BasePool := (.leaf ⟨((5755, -7748, -2636), (-7340,
    -3461, -5852), (3620, 5300, -7675)), 1, 6, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0368 : BasePool := (.leaf ⟨((-6005, -4640, 6520), (8000,
    -3277, 5036), (-200, 8236, 5677)), 1, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0369 : BasePool := (.node gPool8p46_pool46_part_0367
    gPool8p46_pool46_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0370 : BasePool := (.node gPool8p46_pool46_part_0366
    gPool8p46_pool46_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0371 : BasePool := (.leaf ⟨((-9365, -3392, -944), (1280,
    -781, -9892), (3280, -9380, 1165)), 1, 6,
    17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0372 : BasePool := (.leaf ⟨((3605, -304, -9328), (2320,
    9715, 580), (9040, -2372, 3571)), 1, 6, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0373 : BasePool := (.node gPool8p46_pool46_part_0371
    gPool8p46_pool46_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0374 : BasePool := (.leaf ⟨((2995, -6800, 6700), (8240,
    5387, 1784), (-4820, 4984, 7213)), 1, 6, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0375 : BasePool := (.leaf ⟨((4805, -8044, -3508), (7780,
    5755, -2540), (4060, -1508, 9019)), 1, 6, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0376 : BasePool := (.node gPool8p46_pool46_part_0374
    gPool8p46_pool46_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0377 : BasePool := (.node gPool8p46_pool46_part_0373
    gPool8p46_pool46_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0378 : BasePool := (.node gPool8p46_pool46_part_0370
    gPool8p46_pool46_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0379 : BasePool := (.node gPool8p46_pool46_part_0363
    gPool8p46_pool46_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0380 : BasePool := (.node gPool8p46_pool46_part_0348
    gPool8p46_pool46_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0381 : BasePool := (.node gPool8p46_pool46_part_0317
    gPool8p46_pool46_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0382 : BasePool := (.leaf ⟨((5515, 5536, -6248), (6080,
    -7795, -1540),
    (-5720, -2948, -7661)), 1, 6, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0383 : BasePool := (.leaf ⟨((1235, -6712, 7316), (-8680,
    -4309, -2488),
    (4820, -6040, -6355)), 1, 6, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0384 : BasePool := (.node gPool8p46_pool46_part_0382
    gPool8p46_pool46_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0385 : BasePool := (.leaf ⟨((955, 9940, -620), (-1660,
    773,
    9836),
    (9820, -836, 1723)), 1, 6, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0386 : BasePool := (.leaf ⟨((8339, 3752, 4060), (1400,
    5675,
    -8120), (-5348,
    7336, 4205)), 2, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0387 : BasePool := (.node gPool8p46_pool46_part_0385
    gPool8p46_pool46_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0388 : BasePool := (.node gPool8p46_pool46_part_0384
    gPool8p46_pool46_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0389 : BasePool := (.leaf ⟨((1723, -9836, 620), (-836,
    -773,
    -9940),
    (9820, 1660, -955)), 2, 1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0390 : BasePool := (.leaf ⟨((1165, -5180, 8480), (-8252,
    -5261, -2080),
    (5536, -6752, -4885)), 2, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0391 : BasePool := (.node gPool8p46_pool46_part_0389
    gPool8p46_pool46_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0392 : BasePool := (.leaf ⟨((-2677, 7064, -6560), (-8536,
    1427,
    5020), (4480, 6940, 5645)), 2, 1, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0393 : BasePool := (.leaf ⟨((9611, 2048, -1880), (-1760,
    -755, -9820),
    (-2152, 9764, -365)), 2, 1, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0394 : BasePool := (.node gPool8p46_pool46_part_0392
    gPool8p46_pool46_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0395 : BasePool := (.node gPool8p46_pool46_part_0391
    gPool8p46_pool46_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0396 : BasePool := (.node gPool8p46_pool46_part_0388
    gPool8p46_pool46_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0397 : BasePool := (.leaf ⟨((-5621, 8272, -280),
    (6160, 3955, -6820), (-5528, -4004, -7315)), 2, 1, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0398 : BasePool := (.leaf ⟨((499, -9968, -700),
    (-6160, 245, -7880), (7868, 824, -6125)), 2, 1, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0399 : BasePool := (.node gPool8p46_pool46_part_0397
    gPool8p46_pool46_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0400 : BasePool := (.leaf ⟨((2989, -9548, -40),
    (-8780, -2765, 3920), (-3752, -1136, -9205)), 2, 1, 24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0401 : BasePool := (.leaf ⟨((1477, -9860, 836),
    (6380, 1595, 7540), (-7564, -580, 6523)), 2, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0402 : BasePool := (.node gPool8p46_pool46_part_0400
    gPool8p46_pool46_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0403 : BasePool := (.node gPool8p46_pool46_part_0399
    gPool8p46_pool46_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0404 : BasePool := (.leaf ⟨((1301, 9920,
    -32), (-8768, 1165, 4676), (4640, -580, 8845)), 2, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0405 : BasePool := (.leaf ⟨((389, -8380, 5452),
    (-1652, -5435, -8236), (9860, -580, -1595)), 2, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0406 : BasePool := (.node gPool8p46_pool46_part_0404
    gPool8p46_pool46_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0407 : BasePool := (.leaf ⟨((403, 9160, 4004),
    (-4360, -3445, 8320), (8996, -2080, 3853)), 2, 2, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0408 : BasePool := (.leaf ⟨((9205, 2320, -3160),
    (2384, -9715, -188), (-3112, -580, -9491)), 2, 2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0409 : BasePool := (.node gPool8p46_pool46_part_0407
    gPool8p46_pool46_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0410 : BasePool := (.node gPool8p46_pool46_part_0406
    gPool8p46_pool46_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0411 : BasePool := (.node gPool8p46_pool46_part_0403
    gPool8p46_pool46_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0412 : BasePool := (.node gPool8p46_pool46_part_0396
    gPool8p46_pool46_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0413 : BasePool := (.leaf ⟨((-4843, 4640, -7424), (-1760,
    7795, 6020), (8576, 4220, -2957)), 2, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0414 : BasePool := (.leaf ⟨((7301, 5180, 4468), (532,
    6085,
    -7924), (-6820, 6020, 4165)), 2, 2, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0415 : BasePool := (.node gPool8p46_pool46_part_0413
    gPool8p46_pool46_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0416 : BasePool := (.leaf ⟨((-493, -580, 9976), (6020,
    7955,
    760), (-7976, 6040, -43)), 2, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0417 : BasePool := (.leaf ⟨((-595, -9880, -1460), (-1256,
    1525, -9808), (9908, -400, -1331)), 2, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0418 : BasePool := (.node gPool8p46_pool46_part_0416
    gPool8p46_pool46_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0419 : BasePool := (.node gPool8p46_pool46_part_0415
    gPool8p46_pool46_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0420 : BasePool := (.leaf ⟨((-1675, 8120, -5600), (4984,
    -4205, -7588), (-8512, -4060, -3341)), 2, 2, 20,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0421 : BasePool := (.leaf ⟨((5611, -8240, 848), (7952,
    5645,
    2236), (-2320, -580, 9715)), 2, 2, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0422 : BasePool := (.node gPool8p46_pool46_part_0420
    gPool8p46_pool46_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0423 : BasePool := (.leaf ⟨((-1525, 4880, -8600), (7664,
    -4915, -4148), (-6248, -7220, -2989)), 2, 2, 20,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0424 : BasePool := (.leaf ⟨((-6157, -6160, 4924), (-400,
    -5995, -8000), (7876, -5120, 3443)), 2, 2, 21,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0425 : BasePool := (.node gPool8p46_pool46_part_0423
    gPool8p46_pool46_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0426 : BasePool := (.node gPool8p46_pool46_part_0422
    gPool8p46_pool46_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0427 : BasePool := (.node gPool8p46_pool46_part_0419
    gPool8p46_pool46_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0428 : BasePool := (.leaf ⟨((-4717, -5020, -7256), (1180,
    7795, -6160), (8744,
    -3760, -3083)), 2, 2, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0429 : BasePool := (.leaf ⟨((-4781, -7880, -3892), (392,
    4235, -9056), (8780,
    -4480, -1715)), 2, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0430 : BasePool := (.node gPool8p46_pool46_part_0428
    gPool8p46_pool46_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0431 : BasePool := (.leaf ⟨((-5165, -6380, 5720), (8404,
    -5075, 1928),
    (1672, 5800, 7979)), 2, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0432 : BasePool := (.leaf ⟨((2827, 9160, 2864), (9400,
    -3245, 1100), (1936,
    2380, -9523)), 2, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0433 : BasePool := (.node gPool8p46_pool46_part_0431
    gPool8p46_pool46_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0434 : BasePool := (.node gPool8p46_pool46_part_0430
    gPool8p46_pool46_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0435 : BasePool := (.leaf ⟨((7435, 2320, -6280), (4304,
    -8845, 1828),
    (-5128, -4060, -7571)), 2, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0436 : BasePool := (.leaf ⟨((2555, 8780, 4060), (4676,
    2555,
    -8468), (-8468,
    4060, -3451)), 2, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0437 : BasePool := (.node gPool8p46_pool46_part_0435
    gPool8p46_pool46_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0438 : BasePool := (.leaf ⟨((9515, 3080, 280), (1624,
    -4205,
    -8932), (-2632,
    8540, -4499)), 2, 3, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0439 : BasePool := (.leaf ⟨((1925, 9380, -2900), (-4076,
    -1925, -8932), (-8932,
    2900, 3451)), 2, 3, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0440 : BasePool := (.node gPool8p46_pool46_part_0438
    gPool8p46_pool46_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0441 : BasePool := (.node gPool8p46_pool46_part_0437
    gPool8p46_pool46_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0442 : BasePool := (.node gPool8p46_pool46_part_0434
    gPool8p46_pool46_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0443 : BasePool := (.node gPool8p46_pool46_part_0427
    gPool8p46_pool46_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0444 : BasePool := (.node gPool8p46_pool46_part_0412
    gPool8p46_pool46_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0445 : BasePool := (.leaf ⟨((4805, -7780,
    4060), (8044, 5755, 1508), (-3508, 2540, 9019)), 2, 3, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0446 : BasePool := (.leaf ⟨((-3725, 4000, -8380),
    (-9248, -2411, 2960), (-836, 8848, 4595)), 2, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0447 : BasePool := (.node gPool8p46_pool46_part_0445
    gPool8p46_pool46_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0448 : BasePool := (.leaf ⟨((9467, 1844, -2660),
    (-3044, 7867, -5380), (1100, 5900, 8005)), 2, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0449 : BasePool := (.leaf ⟨((7301, 2132, -6500), (-6500,
    5125, -5620), (2132, 8324, 5125)), 2, 4, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0450 : BasePool := (.node gPool8p46_pool46_part_0448
    gPool8p46_pool46_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0451 : BasePool := (.node gPool8p46_pool46_part_0447
    gPool8p46_pool46_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0452 : BasePool := (.leaf ⟨((8437, 784, -5320),
    (-784, -9613, -2660), (-5320, 2660, -8045)), 2, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0453 : BasePool := (.leaf ⟨((43, 1576, -9880), (-4024,
    -9043, -1460), (-9160, 3980, 595)), 2, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0454 : BasePool := (.node gPool8p46_pool46_part_0452
    gPool8p46_pool46_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0455 : BasePool := (.leaf ⟨((-3605, 9040, -2320),
    (9328, 3571, -580), (304, -2372, -9715)), 2, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0456 : BasePool := (.leaf ⟨((5509, 6388, -5380), (-8060,
    5755, -1420), (2188, 5116, 8315)), 2, 4, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0457 : BasePool := (.node gPool8p46_pool46_part_0455
    gPool8p46_pool46_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0458 : BasePool := (.node gPool8p46_pool46_part_0454
    gPool8p46_pool46_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0459 : BasePool := (.node gPool8p46_pool46_part_0451
    gPool8p46_pool46_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0460 : BasePool := (.leaf ⟨((-3307,
    -8224, -4640), (-9376, 3443, 580), (1120, 4540, -8845)), 2, 4, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0461 : BasePool := (.leaf ⟨((-4597, -7504,
    -4760), (1904, 4403, -8780), (8680, -4940, -595)), 2, 4, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0462 : BasePool := (.node gPool8p46_pool46_part_0460
    gPool8p46_pool46_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0463 : BasePool := (.leaf ⟨((-5435,
    -3620, 7580), (7052, 2939, 6460), (-4564, 8852, 955)), 2, 4, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0464 : BasePool := (.leaf ⟨((-3445, -2080,
    9160), (8320, 3853, 4004), (-4360, 8996, 403)), 2, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0465 : BasePool := (.node gPool8p46_pool46_part_0463
    gPool8p46_pool46_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0466 : BasePool := (.node gPool8p46_pool46_part_0462
    gPool8p46_pool46_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0467 : BasePool := (.leaf ⟨((3445,
    4360, -8320), (-9160, -403, -4004), (-2080, 8996, 3853)), 2, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0468 : BasePool := (.leaf ⟨((-4045, -1420,
    9040), (-3980, -8627, -3136), (8240, -4864, 2923)), 2, 5, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0469 : BasePool := (.node gPool8p46_pool46_part_0467
    gPool8p46_pool46_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0470 : BasePool := (.leaf ⟨((-955,
    8324, -5468), (-7220, 3205, 6140), (6860, 4532, 5701)), 2, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0471 : BasePool := (.leaf ⟨((7795, 5536,
    2948), (-6080, 5515, 5720), (1540, -6248, 7661)), 2, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0472 : BasePool := (.node gPool8p46_pool46_part_0470
    gPool8p46_pool46_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0473 : BasePool := (.node gPool8p46_pool46_part_0469
    gPool8p46_pool46_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0474 : BasePool := (.node gPool8p46_pool46_part_0466
    gPool8p46_pool46_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0475 : BasePool := (.node gPool8p46_pool46_part_0459
    gPool8p46_pool46_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0476 : BasePool := (.leaf ⟨((1915, -7868, 5876), (-3380,
    -6149, -7132), (9220, -620, -3835)), 2, 5, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0477 : BasePool := (.leaf ⟨((4915, 6196, 6128), (7220,
    -6835, 1120), (4880, 3872, -7829)), 2, 5, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0478 : BasePool := (.node gPool8p46_pool46_part_0476
    gPool8p46_pool46_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0479 : BasePool := (.leaf ⟨((4235, -8584, -2912), (-7880,
    -5075, 3500), (-4480, 812, -8909)), 2, 5, 20,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0480 : BasePool := (.leaf ⟨((-4205, -8120, -4060), (3080,
    2933, -9056), (8540, -5056, 1267)), 2, 5, 21,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0481 : BasePool := (.node gPool8p46_pool46_part_0479
    gPool8p46_pool46_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0482 : BasePool := (.node gPool8p46_pool46_part_0478
    gPool8p46_pool46_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0483 : BasePool := (.leaf ⟨((1555, 4792, -8644), (-5240,
    7819, 3392), (8380, 4000, 3725)),
    2, 5, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0484 : BasePool := (.leaf ⟨((-1595, -7220, 6740), (-9860,
    763, -1516), (580, -6884, -7237)), 2, 5,
    21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0485 : BasePool := (.node gPool8p46_pool46_part_0483
    gPool8p46_pool46_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0486 : BasePool := (.leaf ⟨((7795, 4144, -4708), (-4880,
    8725, -400), (3940, 2608, 8819)), 2, 5,
    22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0487 : BasePool := (.leaf ⟨((1915, -5876, 7868), (-9220,
    -3835, -620), (3380, -7132, -6149)), 2, 6, 5,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0488 : BasePool := (.node gPool8p46_pool46_part_0486
    gPool8p46_pool46_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0489 : BasePool := (.node gPool8p46_pool46_part_0485
    gPool8p46_pool46_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0490 : BasePool := (.node gPool8p46_pool46_part_0482
    gPool8p46_pool46_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0491 : BasePool := (.leaf ⟨((395, -7192, -6944), (1240,
    6931, -7108), (9920, -580,
    1165)), 2, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0492 : BasePool := (.leaf ⟨((6955, -56, -7192), (-680,
    -9965, -580), (-7160, 892, -6931)),
    2, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0493 : BasePool := (.node gPool8p46_pool46_part_0491
    gPool8p46_pool46_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0494 : BasePool := (.leaf ⟨((1915, -2828, 9404), (9820,
    571,
    -1828), (-20, 9580, 2885)), 2,
    6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0495 : BasePool := (.leaf ⟨((-6005, -7736, 2048), (6520,
    -3245, 6860), (-4640, 5452, 6989)), 2, 6, 11,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0496 : BasePool := (.node gPool8p46_pool46_part_0494
    gPool8p46_pool46_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0497 : BasePool := (.node gPool8p46_pool46_part_0493
    gPool8p46_pool46_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0498 : BasePool := (.leaf ⟨((-685, -9976, -332), (-9880,
    725, -1400), (1420, 232, -9901)),
    2, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0499 : BasePool := (.leaf ⟨((5515, 8224, -1432), (-8320,
    5555, -140), (680, 1268, 9901)), 2, 6, 19,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0500 : BasePool := (.node gPool8p46_pool46_part_0498
    gPool8p46_pool46_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0501 : BasePool := (.leaf ⟨((-2555, 2020, -9460), (9580,
    -827, -2764), (-1340, -9764, -1723)), 2, 6,
    19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0502 : BasePool := (.leaf ⟨((5611, 848, -8240), (-2320,
    9715, -580), (7952, 2236, 5645)), 3, 1, 2,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0503 : BasePool := (.node gPool8p46_pool46_part_0501
    gPool8p46_pool46_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0504 : BasePool := (.node gPool8p46_pool46_part_0500
    gPool8p46_pool46_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0505 : BasePool := (.node gPool8p46_pool46_part_0497
    gPool8p46_pool46_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0506 : BasePool := (.node gPool8p46_pool46_part_0490
    gPool8p46_pool46_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0507 : BasePool := (.node gPool8p46_pool46_part_0475
    gPool8p46_pool46_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0508 : BasePool := (.node gPool8p46_pool46_part_0444
    gPool8p46_pool46_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0509 : BasePool := (.node gPool8p46_pool46_part_0381
    gPool8p46_pool46_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p46_pool46_part_0510 : BasePool := (.node gPool8p46_pool46_part_0254
    gPool8p46_pool46_part_0509)

/-- Generated certificate root. -/
noncomputable def pool46 : BasePool := gPool8p46_pool46_part_0510

theorem pool46_ok : poolValid 23 29 dirs23 dirs29 pool46 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
