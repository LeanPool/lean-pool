/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p85 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool85` for the quad geo pool8p85 case. -/
noncomputable abbrev gPool8p85_pool85_part_0000 : BasePool := (.leaf ⟨((3661, -5840, -7252), (-8848,
    245, -4664), (2900, 8120, -5075)), 2, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0001 : BasePool := (.leaf ⟨((4045, -3980, 8240), (9076,
    595,
    -4168), (1168, 9160, 3851)), 2, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0002 : BasePool := (.node gPool8p85_pool85_part_0000
    gPool8p85_pool85_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0003 : BasePool := (.leaf ⟨((8005, -5900, 1100), (4060,
    3973,
    -8236), (4420, 7036, 5573)), 2, 5, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0004 : BasePool := (.leaf ⟨((-8005, 5972, -596), (-2660,
    -4421,
    -8572), (-5380, -6700, 5125)), 2, 6, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0005 : BasePool := (.node gPool8p85_pool85_part_0003
    gPool8p85_pool85_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0006 : BasePool := (.node gPool8p85_pool85_part_0002
    gPool8p85_pool85_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0007 : BasePool := (.leaf ⟨((3445, 8320, -4360),
    (2080, 3853, 8996), (9160, -4004, -403)), 2, 6, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0008 : BasePool := (.leaf ⟨((1675, 9352, -3136), (-9800,
    1939, 548), (1120, 2980, 9485)), 2, 6, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0009 : BasePool := (.node gPool8p85_pool85_part_0007
    gPool8p85_pool85_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0010 : BasePool := (.leaf ⟨((-5435, 8236, 1652), (580,
    -1595, 9860), (8380, 5452, 389)), 2, 6, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0011 : BasePool := (.leaf ⟨((-1133, -9820, -1544),
    (-2780,
    1805,
    -9440), (9544, -640, -2933)), 3, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0012 : BasePool := (.node gPool8p85_pool85_part_0010
    gPool8p85_pool85_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0013 : BasePool := (.node gPool8p85_pool85_part_0009
    gPool8p85_pool85_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0014 : BasePool := (.node gPool8p85_pool85_part_0006
    gPool8p85_pool85_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0015 : BasePool := (.leaf ⟨((755, -9920,
    -1060), (-6976, 235, -7168), (7132, 1280, -6899)), 3, 2, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0016 : BasePool := (.leaf ⟨((5075, 8620, 200),
    (-8236, 4915, -2848), (-2552, 1280, 9589)), 3, 2, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0017 : BasePool := (.node gPool8p85_pool85_part_0015
    gPool8p85_pool85_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0018 : BasePool := (.leaf ⟨((-755, -7132,
    6976), (-1060, -6899, -7168), (9920, -1280, -235)), 3, 6, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0019 : BasePool := (.leaf ⟨((9715, 2192, -956),
    (2320, -7669, 5992), (580, -6040, -7955)), 3, 6, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0020 : BasePool := (.node gPool8p85_pool85_part_0018
    gPool8p85_pool85_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0021 : BasePool := (.node gPool8p85_pool85_part_0017
    gPool8p85_pool85_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0022 : BasePool := (.leaf ⟨((-5435,
    3892, -7444), (580, 9019, 4292), (8380, 1900, -5125)), 2, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0023 : BasePool := (.leaf ⟨((-4045, -4204,
    8128), (-6380, -5075, -5800), (6560, -7528, -629)), 2, 5, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0024 : BasePool := (.node gPool8p85_pool85_part_0022
    gPool8p85_pool85_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0025 : BasePool := (.leaf ⟨((9541,
    1540, 2588), (-812, 9595, -2716), (-2900, 2380, 9275)), 2, 2, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0026 : BasePool := (.leaf ⟨((-5491, 2780,
    7888), (-7388, -6035, -3016), (3920, -7480, 5365)), 2, 3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0027 : BasePool := (.node gPool8p85_pool85_part_0025
    gPool8p85_pool85_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0028 : BasePool := (.node gPool8p85_pool85_part_0024
    gPool8p85_pool85_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0029 : BasePool := (.node gPool8p85_pool85_part_0021
    gPool8p85_pool85_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0030 : BasePool := (.node gPool8p85_pool85_part_0014
    gPool8p85_pool85_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0031 : BasePool := (.leaf ⟨((-9523, 2864, -1100), (1936,
    2827, -9400), (-2380, -9160, -3245)), 2, 4, 9,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0032 : BasePool := (.leaf ⟨((1427, 7064, 6940), (8536,
    2677,
    -4480), (-5020, 6560, -5645)), 2, 4, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0033 : BasePool := (.node gPool8p85_pool85_part_0031
    gPool8p85_pool85_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0034 : BasePool := (.leaf ⟨((4883, 8644, -1240), (956,
    883,
    9920), (8680, -4960, -395)), 3, 1, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0035 : BasePool := (.leaf ⟨((-7213, -1784, -6700),
    (-4984,
    -5387, 6800), (-4820, 8240, 2995)), 3, 1, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0036 : BasePool := (.node gPool8p85_pool85_part_0034
    gPool8p85_pool85_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0037 : BasePool := (.node gPool8p85_pool85_part_0033
    gPool8p85_pool85_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0038 : BasePool := (.leaf ⟨((6131, -4292, -6640), (1340,
    8845, -4480), (7792, 1856, 5995)), 3, 1,
    6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0039 : BasePool := (.leaf ⟨((-5755, -7300, 3700), (-4700,
    -755, -8800), (6700, -6800, -2995)), 2, 0, 9,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0040 : BasePool := (.node gPool8p85_pool85_part_0038
    gPool8p85_pool85_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0041 : BasePool := (.leaf ⟨((-1719, -9570, 2358), (4710,
    1305, 8730), (-8658, 2610, 4281)), 0, 2, 8,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0042 : BasePool := (.leaf ⟨((6777, 1014, -7290), (-2850,
    -8775, -3870), (-6786, 4698, -5655)), 0, 4, 21,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0043 : BasePool := (.node gPool8p85_pool85_part_0041
    gPool8p85_pool85_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0044 : BasePool := (.node gPool8p85_pool85_part_0040
    gPool8p85_pool85_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0045 : BasePool := (.node gPool8p85_pool85_part_0037
    gPool8p85_pool85_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0046 : BasePool := (.leaf ⟨((-4613, 8780, -1316), (-6820,
    -2555, 6860), (5684, 4060,
    7163)), 3, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0047 : BasePool := (.leaf ⟨((3763, -4684, -8000), (8116,
    5837, 400), (4480, -6640, 5995)),
    3, 4, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0048 : BasePool := (.node gPool8p85_pool85_part_0046
    gPool8p85_pool85_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0049 : BasePool := (.leaf ⟨((9677, -2320, 1036), (1520,
    8555, 4960), (-2036, -4640,
    8627)), 2, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0050 : BasePool := (.leaf ⟨((5911, -598, 8050), (-7498,
    3289, 5750), (-2990, -9430, 1495)),
    3, 4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0051 : BasePool := (.node gPool8p85_pool85_part_0049
    gPool8p85_pool85_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0052 : BasePool := (.node gPool8p85_pool85_part_0048
    gPool8p85_pool85_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0053 : BasePool := (.leaf ⟨((3955, 9020, 1760), (-6820,
    4165, -6020), (-6160, 1180,
    7795)), 4, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0054 : BasePool := (.leaf ⟨((365, 1880, 9820), (6520,
    7405,
    -1660), (-7580, 6460, -955)),
    2, 0, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0055 : BasePool := (.node gPool8p85_pool85_part_0053
    gPool8p85_pool85_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0056 : BasePool := (.leaf ⟨((755, 1760, 9820), (-9040,
    -4045, 1420), (4220, -8980, 1285)),
    2, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0057 : BasePool := (.leaf ⟨((2285, 8680, 4420), (-8120,
    4205, -4060), (-5380, -2660, 8005)), 4, 0,
    13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0058 : BasePool := (.node gPool8p85_pool85_part_0056
    gPool8p85_pool85_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0059 : BasePool := (.node gPool8p85_pool85_part_0055
    gPool8p85_pool85_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0060 : BasePool := (.node gPool8p85_pool85_part_0052
    gPool8p85_pool85_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0061 : BasePool := (.node gPool8p85_pool85_part_0045
    gPool8p85_pool85_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0062 : BasePool := (.node gPool8p85_pool85_part_0030
    gPool8p85_pool85_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0063 : BasePool := (.leaf ⟨((-2199, -6570, 7218), (-7470,
    5895,
    3090), (-6282, -4710, -6201)), 0, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0064 : BasePool := (.leaf ⟨((-7641, -4662, -4470), (3762,
    -8841,
    2790), (-5250, 450, 8505)), 0, 4, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0065 : BasePool := (.node gPool8p85_pool85_part_0063
    gPool8p85_pool85_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0066 : BasePool := (.leaf ⟨((5625, 6222, 5454), (6630,
    -7335,
    1530), (4950, 2754, -8247)), 0, 6, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0067 : BasePool := (.leaf ⟨((2285, -8680, -4420), (8120,
    4205,
    -4060), (5380, -2660, 8005)), 1, 0, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0068 : BasePool := (.node gPool8p85_pool85_part_0066
    gPool8p85_pool85_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0069 : BasePool := (.node gPool8p85_pool85_part_0065
    gPool8p85_pool85_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0070 : BasePool := (.leaf ⟨((9495, 2094, 2358),
    (2010, -9783, 594), (2430, -90, -9705)), 0, 6, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0071 : BasePool := (.leaf ⟨((-8775, -342, -4794), (3870,
    5415, -7470), (2850, -8406, -4617)), 0, 6, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0072 : BasePool := (.node gPool8p85_pool85_part_0070
    gPool8p85_pool85_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0073 : BasePool := (.leaf ⟨((-2885, 4180, 8620), (-20,
    -9005, 4360), (9580, 1240, 2605)), 1, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0074 : BasePool := (.leaf ⟨((1163, 584, 9920), (4616,
    8813,
    -1060), (-8800, 4700, 755)), 1, 1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0075 : BasePool := (.node gPool8p85_pool85_part_0073
    gPool8p85_pool85_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0076 : BasePool := (.node gPool8p85_pool85_part_0072
    gPool8p85_pool85_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0077 : BasePool := (.node gPool8p85_pool85_part_0069
    gPool8p85_pool85_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0078 : BasePool := (.leaf ⟨((-2411, -9248,
    -2960), (4000, -3725, 8380), (-8848, 836, 4595)), 1, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0079 : BasePool := (.leaf ⟨((1285, -4220, 8980),
    (7028, 6779, 2180), (-7004, 6028, 3835)), 1, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0080 : BasePool := (.node gPool8p85_pool85_part_0078
    gPool8p85_pool85_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0081 : BasePool := (.leaf ⟨((9019, -1508, 4060),
    (3380, 8315, -4420), (-2708, 5356, 8005)), 1, 1, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0082 : BasePool := (.leaf ⟨((-3571, 2372, -9040),
    (-580, -9715, -2320), (-9328, -304, 3605)), 1, 1, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0083 : BasePool := (.node gPool8p85_pool85_part_0081
    gPool8p85_pool85_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0084 : BasePool := (.node gPool8p85_pool85_part_0080
    gPool8p85_pool85_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0085 : BasePool := (.leaf ⟨((-4165,
    3980, 8180), (-7172, -6971, -260), (5596, -5972, 5755)), 1, 1, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0086 : BasePool := (.leaf ⟨((5125, -6500,
    5620), (2132, 7301, 6500), (-8324, -2132, 5125)), 1, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0087 : BasePool := (.node gPool8p85_pool85_part_0085
    gPool8p85_pool85_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0088 : BasePool := (.leaf ⟨((-8275, 200,
    -5620), (-5368, 2699, 8000), (1676, 9632, -2125)), 1, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0089 : BasePool := (.leaf ⟨((6989, 7148, -400),
    (6380, -5965, 4880), (3248, -3664, -8725)), 1, 4, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0090 : BasePool := (.node gPool8p85_pool85_part_0088
    gPool8p85_pool85_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0091 : BasePool := (.node gPool8p85_pool85_part_0087
    gPool8p85_pool85_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0092 : BasePool := (.node gPool8p85_pool85_part_0084
    gPool8p85_pool85_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0093 : BasePool := (.node gPool8p85_pool85_part_0077
    gPool8p85_pool85_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0094 : BasePool := (.leaf ⟨((-8917, 1256, -4360), (-3256,
    -8467, 4220), (-3160, 5180, 7955)), 1, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0095 : BasePool := (.leaf ⟨((-9715, -1180, -2080), (1508,
    3731, -9160), (1856, -9208, -3445)), 1, 4, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0096 : BasePool := (.node gPool8p85_pool85_part_0094
    gPool8p85_pool85_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0097 : BasePool := (.leaf ⟨((13, 316, 10000), (-7484,
    6637,
    -200), (-6640, -7480, 245)), 1, 4, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0098 : BasePool := (.leaf ⟨((2125, 6700, 7120), (3028,
    -7379, 6040), (9296, 872, -3595)), 1, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0099 : BasePool := (.node gPool8p85_pool85_part_0097
    gPool8p85_pool85_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0100 : BasePool := (.node gPool8p85_pool85_part_0096
    gPool8p85_pool85_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0101 : BasePool := (.leaf ⟨((-4019, 1492, 9040), (-8660,
    2605, -4280), (-2992, -9544, 245)), 1, 4, 15,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0102 : BasePool := (.leaf ⟨((-3595, -6040, -7120), (872,
    7379, -6700), (9296, -3028, -2125)), 1, 4, 19,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0103 : BasePool := (.node gPool8p85_pool85_part_0101
    gPool8p85_pool85_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0104 : BasePool := (.leaf ⟨((6931, 892, -7160), (580,
    -9965,
    -680), (-7192, 56, -6955)), 1, 4, 23,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0105 : BasePool := (.leaf ⟨((-2605, 8660, 4280), (-9580,
    -1747, -2296), (-1240, -4696, 8747)), 1, 5, 4,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0106 : BasePool := (.node gPool8p85_pool85_part_0104
    gPool8p85_pool85_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0107 : BasePool := (.node gPool8p85_pool85_part_0103
    gPool8p85_pool85_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0108 : BasePool := (.node gPool8p85_pool85_part_0100
    gPool8p85_pool85_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0109 : BasePool := (.leaf ⟨((-4805, 7780, 4060), (5620,
    -827, 8236), (6740, 6236,
    -3973)), 1, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0110 : BasePool := (.leaf ⟨((4205, 2660, -8680), (4060,
    -9107, -824), (-8120, -3176,
    -4907)), 1, 6, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0111 : BasePool := (.node gPool8p85_pool85_part_0109
    gPool8p85_pool85_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0112 : BasePool := (.leaf ⟨((-3245, 3688, 8716), (9160,
    3541, 1912), (-2380, 8600,
    -4525)), 1, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0113 : BasePool := (.leaf ⟨((4795, -140, 8780), (-548,
    -9989, 140), (8764, -548, -4795)),
    2, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0114 : BasePool := (.node gPool8p85_pool85_part_0112
    gPool8p85_pool85_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0115 : BasePool := (.node gPool8p85_pool85_part_0111
    gPool8p85_pool85_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0116 : BasePool := (.leaf ⟨((7483, 5644, 3500), (-4156,
    -133, 9100), (5180, -8260,
    2245)), 2, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0117 : BasePool := (.leaf ⟨((9709, 1960, 1412), (2312,
    -5845, -7784), (-700, 7880,
    -6125)), 2, 2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0118 : BasePool := (.node gPool8p85_pool85_part_0116
    gPool8p85_pool85_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0119 : BasePool := (.leaf ⟨((-6395, 4180, -6460), (-7676,
    -2885, 5732), (532,
    8620, 5051)), 2, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0120 : BasePool := (.leaf ⟨((5837, -400, 8116), (6640,
    5995,
    -4480), (-4684, 8000,
    3763)), 2, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0121 : BasePool := (.node gPool8p85_pool85_part_0119
    gPool8p85_pool85_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0122 : BasePool := (.node gPool8p85_pool85_part_0118
    gPool8p85_pool85_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0123 : BasePool := (.node gPool8p85_pool85_part_0115
    gPool8p85_pool85_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0124 : BasePool := (.node gPool8p85_pool85_part_0108
    gPool8p85_pool85_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0125 : BasePool := (.node gPool8p85_pool85_part_0093
    gPool8p85_pool85_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0126 : BasePool := (.node gPool8p85_pool85_part_0062
    gPool8p85_pool85_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0127 : BasePool := (.leaf ⟨((-1165, 9380,
    3280), (-3676, -3475, 8632), (9232, -200, 3851)), 2, 2, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0128 : BasePool := (.leaf ⟨((-469, 200, -9992),
    (3608, -9325, -356), (-9320, -3620, 365)), 2, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0129 : BasePool := (.node gPool8p85_pool85_part_0127
    gPool8p85_pool85_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0130 : BasePool := (.leaf ⟨((2827, 5680, 7736),
    (-4880, 7795, -3940), (-8264, -2660, 4973)), 2, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0131 : BasePool := (.leaf ⟨((-755, -1520, 9860),
    (5104, -8555, -928), (8572, 4960, 1421)), 2, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0132 : BasePool := (.node gPool8p85_pool85_part_0130
    gPool8p85_pool85_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0133 : BasePool := (.node gPool8p85_pool85_part_0129
    gPool8p85_pool85_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0134 : BasePool := (.leaf ⟨((1939, -2660,
    -9448), (-5852, -8045, 1064), (-7880, 5320, -3115)), 2, 2, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0135 : BasePool := (.leaf ⟨((2363, -340,
    -9716), (2780, 9605, 340), (9316, -2780, 2363)), 2, 2, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0136 : BasePool := (.node gPool8p85_pool85_part_0134
    gPool8p85_pool85_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0137 : BasePool := (.leaf ⟨((1595, -580,
    -9860), (7540, 6523, 836), (6380, -7564, 1477)), 2, 6, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0138 : BasePool := (.leaf ⟨((-755, -2048, 9764),
    (1760, 9611, 2152), (-9820, 1880, -365)), 2, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0139 : BasePool := (.node gPool8p85_pool85_part_0137
    gPool8p85_pool85_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0140 : BasePool := (.node gPool8p85_pool85_part_0136
    gPool8p85_pool85_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0141 : BasePool := (.node gPool8p85_pool85_part_0133
    gPool8p85_pool85_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0142 : BasePool := (.leaf ⟨((-1285, 4652, 8764), (9820,
    1861, 452), (-1420, 8660, -4805)), 2, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0143 : BasePool := (.leaf ⟨((-7669, -2192, -6040),
    (-2320,
    9715, -580), (5992, 956, -7955)), 3, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0144 : BasePool := (.node gPool8p85_pool85_part_0142
    gPool8p85_pool85_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0145 : BasePool := (.leaf ⟨((7469, 5992, 2900), (-1400,
    5675, -8120), (-6508, 5656, 5075)), 3, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0146 : BasePool := (.leaf ⟨((1133,
    9544, 2780), (1544, -2933, 9440), (9820, -640, -1805)), 3, 1, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0147 : BasePool := (.node gPool8p85_pool85_part_0145
    gPool8p85_pool85_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0148 : BasePool := (.node gPool8p85_pool85_part_0144
    gPool8p85_pool85_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0149 : BasePool := (.leaf ⟨((-1453, 6196, -7720), (-1396,
    -7853, -6040), (-9800, 200, 2005)), 3, 1, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0150 : BasePool := (.leaf ⟨((-4883, 956, 8680), (8644,
    -883,
    4960), (1240, 9920, -395)), 3, 1, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0151 : BasePool := (.node gPool8p85_pool85_part_0149
    gPool8p85_pool85_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0152 : BasePool := (.leaf ⟨((2125, -5620, -8000), (9716,
    2125, 1088), (1088, -8000, 5909)), 3, 2, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0153 : BasePool := (.leaf ⟨((1805,
    -2780, 9440), (-3364, 8845, 3248), (-9248, -3760, 661)), 3, 2, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0154 : BasePool := (.node gPool8p85_pool85_part_0152
    gPool8p85_pool85_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0155 : BasePool := (.node gPool8p85_pool85_part_0151
    gPool8p85_pool85_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0156 : BasePool := (.node gPool8p85_pool85_part_0148
    gPool8p85_pool85_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0157 : BasePool := (.node gPool8p85_pool85_part_0141
    gPool8p85_pool85_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0158 : BasePool := (.leaf ⟨((-4805, -5620, -6740), (6076,
    -7675, 2068), (-6332, -3100, 7099)), 3,
    2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0159 : BasePool := (.leaf ⟨((-8723, -4840, -764), (4360,
    -6955, -5720), (2236, -5320, 8173)), 3, 2,
    21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0160 : BasePool := (.node gPool8p85_pool85_part_0158
    gPool8p85_pool85_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0161 : BasePool := (.leaf ⟨((9037, 1760, 3916), (-1760,
    -6805, 7120), (3916, -7120, -5837)), 3,
    2, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0162 : BasePool := (.leaf ⟨((3277, 9164, 2320), (-2764,
    3277, -9040), (-9040, 2320, 3605)), 3, 4, 2,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0163 : BasePool := (.node gPool8p85_pool85_part_0161
    gPool8p85_pool85_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0164 : BasePool := (.node gPool8p85_pool85_part_0160
    gPool8p85_pool85_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0165 : BasePool := (.leaf ⟨((9101, 2332, 3440), (-3100,
    9325, 1880), (-2768, -2776, 9205)),
    3, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0166 : BasePool := (.leaf ⟨((1925, -2900, 9380), (8932,
    -3451, -2900), (4076, 8932, 1925)), 3, 4, 7,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0167 : BasePool := (.node gPool8p85_pool85_part_0165
    gPool8p85_pool85_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0168 : BasePool := (.leaf ⟨((1709, -3212, 9320), (5300,
    8275, 1880), (-8312, 4616, 3115)), 3, 4, 15,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0169 : BasePool := (.leaf ⟨((8525, -1100, 5120), (-3788,
    5459, 7480), (-3616, -8312, 4235)), 3, 4, 15,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0170 : BasePool := (.node gPool8p85_pool85_part_0168
    gPool8p85_pool85_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0171 : BasePool := (.node gPool8p85_pool85_part_0167
    gPool8p85_pool85_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0172 : BasePool := (.node gPool8p85_pool85_part_0164
    gPool8p85_pool85_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0173 : BasePool := (.leaf ⟨((77, -1136, -9940), (-1136,
    -9877, 1120), (-9940, 1120,
    -205)), 3, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0174 : BasePool := (.leaf ⟨((-1907, 176, 9820), (8624,
    -4757, 1760), (4700, 8800, 755)), 3,
    4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0175 : BasePool := (.node gPool8p85_pool85_part_0173
    gPool8p85_pool85_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0176 : BasePool := (.leaf ⟨((3221, 9472, 80), (-8000,
    2675,
    5380), (5072, -1796, 8435)), 3,
    4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0177 : BasePool := (.leaf ⟨((-2989, -4148, 8600), (-7220,
    -4915, -4880), (6248, -7664, -1525)), 3, 4,
    18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0178 : BasePool := (.node gPool8p85_pool85_part_0176
    gPool8p85_pool85_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0179 : BasePool := (.node gPool8p85_pool85_part_0175
    gPool8p85_pool85_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0180 : BasePool := (.leaf ⟨((4235, -7880, -4480), (-392,
    4781, -8780), (9056, 3892,
    1715)), 3, 4, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0181 : BasePool := (.leaf ⟨((-2797, 4696, -8380), (-4904,
    -8203, -2960), (-8260, 3280,
    4595)), 3, 4, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0182 : BasePool := (.node gPool8p85_pool85_part_0180
    gPool8p85_pool85_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0183 : BasePool := (.leaf ⟨((5965, 7148, 3664), (-6380,
    6989, -3248), (-4880,
    -400, 8725)), 3, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0184 : BasePool := (.leaf ⟨((-2245, 8260, 5180), (-9100,
    133, -4156), (-3500, -5644,
    7483)), 3, 5, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0185 : BasePool := (.node gPool8p85_pool85_part_0183
    gPool8p85_pool85_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0186 : BasePool := (.node gPool8p85_pool85_part_0182
    gPool8p85_pool85_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0187 : BasePool := (.node gPool8p85_pool85_part_0179
    gPool8p85_pool85_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0188 : BasePool := (.node gPool8p85_pool85_part_0172
    gPool8p85_pool85_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0189 : BasePool := (.node gPool8p85_pool85_part_0157
    gPool8p85_pool85_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0190 : BasePool := (.leaf ⟨((-9395, 944, -3308),
    (-2320, 5365, 8120), (2540, 8392, -4819)), 3, 5, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0191 : BasePool := (.leaf ⟨((-3955, 6160, -6820), (6160,
    -3733, -6944), (-6820, -6944, -2317)), 3, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0192 : BasePool := (.node gPool8p85_pool85_part_0190
    gPool8p85_pool85_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0193 : BasePool := (.leaf ⟨((-3955, -836, 9152),
    (9020, 1555, 4040), (-1760, 9848, 139)), 3, 5, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0194 : BasePool := (.leaf ⟨((-9485, -892, -3056), (2180,
    -8819, -4192), (-2320, -4640, 8555)), 3, 5, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0195 : BasePool := (.node gPool8p85_pool85_part_0193
    gPool8p85_pool85_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0196 : BasePool := (.node gPool8p85_pool85_part_0192
    gPool8p85_pool85_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0197 : BasePool := (.leaf ⟨((-3835, 6028,
    7004), (2180, -6779, 7028), (8980, 4220, 1285)), 3, 5, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0198 : BasePool := (.leaf ⟨((8645, 4732, 1724),
    (-4940, 7301, 4732), (980, -4940, 8645)), 3, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0199 : BasePool := (.node gPool8p85_pool85_part_0197
    gPool8p85_pool85_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0200 : BasePool := (.leaf ⟨((8845, -2320, 4060),
    (2960, -3947, -8704), (3620, 8896, -2803)), 3, 6, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0201 : BasePool := (.leaf ⟨((-4165, 3364, -8452),
    (3980, -7685, -5020), (-8180, -5452, 1861)), 3, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0202 : BasePool := (.node gPool8p85_pool85_part_0200
    gPool8p85_pool85_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0203 : BasePool := (.node gPool8p85_pool85_part_0199
    gPool8p85_pool85_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0204 : BasePool := (.node gPool8p85_pool85_part_0196
    gPool8p85_pool85_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0205 : BasePool := (.leaf ⟨((245, -2000, 9800), (5840,
    7987,
    1484), (-8120, 5684, 1363)), 3, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0206 : BasePool := (.leaf ⟨((-1805,
    6404, -7472), (-9220, 1555, 3560), (3440, 7528, 5621)), 3, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0207 : BasePool := (.node gPool8p85_pool85_part_0205
    gPool8p85_pool85_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0208 : BasePool := (.leaf ⟨((2675,
    496, -9628), (-7120, -6635, -2320), (-6500, 7472, -1421)), 3, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0209 : BasePool := (.leaf ⟨((-5365,
    -3632, -7624), (-2320, -8051, 5468), (-8120, 4700, 3475)), 3, 6, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0210 : BasePool := (.node gPool8p85_pool85_part_0208
    gPool8p85_pool85_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0211 : BasePool := (.node gPool8p85_pool85_part_0207
    gPool8p85_pool85_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0212 : BasePool := (.leaf ⟨((-3115, 1624, 9368), (-7880,
    5075, -3500), (-5320, -8468, -301)), 3, 6, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0213 : BasePool := (.leaf ⟨((389, 5452, 8380), (9860,
    -1595,
    580), (1652, 8236, -5435)), 4, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0214 : BasePool := (.node gPool8p85_pool85_part_0212
    gPool8p85_pool85_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0215 : BasePool := (.leaf ⟨((-3853, 496, 9220), (7504,
    -5653, 3440), (5380, 8240, 1805)), 4, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0216 : BasePool := (.leaf ⟨((6971, 1828, 6940), (-6700,
    5125, 5380), (-2572, -8396, 4795)), 4, 1, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0217 : BasePool := (.node gPool8p85_pool85_part_0215
    gPool8p85_pool85_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0218 : BasePool := (.node gPool8p85_pool85_part_0214
    gPool8p85_pool85_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0219 : BasePool := (.node gPool8p85_pool85_part_0211
    gPool8p85_pool85_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0220 : BasePool := (.node gPool8p85_pool85_part_0204
    gPool8p85_pool85_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0221 : BasePool := (.leaf ⟨((661, -3760, 9248), (-3248,
    -8845, -3364), (9440, -2780,
    -1805)), 4, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0222 : BasePool := (.leaf ⟨((-6989, 4640, -5452), (6752,
    6805, -2864), (2380, -5680,
    -7885)), 4, 2, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0223 : BasePool := (.node gPool8p85_pool85_part_0221
    gPool8p85_pool85_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0224 : BasePool := (.leaf ⟨((-5933, 3500, 7256), (-20,
    9005,
    -4360), (-8056,
    -2600, -5333)), 4, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0225 : BasePool := (.leaf ⟨((-7483, -6380, -1844), (1060,
    1595, -9820), (6556,
    -7540, -517)), 4, 2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0226 : BasePool := (.node gPool8p85_pool85_part_0224
    gPool8p85_pool85_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0227 : BasePool := (.node gPool8p85_pool85_part_0223
    gPool8p85_pool85_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0228 : BasePool := (.leaf ⟨((-5741, -5800, -5788), (6712,
    725,
    -7384), (4700, -8120, 3475)), 4, 2, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0229 : BasePool := (.leaf ⟨((2933, 640, 9544), (9440,
    -1805,
    -2780),
    (1544, 9820, -1133)), 4, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0230 : BasePool := (.node gPool8p85_pool85_part_0228
    gPool8p85_pool85_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0231 : BasePool := (.leaf ⟨((-5261, -2080, 8252), (-6752,
    -4885,
    -5536), (5180, -8480, 1165)), 4, 2, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0232 : BasePool := (.leaf ⟨((-4757, 1760, 8624), (8800,
    755,
    4700),
    (176, 9820, -1907)), 4, 2, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0233 : BasePool := (.node gPool8p85_pool85_part_0231
    gPool8p85_pool85_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0234 : BasePool := (.node gPool8p85_pool85_part_0230
    gPool8p85_pool85_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0235 : BasePool := (.node gPool8p85_pool85_part_0227
    gPool8p85_pool85_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0236 : BasePool := (.leaf ⟨((6125, 5800, 5380),
    (4168, -8149, 4040), (6724, -232, -7405)), 4, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0237 : BasePool := (.leaf ⟨((8075, 5800, 1120), (3352,
    -6061, 7220), (4864, -5452, -6835)), 4, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0238 : BasePool := (.node gPool8p85_pool85_part_0236
    gPool8p85_pool85_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0239 : BasePool := (.leaf ⟨((9779, 928, 1900), (-1760,
    8555, 4880), (-1172, -5104, 8525)), 4, 4, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0240 : BasePool := (.leaf ⟨((-1267, 5056, -8540), (-9056,
    2933,
    3080), (4060, 8120, 4205)), 4, 4, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0241 : BasePool := (.node gPool8p85_pool85_part_0239
    gPool8p85_pool85_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0242 : BasePool := (.node gPool8p85_pool85_part_0238
    gPool8p85_pool85_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0243 : BasePool := (.leaf ⟨((5075, -200, 8620),
    (-2552, -9589, 1280), (8236, -2848, -4915)), 4, 4, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0244 : BasePool := (.leaf ⟨((-2555, 7292, 6356),
    (6860, -3269, 6508), (6820, 6020, -4165)), 4, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0245 : BasePool := (.node gPool8p85_pool85_part_0243
    gPool8p85_pool85_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0246 : BasePool := (.leaf ⟨((5075, 1624, -8468),
    (-3880, 9205, -560), (7700, 3568, 5299)), 4, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0247 : BasePool := (.leaf ⟨((-1675, 4984, 8512), (8120,
    -4205, 4060), (5600, 7588, -3341)), 4, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0248 : BasePool := (.node gPool8p85_pool85_part_0246
    gPool8p85_pool85_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0249 : BasePool := (.node gPool8p85_pool85_part_0245
    gPool8p85_pool85_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0250 : BasePool := (.node gPool8p85_pool85_part_0242
    gPool8p85_pool85_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0251 : BasePool := (.node gPool8p85_pool85_part_0235
    gPool8p85_pool85_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0252 : BasePool := (.node gPool8p85_pool85_part_0220
    gPool8p85_pool85_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0253 : BasePool := (.node gPool8p85_pool85_part_0189
    gPool8p85_pool85_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0254 : BasePool := (.node gPool8p85_pool85_part_0126
    gPool8p85_pool85_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0255 : BasePool := (.leaf ⟨((-245, -2608, 9656), (-6640,
    -7181, -2108), (7480, -6460, -1555)), 4,
    5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0256 : BasePool := (.leaf ⟨((3245, 9160, 2380), (-9400,
    2827, 1936), (1100, -2864, 9523)), 4, 5, 24,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0257 : BasePool := (.node gPool8p85_pool85_part_0255
    gPool8p85_pool85_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0258 : BasePool := (.leaf ⟨((-5645, 2864, 7748), (80,
    -9365,
    3520), (8260, 2048, 5261)), 4, 6, 1,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0259 : BasePool := (.leaf ⟨((-2605, 1240, 9580), (4280,
    -8747, 2296), (8660, 4696, 1747)), 4, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0260 : BasePool := (.node gPool8p85_pool85_part_0258
    gPool8p85_pool85_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0261 : BasePool := (.node gPool8p85_pool85_part_0257
    gPool8p85_pool85_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0262 : BasePool := (.leaf ⟨((8845, 3364, -3248), (-3620,
    9325, -200), (2960, 1352, 9461)), 1, 5,
    13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0263 : BasePool := (.leaf ⟨((2605, -3560, 8980), (-6280,
    6443, 4376), (-7340, -6776, -557)), 1, 6, 7,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0264 : BasePool := (.node gPool8p85_pool85_part_0262
    gPool8p85_pool85_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0265 : BasePool := (.leaf ⟨((6203, 6196, 4820), (-6404,
    7547, -1460), (-4540, -2180, 8645)), 3, 4,
    5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0266 : BasePool := (.leaf ⟨((-6899, -7168, 1060), (1280,
    235, 9920), (-7132, 6976, 755)), 3, 4, 23,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0267 : BasePool := (.node gPool8p85_pool85_part_0265
    gPool8p85_pool85_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0268 : BasePool := (.node gPool8p85_pool85_part_0264
    gPool8p85_pool85_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0269 : BasePool := (.node gPool8p85_pool85_part_0261
    gPool8p85_pool85_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0270 : BasePool := (.leaf ⟨((5645, -6560, -5020), (-4480,
    2677, -8536), (6940, 7064,
    -1427)), 3, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0271 : BasePool := (.leaf ⟨((1163, -584, -9920), (-4616,
    8813, -1060), (8800, 4700,
    755)), 4, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0272 : BasePool := (.node gPool8p85_pool85_part_0270
    gPool8p85_pool85_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0273 : BasePool := (.leaf ⟨((-6835, -620, -7280), (-5228,
    7379, 4280), (5104, 6728,
    -5365)), 4, 4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0274 : BasePool := (.leaf ⟨((-2985, 2142, 9306), (-6570,
    6615, -3630), (-6930, -7194,
    -567)), 0, 5, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0275 : BasePool := (.node gPool8p85_pool85_part_0273
    gPool8p85_pool85_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0276 : BasePool := (.node gPool8p85_pool85_part_0272
    gPool8p85_pool85_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0277 : BasePool := (.leaf ⟨((3451, -8468, 4060), (8260,
    4795, 2980),
    (-4468, 2324, 8645)), 1, 4, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0278 : BasePool := (.leaf ⟨((8315, -4820, 2780), (1420,
    -2995, -9440),
    (5380, 8240, -1805)), 3, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0279 : BasePool := (.node gPool8p85_pool85_part_0277
    gPool8p85_pool85_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0280 : BasePool := (.leaf ⟨((-8275, 5620, 200), (5300,
    7675,
    3620),
    (1880, 3100, -9325)), 3, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0281 : BasePool := (.leaf ⟨((-1595, 6380, -7540), (-7220,
    -5965, -3520),
    (-6740, 4880, 5555)), 4, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0282 : BasePool := (.node gPool8p85_pool85_part_0280
    gPool8p85_pool85_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0283 : BasePool := (.node gPool8p85_pool85_part_0279
    gPool8p85_pool85_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0284 : BasePool := (.node gPool8p85_pool85_part_0276
    gPool8p85_pool85_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0285 : BasePool := (.node gPool8p85_pool85_part_0269
    gPool8p85_pool85_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0286 : BasePool := (.leaf ⟨((3245, -6860,
    6520), (9460, 2555, -2020), (-280, 6820, 7315)), 4, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0287 : BasePool := (.leaf ⟨((-6345, -162, -7734),
    (5130, -7575, -4050), (-5790, -6534, 4887)), 0, 6, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0288 : BasePool := (.node gPool8p85_pool85_part_0286
    gPool8p85_pool85_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0289 : BasePool := (.leaf ⟨((-1555, 7748,
    -6136), (8060, 4589, 3752), (5720, -4360, -6955)), 1, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0290 : BasePool := (.leaf ⟨((-9605, 2764,
    -452), (2780, 9605, -340), (340, -452, -9989)), 1, 6, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0291 : BasePool := (.node gPool8p85_pool85_part_0289
    gPool8p85_pool85_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0292 : BasePool := (.node gPool8p85_pool85_part_0288
    gPool8p85_pool85_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0293 : BasePool := (.leaf ⟨((-7795,
    -5788, -2416), (2660, -6541, 7088), (-5680, 4880, 6635)), 1, 6, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0294 : BasePool := (.leaf ⟨((-3205,
    -580, -9460), (8620, 3973, -3164), (3940, -9164, -773)), 1, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0295 : BasePool := (.node gPool8p85_pool85_part_0293
    gPool8p85_pool85_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0296 : BasePool := (.leaf ⟨((-2821, 7172, -6380), (-9460,
    -3205, 580), (-1628, 6196, 7685)), 2, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0297 : BasePool := (.leaf ⟨((-9395, 3440, -20), (3088,
    8459,
    4360), (1516, 4088, -9005)), 3, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0298 : BasePool := (.node gPool8p85_pool85_part_0296
    gPool8p85_pool85_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0299 : BasePool := (.node gPool8p85_pool85_part_0295
    gPool8p85_pool85_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0300 : BasePool := (.node gPool8p85_pool85_part_0292
    gPool8p85_pool85_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0301 : BasePool := (.leaf ⟨((1547, 304, -9880), (304,
    -9997,
    -260), (-9880, -260, -1555)), 3, 4, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0302 : BasePool := (.leaf ⟨((-7157, -1624, -6800),
    (-6824,
    -493, 7300), (-1520, 9860, -755)), 3, 4, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0303 : BasePool := (.node gPool8p85_pool85_part_0301
    gPool8p85_pool85_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0304 : BasePool := (.leaf ⟨((-595, -4940, -8680), (7028,
    5971, -3880), (7096, -6328, 3115)), 3, 4, 21,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0305 : BasePool := (.leaf ⟨((-7795, -6272, -4), (4640,
    -5771, 6728), (-4220, 5240, 7405)), 3, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0306 : BasePool := (.node gPool8p85_pool85_part_0304
    gPool8p85_pool85_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0307 : BasePool := (.node gPool8p85_pool85_part_0303
    gPool8p85_pool85_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0308 : BasePool := (.leaf ⟨((-2995, -4652, 8336), (9260,
    -3539, 1352), (2320, 8120, 5365)), 3, 6,
    18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0309 : BasePool := (.leaf ⟨((7829, 5872, 2080), (6160,
    -7795, -1180), (928, 2204, -9715)), 4, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0310 : BasePool := (.node gPool8p85_pool85_part_0308
    gPool8p85_pool85_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0311 : BasePool := (.leaf ⟨((-7501, 3532, -5600), (5300,
    8275, -1880), (3968, -4376, -8075)), 4, 1, 9,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0312 : BasePool := (.leaf ⟨((-4019, -1492, -9040), (8660,
    2605, -4280), (2992, -9544, 245)), 4, 1, 14,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0313 : BasePool := (.node gPool8p85_pool85_part_0311
    gPool8p85_pool85_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0314 : BasePool := (.node gPool8p85_pool85_part_0310
    gPool8p85_pool85_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0315 : BasePool := (.node gPool8p85_pool85_part_0307
    gPool8p85_pool85_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0316 : BasePool := (.node gPool8p85_pool85_part_0300
    gPool8p85_pool85_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0317 : BasePool := (.node gPool8p85_pool85_part_0285
    gPool8p85_pool85_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0318 : BasePool := (.leaf ⟨((2125, -6700, -7120), (-3028,
    -7379,
    6040), (-9296, 872, -3595)), 4, 1, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0319 : BasePool := (.leaf ⟨((1613, 4816, 8620), (-7216,
    -5387, 4360),
    (6740, -6920, 2605)), 4, 4, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0320 : BasePool := (.node gPool8p85_pool85_part_0318
    gPool8p85_pool85_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0321 : BasePool := (.leaf ⟨((-9275, 164, -3748), (620,
    9925,
    -1100),
    (3700, -1252, -9211)), 4, 5, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0322 : BasePool := (.leaf ⟨((1595, -2204, 9628), (7220,
    -6395, -2660),
    (6740, 7372, 571)), 4, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0323 : BasePool := (.node gPool8p85_pool85_part_0321
    gPool8p85_pool85_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0324 : BasePool := (.node gPool8p85_pool85_part_0320
    gPool8p85_pool85_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0325 : BasePool := (.leaf ⟨((-7795, 3940, -4880), (-2660,
    4973,
    8264), (5680, 7736, -2827)), 4, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0326 : BasePool := (.leaf ⟨((-4525, 4276, -7832), (-2380,
    7885,
    5680), (8600, 4432, -2549)), 4, 5, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0327 : BasePool := (.node gPool8p85_pool85_part_0325
    gPool8p85_pool85_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0328 : BasePool := (.leaf ⟨((-4045, 6796, -6128), (-1420,
    -7085, -6920), (-9040, -1928, 3829)), 4, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0329 : BasePool := (.leaf ⟨((-3115, 9448, -1064), (-7880,
    -1939, 5852), (5320, 2660, 8045)), 4, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0330 : BasePool := (.node gPool8p85_pool85_part_0328
    gPool8p85_pool85_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0331 : BasePool := (.node gPool8p85_pool85_part_0327
    gPool8p85_pool85_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0332 : BasePool := (.node gPool8p85_pool85_part_0324
    gPool8p85_pool85_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0333 : BasePool := (.leaf ⟨((-7405,
    -6728, 4), (-5240, 5771, 6272), (-4220, 4640, -7795)), 4, 6, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0334 : BasePool := (.leaf ⟨((9515, 280,
    -3080), (2632, 4499, 8540), (1624, -8932, 4205)), 4, 4, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0335 : BasePool := (.node gPool8p85_pool85_part_0333
    gPool8p85_pool85_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0336 : BasePool := (.leaf ⟨((-1555,
    -1768, -9724), (8840, -4651, -568), (-4420, -8680, 2285)), 1, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0337 : BasePool := (.leaf ⟨((5625, -6222,
    -5454), (-6630, -7335, 1530), (-4950, 2754, -8247)), 0, 6, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0338 : BasePool := (.node gPool8p85_pool85_part_0336
    gPool8p85_pool85_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0339 : BasePool := (.node gPool8p85_pool85_part_0335
    gPool8p85_pool85_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0340 : BasePool := (.leaf ⟨((-8775, 342, 4794), (-3870,
    5415, -7470), (-2850, -8406, -4617)), 0, 6, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0341 : BasePool := (.leaf ⟨((-1305, 7830, -6090), (9810,
    1929, 378), (1470, -5922, -7929)), 0, 6, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0342 : BasePool := (.node gPool8p85_pool85_part_0340
    gPool8p85_pool85_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0343 : BasePool := (.leaf ⟨((5755, 5116, 6388), (-1420,
    8315, -5380), (-8060, 2188, 5509)), 1, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0344 : BasePool := (.leaf ⟨((-5075, -8236, -2552), (620,
    2605, -9640), (8600, -5048, -811)), 3, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0345 : BasePool := (.node gPool8p85_pool85_part_0343
    gPool8p85_pool85_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0346 : BasePool := (.node gPool8p85_pool85_part_0342
    gPool8p85_pool85_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0347 : BasePool := (.node gPool8p85_pool85_part_0339
    gPool8p85_pool85_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0348 : BasePool := (.node gPool8p85_pool85_part_0332
    gPool8p85_pool85_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0349 : BasePool := (.leaf ⟨((4085, 304, 9128), (4880,
    -8525,
    -1900), (7720, 5228, -3629)),
    3, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0350 : BasePool := (.leaf ⟨((-245, -10000, -200), (9040,
    -307, 4276), (-4280, -76, 9043)), 3, 6,
    18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0351 : BasePool := (.node gPool8p85_pool85_part_0349
    gPool8p85_pool85_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0352 : BasePool := (.leaf ⟨((-2985, -2142, -9306), (6570,
    6615, -3630), (6930, -7194, -567)), 0,
    5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0353 : BasePool := (.leaf ⟨((-3245, -5900, -7400), (1100,
    -8005, 5900), (-9400, 1100, 3245)), 1, 0,
    6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0354 : BasePool := (.node gPool8p85_pool85_part_0352
    gPool8p85_pool85_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0355 : BasePool := (.node gPool8p85_pool85_part_0351
    gPool8p85_pool85_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0356 : BasePool := (.leaf ⟨((-3245, 5900, 7400), (-1100,
    -8005, 5900), (9400, 1100,
    3245)), 4, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0357 : BasePool := (.leaf ⟨((-903, 9846, 1530), (-450,
    -1575, 9870), (9954, 822, 585)), 0,
    1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0358 : BasePool := (.node gPool8p85_pool85_part_0356
    gPool8p85_pool85_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0359 : BasePool := (.leaf ⟨((3245, 6860, -6520), (-9460,
    2555, -2020), (280, 6820, 7315)), 1,
    0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0360 : BasePool := (.leaf ⟨((-6489, 2202, -7290), (-7602,
    -2439, 6030), (-450, 9450, 3255)), 0, 4, 19,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0361 : BasePool := (.node gPool8p85_pool85_part_0359
    gPool8p85_pool85_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0362 : BasePool := (.node gPool8p85_pool85_part_0358
    gPool8p85_pool85_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0363 : BasePool := (.node gPool8p85_pool85_part_0355
    gPool8p85_pool85_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0364 : BasePool := (.leaf ⟨((8627, 2036, 4640), (-1036,
    9677, -2320), (-4960, 1520,
    8555)), 1, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0365 : BasePool := (.leaf ⟨((-5075, -2900, -8120), (5012,
    -8659, -40), (-7016, -4088,
    5845)), 1, 1, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0366 : BasePool := (.node gPool8p85_pool85_part_0364
    gPool8p85_pool85_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0367 : BasePool := (.leaf ⟨((517, -1844, 9820), (6556,
    7483,
    1060), (-7540, 6380,
    1595)), 1, 1, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0368 : BasePool := (.leaf ⟨((3835, -2180, 8980), (6028,
    -6779, -4220), (7004, 7028,
    -1285)), 1, 4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0369 : BasePool := (.node gPool8p85_pool85_part_0367
    gPool8p85_pool85_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0370 : BasePool := (.node gPool8p85_pool85_part_0366
    gPool8p85_pool85_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0371 : BasePool := (.leaf ⟨((-2603, -3896, -8840),
    (-9304,
    -1453, 3380),
    (-2600, 9100, -3245)), 1, 4, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0372 : BasePool := (.leaf ⟨((235, 8704, -4928), (-1280,
    4915, 8620), (9920,
    428, 1229)), 1, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0373 : BasePool := (.node gPool8p85_pool85_part_0371
    gPool8p85_pool85_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0374 : BasePool := (.leaf ⟨((-7675, 284, -6412), (5620,
    5125, -6500), (3100,
    -8588, -4091)), 1, 6, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0375 : BasePool := (.leaf ⟨((-685, -9880, 1420), (-9976,
    725, 232), (-332, -1400,
    -9901)), 2, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0376 : BasePool := (.node gPool8p85_pool85_part_0374
    gPool8p85_pool85_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0377 : BasePool := (.node gPool8p85_pool85_part_0373
    gPool8p85_pool85_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0378 : BasePool := (.node gPool8p85_pool85_part_0370
    gPool8p85_pool85_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0379 : BasePool := (.node gPool8p85_pool85_part_0363
    gPool8p85_pool85_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0380 : BasePool := (.node gPool8p85_pool85_part_0348
    gPool8p85_pool85_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0381 : BasePool := (.node gPool8p85_pool85_part_0317
    gPool8p85_pool85_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0382 : BasePool := (.leaf ⟨((3835, -3644,
    8492), (620, 9275, 3700), (-9220, -892, 3781)), 2, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0383 : BasePool := (.leaf ⟨((-4987, 4684, -7300),
    (2884, 8837, 3700), (8180, -260, -5755)), 3, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0384 : BasePool := (.node gPool8p85_pool85_part_0382
    gPool8p85_pool85_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0385 : BasePool := (.leaf ⟨((-5261, 8252, 2080),
    (5180, 1165, 8480), (6752, 5536, -4885)), 3, 1, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0386 : BasePool := (.leaf ⟨((6667, 4760, -5744), (-7400,
    3245, -5900), (-944, 8180, 5683)), 3, 2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0387 : BasePool := (.node gPool8p85_pool85_part_0385
    gPool8p85_pool85_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0388 : BasePool := (.node gPool8p85_pool85_part_0384
    gPool8p85_pool85_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0389 : BasePool := (.leaf ⟨((5125, -5380, 6700),
    (-8396, -4795, 2572), (1828, -6940, -6971)), 3, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0390 : BasePool := (.leaf ⟨((-6835, -620, 7280),
    (-5228, 7379, -4280), (-5104, -6728, -5365)), 3, 4, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0391 : BasePool := (.node gPool8p85_pool85_part_0389
    gPool8p85_pool85_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0392 : BasePool := (.leaf ⟨((-4205, -4060,
    -8120), (2660, -9107, 3176), (-8680, -824, 4907)), 3, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0393 : BasePool := (.leaf ⟨((7675, -3268, 5524),
    (3500, 9349, 668), (-5380, 1420, 8315)), 3, 6, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0394 : BasePool := (.node gPool8p85_pool85_part_0392
    gPool8p85_pool85_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0395 : BasePool := (.node gPool8p85_pool85_part_0391
    gPool8p85_pool85_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0396 : BasePool := (.node gPool8p85_pool85_part_0388
    gPool8p85_pool85_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0397 : BasePool := (.leaf ⟨((7571, 1828, 6280), (4060,
    -8845, -2320), (5128, 4304, -7435)), 4, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0398 : BasePool := (.leaf ⟨((-9493, -2624, -1760), (2624,
    -3443, -9020), (1760, -9020, 3955)), 4, 1, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0399 : BasePool := (.node gPool8p85_pool85_part_0397
    gPool8p85_pool85_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0400 : BasePool := (.leaf ⟨((4805, 1420, -8660), (-8764,
    1285, -4652), (452, 9820, 1861)), 4, 2, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0401 : BasePool := (.leaf ⟨((-4973, -3940, 7736), (-2660,
    -7795, -5680), (8264, -4880, 2827)), 4, 2, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0402 : BasePool := (.node gPool8p85_pool85_part_0400
    gPool8p85_pool85_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0403 : BasePool := (.node gPool8p85_pool85_part_0399
    gPool8p85_pool85_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0404 : BasePool := (.leaf ⟨((4651, -1768, -8680), (8840,
    1555, 4420), (568, -9724, 2285)), 4, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0405 : BasePool := (.leaf ⟨((-3269, -6508, 6860), (6020,
    4165, 6820), (-7292, 6356, 2555)), 4, 4, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0406 : BasePool := (.node gPool8p85_pool85_part_0404
    gPool8p85_pool85_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0407 : BasePool := (.leaf ⟨((5299, -8032, -2740), (-8480,
    -4885, -2080), (332, 3424, -9395)), 4, 4, 19,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0408 : BasePool := (.leaf ⟨((-5075, 2900, 8120), (-5012,
    -8659, -40), (7016, -4088, 5845)), 4, 4, 20,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0409 : BasePool := (.node gPool8p85_pool85_part_0407
    gPool8p85_pool85_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0410 : BasePool := (.node gPool8p85_pool85_part_0406
    gPool8p85_pool85_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0411 : BasePool := (.node gPool8p85_pool85_part_0403
    gPool8p85_pool85_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0412 : BasePool := (.node gPool8p85_pool85_part_0396
    gPool8p85_pool85_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0413 : BasePool := (.leaf ⟨((5965, -3664, 7148), (4880,
    8725, 400), (-6380,
    3248, 6989)), 4, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0414 : BasePool := (.leaf ⟨((-245, -9040, 4280), (10000,
    -307, -76), (200, 4276,
    9043)), 4, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0415 : BasePool := (.node gPool8p85_pool85_part_0413
    gPool8p85_pool85_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0416 : BasePool := (.leaf ⟨((3475, 1112, -9316), (-200,
    9941, 1112), (9380, -200,
    3475)), 4, 6, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0417 : BasePool := (.leaf ⟨((9275, -2900, 2380), (2588,
    9541, 1540), (-2716, -812, 9595)),
    4, 4, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0418 : BasePool := (.node gPool8p85_pool85_part_0416
    gPool8p85_pool85_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0419 : BasePool := (.node gPool8p85_pool85_part_0415
    gPool8p85_pool85_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0420 : BasePool := (.leaf ⟨((7337, 3634, -5750), (-6670,
    2185, -7130), (-1334,
    9062, 4025)), 4, 4, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0421 : BasePool := (.leaf ⟨((1285, -4220, 8980), (-9820,
    755, 1760), (-1420, -9040,
    -4045)), 1, 0, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0422 : BasePool := (.node gPool8p85_pool85_part_0420
    gPool8p85_pool85_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0423 : BasePool := (.leaf ⟨((9901, 332, -1400), (-1420,
    685,
    -9880), (-232, 9976,
    725)), 3, 4, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0424 : BasePool := (.leaf ⟨((493, -1624, 9860), (-7624,
    -6443, -680), (6460, -7480,
    -1555)), 4, 4, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0425 : BasePool := (.node gPool8p85_pool85_part_0423
    gPool8p85_pool85_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0426 : BasePool := (.node gPool8p85_pool85_part_0422
    gPool8p85_pool85_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0427 : BasePool := (.node gPool8p85_pool85_part_0419
    gPool8p85_pool85_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0428 : BasePool := (.leaf ⟨((8809, 4738, -230), (4462,
    -8441,
    -2990), (-1610, 2530, -9545)), 1, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0429 : BasePool := (.leaf ⟨((755, -1760, -9820), (9040,
    -4045, 1420),
    (-4220, -8980, 1285)), 3, 0, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0430 : BasePool := (.node gPool8p85_pool85_part_0428
    gPool8p85_pool85_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0431 : BasePool := (.leaf ⟨((-585, -9870, -1530), (-9786,
    873,
    -1890), (1998, 1386, -9705)), 0, 4, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0432 : BasePool := (.leaf ⟨((4089, -8802, 2430), (-4698,
    -4311,
    -7710), (7830, 2010, -5895)), 0, 4, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0433 : BasePool := (.node gPool8p85_pool85_part_0431
    gPool8p85_pool85_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0434 : BasePool := (.node gPool8p85_pool85_part_0430
    gPool8p85_pool85_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0435 : BasePool := (.leaf ⟨((-3269, 6508, -6860),
    (-6020, 4165, 6820), (7292, 6356, 2555)), 1, 1, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0436 : BasePool := (.leaf ⟨((-9493, 2624, 1760), (-2624,
    -3443, -9020), (-1760, -9020, 3955)), 1, 4, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0437 : BasePool := (.node gPool8p85_pool85_part_0435
    gPool8p85_pool85_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0438 : BasePool := (.leaf ⟨((5965, 3664, -7148),
    (-4880, 8725, 400), (6380, 3248, 6989)), 1, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0439 : BasePool := (.leaf ⟨((2605, 3560, -8980), (6280,
    6443, 4376), (7340, -6776, -557)), 4, 6, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0440 : BasePool := (.node gPool8p85_pool85_part_0438
    gPool8p85_pool85_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0441 : BasePool := (.node gPool8p85_pool85_part_0437
    gPool8p85_pool85_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0442 : BasePool := (.node gPool8p85_pool85_part_0434
    gPool8p85_pool85_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0443 : BasePool := (.node gPool8p85_pool85_part_0427
    gPool8p85_pool85_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0444 : BasePool := (.node gPool8p85_pool85_part_0412
    gPool8p85_pool85_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0445 : BasePool := (.leaf ⟨((9275, 2900, -2380), (-2588,
    9541, 1540), (2716, -812, 9595)), 1, 1, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0446 : BasePool := (.leaf ⟨((-3653, -7004, 6140), (1004,
    -6853, -7220), (9260, -2020, 3205)), 2, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0447 : BasePool := (.node gPool8p85_pool85_part_0445
    gPool8p85_pool85_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0448 : BasePool := (.leaf ⟨((-3653, 7004, -6140), (-1004,
    -6853, -7220), (-9260, -2020, 3205)), 3, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0449 : BasePool := (.leaf ⟨((3835, 2180, -8980), (-6028,
    -6779, -4220), (-7004, 7028, -1285)), 4, 1, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0450 : BasePool := (.node gPool8p85_pool85_part_0448
    gPool8p85_pool85_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0451 : BasePool := (.node gPool8p85_pool85_part_0447
    gPool8p85_pool85_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0452 : BasePool := (.leaf ⟨((5755, 2540, -7780), (-7300,
    5893, -3476), (3700, 7676, 5243)), 4, 5,
    5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0453 : BasePool := (.leaf ⟨((-5771, -928, 8120), (4640,
    -8555, 2320), (6728, 5104, 5365)), 4, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0454 : BasePool := (.node gPool8p85_pool85_part_0452
    gPool8p85_pool85_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0455 : BasePool := (.leaf ⟨((725, -1400, -9880), (8120,
    -5675, 1400), (-5800, -8120, 725)), 3, 0, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0456 : BasePool := (.leaf ⟨((-245, 4280, 9040), (-8120,
    -5365, 2320), (5840, -7280, 3605)), 3, 0, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0457 : BasePool := (.node gPool8p85_pool85_part_0455
    gPool8p85_pool85_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0458 : BasePool := (.node gPool8p85_pool85_part_0454
    gPool8p85_pool85_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0459 : BasePool := (.node gPool8p85_pool85_part_0451
    gPool8p85_pool85_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0460 : BasePool := (.leaf ⟨((-1555, 9640, -2180), (-3560,
    -2605, -8980), (-9220, -620,
    3835)), 4, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0461 : BasePool := (.leaf ⟨((3245, 7540, -5720), (-7540,
    -1595, -6380), (-5720, 6380,
    5165)), 4, 0, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0462 : BasePool := (.node gPool8p85_pool85_part_0460
    gPool8p85_pool85_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0463 : BasePool := (.leaf ⟨((5895, 2430, 7710), (-4122,
    -7305, 5454), (6954, -6390,
    -3303)), 0, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0464 : BasePool := (.leaf ⟨((-1287, 3630, 9234), (5034,
    -7785, 3762), (8550, 5130,
    -825)), 0, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0465 : BasePool := (.node gPool8p85_pool85_part_0463
    gPool8p85_pool85_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0466 : BasePool := (.node gPool8p85_pool85_part_0462
    gPool8p85_pool85_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0467 : BasePool := (.leaf ⟨((-5193, 3090, 7974), (-7626,
    -5895, -2682),
    (3870, -7470, 5415)), 0, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0468 : BasePool := (.leaf ⟨((-3225, -5166, 7938), (9450,
    -2313, 2334), (630,
    8250, 5625)), 0, 6, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0469 : BasePool := (.node gPool8p85_pool85_part_0467
    gPool8p85_pool85_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0470 : BasePool := (.leaf ⟨((4819, -3308, -8120), (-2540,
    -9395, 2320),
    (-8392, 944, -5365)), 1, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0471 : BasePool := (.leaf ⟨((-6035, -2780, 7480), (-7388,
    5491, -3920),
    (-3016, -7888, -5365)), 1, 1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0472 : BasePool := (.node gPool8p85_pool85_part_0470
    gPool8p85_pool85_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0473 : BasePool := (.node gPool8p85_pool85_part_0469
    gPool8p85_pool85_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0474 : BasePool := (.node gPool8p85_pool85_part_0466
    gPool8p85_pool85_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0475 : BasePool := (.node gPool8p85_pool85_part_0459
    gPool8p85_pool85_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0476 : BasePool := (.leaf ⟨((77, 1136,
    -9940), (1136, -9877, -1120), (-9940, -1120, -205)), 1, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0477 : BasePool := (.leaf ⟨((7955, -4360,
    4220), (4088, -1291, -9040), (4484, 8912, 755)), 1, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0478 : BasePool := (.node gPool8p85_pool85_part_0476
    gPool8p85_pool85_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0479 : BasePool := (.leaf ⟨((-6835, 7220,
    -1120), (-5452, -6061, -5800), (-4864, -3352, 8075)), 1, 1, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0480 : BasePool := (.leaf ⟨((3323, -9436,
    140), (-4564, -1477, 8780), (-8260, -2980, -4795)), 1, 1, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0481 : BasePool := (.node gPool8p85_pool85_part_0479
    gPool8p85_pool85_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0482 : BasePool := (.node gPool8p85_pool85_part_0478
    gPool8p85_pool85_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0483 : BasePool := (.leaf ⟨((3923, -6136, 6860), (7064,
    -2773, -6520), (5900, 7400, 3245)), 1, 1, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0484 : BasePool := (.leaf ⟨((3643, -6476, 6700), (-4676,
    -7493, -4700), (8060, -1420, -5755)), 1, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0485 : BasePool := (.node gPool8p85_pool85_part_0483
    gPool8p85_pool85_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0486 : BasePool := (.leaf ⟨((-1453, 3896, -9100), (-9304,
    2603, 2600), (3380, 8840, 3245)), 1, 1, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0487 : BasePool := (.leaf ⟨((-8645, 4540, -2180), (-52,
    -4411, -8980), (-5036, -7748, 3835)), 1, 1, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0488 : BasePool := (.node gPool8p85_pool85_part_0486
    gPool8p85_pool85_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0489 : BasePool := (.node gPool8p85_pool85_part_0485
    gPool8p85_pool85_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0490 : BasePool := (.node gPool8p85_pool85_part_0482
    gPool8p85_pool85_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0491 : BasePool := (.leaf ⟨((7885, 2380, 5680), (-4276,
    -4525, 7832), (4432, -8600, -2549)), 1, 2,
    2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0492 : BasePool := (.leaf ⟨((-7181, 6940, -608), (4892,
    5645, 6656), (4960, 4480, -7445)), 1, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0493 : BasePool := (.node gPool8p85_pool85_part_0491
    gPool8p85_pool85_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0494 : BasePool := (.leaf ⟨((8693, -3760, 3224), (2320,
    8845, 4060), (-4376, -2780, 8557)), 1, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0495 : BasePool := (.leaf ⟨((4717, -4040, -7844), (7160,
    -3445, 6080), (-5156, -8480, 1267)), 1, 2, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0496 : BasePool := (.node gPool8p85_pool85_part_0494
    gPool8p85_pool85_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0497 : BasePool := (.node gPool8p85_pool85_part_0493
    gPool8p85_pool85_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0498 : BasePool := (.leaf ⟨((8341, 640, 5488), (5312,
    1805,
    -8284), (-1520, 9820, 1165)), 1, 2, 12,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0499 : BasePool := (.leaf ⟨((1915, 9220, -3380), (-5876,
    3835, 7132), (7868, 620, 6149)), 1, 2, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0500 : BasePool := (.node gPool8p85_pool85_part_0498
    gPool8p85_pool85_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0501 : BasePool := (.leaf ⟨((2797, 8260, -4904), (-8380,
    4595, 2960), (4696, 3280, 8203)), 1, 2, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0502 : BasePool := (.leaf ⟨((1613, 6740, -7216), (-8620,
    -2605, -4360), (-4816, 6920, 5387)), 1, 2, 23,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0503 : BasePool := (.node gPool8p85_pool85_part_0501
    gPool8p85_pool85_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0504 : BasePool := (.node gPool8p85_pool85_part_0500
    gPool8p85_pool85_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0505 : BasePool := (.node gPool8p85_pool85_part_0497
    gPool8p85_pool85_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0506 : BasePool := (.node gPool8p85_pool85_part_0490
    gPool8p85_pool85_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0507 : BasePool := (.node gPool8p85_pool85_part_0475
    gPool8p85_pool85_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0508 : BasePool := (.node gPool8p85_pool85_part_0444
    gPool8p85_pool85_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0509 : BasePool := (.node gPool8p85_pool85_part_0381
    gPool8p85_pool85_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p85_pool85_part_0510 : BasePool := (.node gPool8p85_pool85_part_0254
    gPool8p85_pool85_part_0509)

/-- Generated certificate root. -/
noncomputable def pool85 : BasePool := gPool8p85_pool85_part_0510

theorem pool85_ok : poolValid 23 29 dirs23 dirs29 pool85 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
