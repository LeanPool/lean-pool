/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p45 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool45` for the quad geo pool8p45 case. -/
noncomputable abbrev gPool8p45_pool45Part0000 : BasePool := (.leaf ⟨((-1069, -9800, -1708), (-392,
    -1675, 9856), (-9940, 1120, -205)), 3, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0001 : BasePool := (.leaf ⟨((7571, 6280, -1828), (5128,
    -7435,
    -4304), (-4060, 2320, -8845)), 3, 3, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0002 : BasePool := (.node gPool8p45_pool45Part0000
    gPool8p45_pool45Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0003 : BasePool := (.leaf ⟨((-3259, -3500, -8788),
    (-4388,
    -7675, 4684), (-8380, 5380, 965)), 3, 3, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0004 : BasePool := (.leaf ⟨((-5683, -5900, 5744), (-8180,
    3245,
    -4760), (944, -7400, -6667)), 3, 3, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0005 : BasePool := (.node gPool8p45_pool45Part0003
    gPool8p45_pool45Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0006 : BasePool := (.node gPool8p45_pool45Part0002
    gPool8p45_pool45Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0007 : BasePool := (.leaf ⟨((-4235, 7880, 4480),
    (-8584, -5075, 812), (2912, -3500, 8909)), 3, 3, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0008 : BasePool := (.leaf ⟨((-4589, -4360, -7748),
    (-3752, -6955, 6136), (-8060, 5720, 1555)), 3, 3, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0009 : BasePool := (.node gPool8p45_pool45Part0007
    gPool8p45_pool45Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0010 : BasePool := (.leaf ⟨((1675, 9800,
    1120), (392, 1069, -9940), (-9856, 1708, -205)), 3, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0011 : BasePool := (.leaf ⟨((8837, 2884, -3700),
    (4684, -4987, 7300), (260, -8180, -5755)), 3, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0012 : BasePool := (.node gPool8p45_pool45Part0010
    gPool8p45_pool45Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0013 : BasePool := (.node gPool8p45_pool45Part0009
    gPool8p45_pool45Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0014 : BasePool := (.node gPool8p45_pool45Part0006
    gPool8p45_pool45Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0015 : BasePool := (.leaf ⟨((8315, 5380, -1420), (2188,
    -5509, -8060), (-5116, 6388, -5755)), 3, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0016 : BasePool := (.leaf ⟨((9227, 3664, -1240), (2864,
    -8627, -4180), (-2600, 3500, -9005)), 3, 4, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0017 : BasePool := (.node gPool8p45_pool45Part0015
    gPool8p45_pool45Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0018 : BasePool := (.leaf ⟨((773, -3164, -9460), (-9164,
    -3973, 580), (-3940, 8620, -3205)), 3, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0019 : BasePool := (.leaf ⟨((6643, 4676, -5840), (-1724,
    -6643, -7280), (-7280, 5840, -3605)), 3, 4, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0020 : BasePool := (.node gPool8p45_pool45Part0018
    gPool8p45_pool45Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0021 : BasePool := (.node gPool8p45_pool45Part0017
    gPool8p45_pool45Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0022 : BasePool := (.leaf ⟨((2803, -9604, -80), (-9596,
    -2797, -440), (400, 200, -9995)), 3, 4, 14,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0023 : BasePool := (.leaf ⟨((-5261, 7748, 3520), (-8260,
    -5645, 80), (2048, -2864, 9365)), 3, 4, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0024 : BasePool := (.node gPool8p45_pool45Part0022
    gPool8p45_pool45Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0025 : BasePool := (.leaf ⟨((-5653, 7504, 3440), (496,
    -3853, 9220), (8240, 5380, 1805)), 3, 4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0026 : BasePool := (.leaf ⟨((-9491, -3112, 580), (-3160,
    9205, -2320), (188, -2384, -9715)), 3, 4, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0027 : BasePool := (.node gPool8p45_pool45Part0025
    gPool8p45_pool45Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0028 : BasePool := (.node gPool8p45_pool45Part0024
    gPool8p45_pool45Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0029 : BasePool := (.node gPool8p45_pool45Part0021
    gPool8p45_pool45Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0030 : BasePool := (.node gPool8p45_pool45Part0014
    gPool8p45_pool45Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0031 : BasePool := (.leaf ⟨((-883, 8644, -4960), (956,
    -4883, -8680), (-9920, -1240,
    -395)), 3, 4, 24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0032 : BasePool := (.leaf ⟨((-7685, -5452, 3364), (5020,
    -1861, 8452), (-3980, 8180,
    4165)), 3, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0033 : BasePool := (.node gPool8p45_pool45Part0031
    gPool8p45_pool45Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0034 : BasePool := (.leaf ⟨((4805, 8044, -3508), (-7780,
    5755, 2540), (4060, 1508,
    9019)), 3, 5, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0035 : BasePool := (.leaf ⟨((5515, -5536, -6248), (-6080,
    -7795, 1540), (-5720, 2948,
    -7661)), 3, 5, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0036 : BasePool := (.node gPool8p45_pool45Part0034
    gPool8p45_pool45Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0037 : BasePool := (.node gPool8p45_pool45Part0033
    gPool8p45_pool45Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0038 : BasePool := (.leaf ⟨((-9205, -560, -3880), (-560,
    -9613, 2716),
    (-3880, 2716, 8813)), 3, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0039 : BasePool := (.leaf ⟨((7675, 6404, -428), (-6380,
    7685, 580), (700,
    -172, 9979)), 3, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0040 : BasePool := (.node gPool8p45_pool45Part0038
    gPool8p45_pool45Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0041 : BasePool := (.leaf ⟨((-725, -9976, 232), (-9880,
    685,
    -1420), (1400,
    -332, -9901)), 3, 5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0042 : BasePool := (.leaf ⟨((-205, 5068, 8624), (6860,
    6349,
    -3568), (-7280, 5840,
    -3605)), 3, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0043 : BasePool := (.node gPool8p45_pool45Part0041
    gPool8p45_pool45Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0044 : BasePool := (.node gPool8p45_pool45Part0040
    gPool8p45_pool45Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0045 : BasePool := (.node gPool8p45_pool45Part0037
    gPool8p45_pool45Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0046 : BasePool := (.leaf ⟨((1235, -8492, 5144), (-4820,
    4019,
    7792), (-8680, -3440, -3595)), 3, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0047 : BasePool := (.leaf ⟨((-9365, -2992, -1856),
    (-3280,
    9331,
    1508), (1280, 2020, -9715)), 3, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0048 : BasePool := (.node gPool8p45_pool45Part0046
    gPool8p45_pool45Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0049 : BasePool := (.leaf ⟨((2995, -8404, 4528), (4820,
    -2765,
    -8320), (8240, 4672, 3221)), 3, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0050 : BasePool := (.leaf ⟨((-5995, -8000, -400), (-4480,
    3763,
    -8116), (6640, -4684, -5837)), 3, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0051 : BasePool := (.node gPool8p45_pool45Part0049
    gPool8p45_pool45Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0052 : BasePool := (.node gPool8p45_pool45Part0048
    gPool8p45_pool45Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0053 : BasePool := (.leaf ⟨((8525, 3436, -3952),
    (620, 6835, 7280), (5200, -6448, 5611)), 3, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0054 : BasePool := (.leaf ⟨((-1555, -5372, -8296), (9860,
    -1421, -928), (-680, -8320, 5515)), 3, 5, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0055 : BasePool := (.node gPool8p45_pool45Part0053
    gPool8p45_pool45Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0056 : BasePool := (.leaf ⟨((-4085, 9104, -728),
    (-7120, -2675, 6500), (5720, 3172, 7571)), 3, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0057 : BasePool := (.leaf ⟨((365, 9976, 668), (-1880,
    725, -9800), (-9820, 232, 1901)), 3, 5, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0058 : BasePool := (.node gPool8p45_pool45Part0056
    gPool8p45_pool45Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0059 : BasePool := (.node gPool8p45_pool45Part0055
    gPool8p45_pool45Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0060 : BasePool := (.node gPool8p45_pool45Part0052
    gPool8p45_pool45Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0061 : BasePool := (.node gPool8p45_pool45Part0045
    gPool8p45_pool45Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0062 : BasePool := (.node gPool8p45_pool45Part0030
    gPool8p45_pool45Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0063 : BasePool := (.leaf ⟨((2555, 9580, 1340), (-2020,
    -827, 9764), (9460, -2764, 1723)), 3, 5, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0064 : BasePool := (.leaf ⟨((-6005, -7624, -2432),
    (-6280,
    2605, 7340), (-4960, 5932, -6349)), 3, 5, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0065 : BasePool := (.node gPool8p45_pool45Part0063
    gPool8p45_pool45Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0066 : BasePool := (.leaf ⟨((8645, 4060, -2980), (-980,
    7163, 6916), (4940, -5684, 6587)), 3, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0067 : BasePool := (.leaf ⟨((7435, 6416, 1912), (-1520,
    -1165, 9820), (6520, -7588, 109)), 3, 6, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0068 : BasePool := (.node gPool8p45_pool45Part0066
    gPool8p45_pool45Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0069 : BasePool := (.node gPool8p45_pool45Part0065
    gPool8p45_pool45Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0070 : BasePool := (.leaf ⟨((5645, 2236, 7952), (-580,
    9715,
    -2320), (-8240, 848, 5611)), 3, 6, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0071 : BasePool := (.leaf ⟨((-5125, -8324, 2132), (-5620,
    5125, 6500), (-6500, 2132, -7301)), 3, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0072 : BasePool := (.node gPool8p45_pool45Part0070
    gPool8p45_pool45Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0073 : BasePool := (.leaf ⟨((-7885, -5972, -1504), (-980,
    3629, -9272), (6080, -7160, -3445)), 3, 6, 19,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0074 : BasePool := (.leaf ⟨((9965, 196, 872), (-580,
    8845,
    4640), (-680, -4672, 8821)), 3, 6, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0075 : BasePool := (.node gPool8p45_pool45Part0073
    gPool8p45_pool45Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0076 : BasePool := (.node gPool8p45_pool45Part0072
    gPool8p45_pool45Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0077 : BasePool := (.node gPool8p45_pool45Part0069
    gPool8p45_pool45Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0078 : BasePool := (.leaf ⟨((965, -9332, 3476), (9020,
    2299,
    3668), (-4220, 2780, 8635)), 3,
    6, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0079 : BasePool := (.leaf ⟨((-3725, 8228, -4304), (-7900,
    -371, 6128), (4880, 5680, 6635)), 3, 6, 21,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0080 : BasePool := (.node gPool8p45_pool45Part0078
    gPool8p45_pool45Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0081 : BasePool := (.leaf ⟨((-5755, 5596, 5972), (-8180,
    -4165, -3980), (260, -7172, 6971)), 3, 6,
    21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0082 : BasePool := (.leaf ⟨((-4045, 8128, -4204), (6560,
    -629, -7528), (-6380, -5800, -5075)), 3, 6, 24,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0083 : BasePool := (.node gPool8p45_pool45Part0081
    gPool8p45_pool45Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0084 : BasePool := (.node gPool8p45_pool45Part0080
    gPool8p45_pool45Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0085 : BasePool := (.leaf ⟨((4595, -4640, -7580), (-4928,
    5771, -6520), (7396, 6728, 365)),
    4, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0086 : BasePool := (.leaf ⟨((8389, 3452, 4220), (4820,
    -8315, -2780), (2548, 4364, -8635)), 4, 1, 8,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0087 : BasePool := (.node gPool8p45_pool45Part0085
    gPool8p45_pool45Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0088 : BasePool := (.leaf ⟨((5837, 8116, 400), (-4684,
    3763,
    -8000), (-6640, 4480, 5995)), 4, 1, 10,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0089 : BasePool := (.leaf ⟨((-9589, -2552, -1280), (-200,
    5075, -8620), (2848, -8236, -4915)), 4, 1, 12,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0090 : BasePool := (.node gPool8p45_pool45Part0088
    gPool8p45_pool45Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0091 : BasePool := (.node gPool8p45_pool45Part0087
    gPool8p45_pool45Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0092 : BasePool := (.node gPool8p45_pool45Part0084
    gPool8p45_pool45Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0093 : BasePool := (.node gPool8p45_pool45Part0077
    gPool8p45_pool45Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0094 : BasePool := (.leaf ⟨((-5933, 7256, 3500), (-8056,
    -5333, -2600), (-20,
    -4360, 9005)), 4, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0095 : BasePool := (.leaf ⟨((-7181, -2608, -6460), (6640,
    245, -7480), (2108, -9656,
    1555)), 4, 1, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0096 : BasePool := (.node gPool8p45_pool45Part0094
    gPool8p45_pool45Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0097 : BasePool := (.leaf ⟨((-2555, 6860, -6820), (7292,
    -3269, -6020), (-6356,
    -6508, -4165)), 4, 1, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0098 : BasePool := (.leaf ⟨((2245, 2660, 9380), (812,
    9541,
    -2900), (-9716, 1412,
    1925)), 4, 1, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0099 : BasePool := (.node gPool8p45_pool45Part0097
    gPool8p45_pool45Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0100 : BasePool := (.node gPool8p45_pool45Part0096
    gPool8p45_pool45Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0101 : BasePool := (.leaf ⟨((-5933, -8044, 440), (-7444,
    5683, 3520),
    (-3080, 1760, -9355)), 4, 1, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0102 : BasePool := (.leaf ⟨((-5381, -1708, -8260), (6020,
    6085, -5180),
    (5908, -7756, -2245)), 4, 1, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0103 : BasePool := (.node gPool8p45_pool45Part0101
    gPool8p45_pool45Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0104 : BasePool := (.leaf ⟨((1525, 4880, 8600), (-8144,
    5555,
    -1708), (-5608, -6740, 4819)), 4, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0105 : BasePool := (.leaf ⟨((8683, 3920, 3056), (-4880,
    5555, 6740),
    (944, -7340, 6733)), 4, 3, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0106 : BasePool := (.node gPool8p45_pool45Part0104
    gPool8p45_pool45Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0107 : BasePool := (.node gPool8p45_pool45Part0103
    gPool8p45_pool45Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0108 : BasePool := (.node gPool8p45_pool45Part0100
    gPool8p45_pool45Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0109 : BasePool := (.leaf ⟨((-3451, 8260, 4468),
    (8468, 4795, -2324), (-4060, 2980, -8645)), 4, 3, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0110 : BasePool := (.leaf ⟨((-7237, 580, -6884), (6740,
    -1595, -7220), (-1516, -9860, 763)), 4, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0111 : BasePool := (.node gPool8p45_pool45Part0109
    gPool8p45_pool45Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0112 : BasePool := (.leaf ⟨((-6989, -7120, -748),
    (3248, -4085, 8536), (-6380, 5720, 5165)), 4, 3, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0113 : BasePool := (.leaf ⟨((1267, 6080, 7844), (-8480,
    -3445, 4040), (5156, -7160, 4717)), 4, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0114 : BasePool := (.node gPool8p45_pool45Part0112
    gPool8p45_pool45Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0115 : BasePool := (.node gPool8p45_pool45Part0111
    gPool8p45_pool45Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0116 : BasePool := (.leaf ⟨((-2939, 3620,
    8852), (-7052, 5435, -4564), (-6460, -7580, 955)), 4, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0117 : BasePool := (.leaf ⟨((-4909, -7700,
    -4088), (-812, 5075, -8584), (8680, -3880, -3115)), 4, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0118 : BasePool := (.node gPool8p45_pool45Part0116
    gPool8p45_pool45Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0119 : BasePool := (.leaf ⟨((4045,
    3980, 8240), (-9076, 595, 4168), (1168, -9160, 3851)), 4, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0120 : BasePool := (.leaf ⟨((-8819, -400,
    -4708), (-2608, 8725, 4144), (3940, 4880, -7795)), 4, 3, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0121 : BasePool := (.node gPool8p45_pool45Part0119
    gPool8p45_pool45Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0122 : BasePool := (.node gPool8p45_pool45Part0118
    gPool8p45_pool45Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0123 : BasePool := (.node gPool8p45_pool45Part0115
    gPool8p45_pool45Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0124 : BasePool := (.node gPool8p45_pool45Part0108
    gPool8p45_pool45Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0125 : BasePool := (.node gPool8p45_pool45Part0093
    gPool8p45_pool45Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0126 : BasePool := (.node gPool8p45_pool45Part0062
    gPool8p45_pool45Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0127 : BasePool := (.leaf ⟨((1163, -9920, -584), (-8800,
    -755, -4700), (4616, 1060, -8813)),
    4, 3, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0128 : BasePool := (.leaf ⟨((8819, 3940, 2608), (-4708,
    7795, 4144), (-400, -4880, 8725)), 4, 3,
    24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0129 : BasePool := (.node gPool8p45_pool45Part0127
    gPool8p45_pool45Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0130 : BasePool := (.leaf ⟨((-5365, -7280, -4280),
    (-7888,
    2509, 5620), (-3016, 6388, -7085)),
    4, 4, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0131 : BasePool := (.leaf ⟨((-5771, 6728, 4640), (6520,
    365,
    7580), (4928, 7396, -4595)), 4, 4, 6,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0132 : BasePool := (.node gPool8p45_pool45Part0130
    gPool8p45_pool45Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0133 : BasePool := (.node gPool8p45_pool45Part0129
    gPool8p45_pool45Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0134 : BasePool := (.leaf ⟨((-1165, 9820, -1520), (7588,
    -109, -6520), (-6416, -1912,
    -7435)), 4, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0135 : BasePool := (.leaf ⟨((1019, 508, 9940), (-1100,
    -9925, 620), (9892, -1156, -955)),
    4, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0136 : BasePool := (.node gPool8p45_pool45Part0134
    gPool8p45_pool45Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0137 : BasePool := (.leaf ⟨((9541, 812, 2900), (2660,
    2245,
    -9380), (-1412, 9716, 1925)),
    4, 4, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0138 : BasePool := (.leaf ⟨((8813, 2716, 3880), (-2716,
    9613, -560), (-3880, -560, 9205)), 4, 4,
    12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0139 : BasePool := (.node gPool8p45_pool45Part0137
    gPool8p45_pool45Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0140 : BasePool := (.node gPool8p45_pool45Part0136
    gPool8p45_pool45Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0141 : BasePool := (.node gPool8p45_pool45Part0133
    gPool8p45_pool45Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0142 : BasePool := (.leaf ⟨((-2821, -7172, -6380), (9460,
    -3205, -580), (-1628,
    -6196, 7685)), 4, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0143 : BasePool := (.leaf ⟨((9611, 2152, -1760), (-1880,
    365, -9820), (-2048, 9764,
    755)), 4, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0144 : BasePool := (.node gPool8p45_pool45Part0142
    gPool8p45_pool45Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0145 : BasePool := (.leaf ⟨((1547, 304, 9880), (304,
    -9997,
    260), (9880, 260,
    -1555)), 4, 4, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0146 : BasePool := (.leaf ⟨((5701, 4532, 6860), (-6140,
    -3205, 7220), (5468, -8324,
    955)), 4, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0147 : BasePool := (.node gPool8p45_pool45Part0145
    gPool8p45_pool45Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0148 : BasePool := (.node gPool8p45_pool45Part0144
    gPool8p45_pool45Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0149 : BasePool := (.leaf ⟨((-3115, 6328, 7096), (3880,
    -5971, 7028),
    (8680, 4940, -595)), 4, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0150 : BasePool := (.leaf ⟨((-3725, 9248, 836), (-4000,
    -2411, 8848), (8380,
    2960, 4595)), 4, 6, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0151 : BasePool := (.node gPool8p45_pool45Part0149
    gPool8p45_pool45Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0152 : BasePool := (.leaf ⟨((-5435, -3892, -7444), (-580,
    9019, -4292),
    (8380, -1900, -5125)), 4, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0153 : BasePool := (.leaf ⟨((-9365, -2992, 1856), (-3280,
    9331, -1508),
    (-1280, -2020, -9715)), 4, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0154 : BasePool := (.node gPool8p45_pool45Part0152
    gPool8p45_pool45Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0155 : BasePool := (.node gPool8p45_pool45Part0151
    gPool8p45_pool45Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0156 : BasePool := (.node gPool8p45_pool45Part0148
    gPool8p45_pool45Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0157 : BasePool := (.node gPool8p45_pool45Part0141
    gPool8p45_pool45Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0158 : BasePool := (.leaf ⟨((2995, -8404,
    -4528), (4820, -2765, 8320), (-8240, -4672, 3221)), 4, 6, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0159 : BasePool := (.leaf ⟨((6125, 6724, 4168),
    (5380, -7405, 4040), (5800, -232, -8149)), 4, 6, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0160 : BasePool := (.node gPool8p45_pool45Part0158
    gPool8p45_pool45Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0161 : BasePool := (.leaf ⟨((1165, -3676,
    -9232), (9380, 3475, -200), (3280, -8632, 3851)), 4, 6, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0162 : BasePool := (.leaf ⟨((-4595, -3280,
    -8260), (2960, 8203, -4904), (8380, -4696, -2797)), 4, 6, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0163 : BasePool := (.node gPool8p45_pool45Part0161
    gPool8p45_pool45Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0164 : BasePool := (.node gPool8p45_pool45Part0160
    gPool8p45_pool45Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0165 : BasePool := (.leaf ⟨((-725, 9512, -3016), (1400,
    3091, 9412), (9880, 260, -1555)), 4, 6, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0166 : BasePool := (.leaf ⟨((1675,
    -3136, -9352), (1120, 9485, -2980), (9800, -548, 1939)), 4, 6, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0167 : BasePool := (.node gPool8p45_pool45Part0165
    gPool8p45_pool45Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0168 : BasePool := (.leaf ⟨((8315, 5356, -1508), (4420,
    -8005, -4060), (-3380, 2708, -9019)), 4, 6, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0169 : BasePool := (.leaf ⟨((-205, -7280, -6860), (7280,
    4597, -5096), (6860, -5096, 5203)), 4, 6, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0170 : BasePool := (.node gPool8p45_pool45Part0168
    gPool8p45_pool45Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0171 : BasePool := (.node gPool8p45_pool45Part0167
    gPool8p45_pool45Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0172 : BasePool := (.node gPool8p45_pool45Part0164
    gPool8p45_pool45Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0173 : BasePool := (.leaf ⟨((1081, 9890, -1058), (8050,
    -1495, -5750), (-5842, -230, -8119)), 3, 3,
    0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0174 : BasePool := (.leaf ⟨((-9495, -2610, 1770), (-1470,
    -1305, -9810), (2790, -9570, 855)), 0, 0, 24,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0175 : BasePool := (.node gPool8p45_pool45Part0173
    gPool8p45_pool45Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0176 : BasePool := (.leaf ⟨((-5755, 7780, 2540), (3620,
    -365, 9320), (7340, 6280, -2605)), 3, 0, 1,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0177 : BasePool := (.leaf ⟨((6635, -4880, -5680), (-2320,
    -8555, 4640), (-7120, -1760, -6805)), 3, 0, 1,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0178 : BasePool := (.node gPool8p45_pool45Part0176
    gPool8p45_pool45Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0179 : BasePool := (.node gPool8p45_pool45Part0175
    gPool8p45_pool45Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0180 : BasePool := (.leaf ⟨((-4795, 7340, -4820), (-140,
    -5555, -8320), (-8780, -3920,
    2765)), 2, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0181 : BasePool := (.leaf ⟨((6955, 4840, -5320), (1960,
    5845, 7880), (6920, -6520, 3115)),
    2, 0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0182 : BasePool := (.node gPool8p45_pool45Part0180
    gPool8p45_pool45Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0183 : BasePool := (.leaf ⟨((-5845, -8120, -40), (-7480,
    5365, 3920), (-3160, 2320,
    -9205)), 3, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0184 : BasePool := (.leaf ⟨((3245, 9400, 1100), (7400,
    -3245, 5900), (5900, -1100, -8005)),
    3, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0185 : BasePool := (.node gPool8p45_pool45Part0183
    gPool8p45_pool45Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0186 : BasePool := (.node gPool8p45_pool45Part0182
    gPool8p45_pool45Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0187 : BasePool := (.node gPool8p45_pool45Part0179
    gPool8p45_pool45Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0188 : BasePool := (.node gPool8p45_pool45Part0172
    gPool8p45_pool45Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0189 : BasePool := (.node gPool8p45_pool45Part0157
    gPool8p45_pool45Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0190 : BasePool := (.leaf ⟨((-4235, 5120, 7480), (4480,
    -5995, 6640), (7880, 6160, 245)), 3, 0, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0191 : BasePool := (.leaf ⟨((-4455, -6846, -5778),
    (-6090,
    7047,
    -3654), (6570, 1890, -7305)), 0, 5, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0192 : BasePool := (.node gPool8p45_pool45Part0190
    gPool8p45_pool45Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0193 : BasePool := (.leaf ⟨((-2995, 6800, 6700), (8800,
    -755,
    4700), (3700, 7300, -5755)), 2, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0194 : BasePool := (.leaf ⟨((-4235, -7480, -5120),
    (-7880,
    245, 6160),
    (-4480, 6640, -5995)), 3, 0, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0195 : BasePool := (.node gPool8p45_pool45Part0193
    gPool8p45_pool45Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0196 : BasePool := (.node gPool8p45_pool45Part0192
    gPool8p45_pool45Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0197 : BasePool := (.leaf ⟨((6201, -6282, 4710), (7218,
    2199, -6570), (3090, 7470, 5895)), 0, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0198 : BasePool := (.leaf ⟨((-9783, -594, 2010), (90,
    -9705,
    -2430), (2094, -2358, 9495)), 0, 1, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0199 : BasePool := (.node gPool8p45_pool45Part0197
    gPool8p45_pool45Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0200 : BasePool := (.leaf ⟨((7305, 6390, -2430), (5454,
    -3303, 7710), (4122, -6954, -5895)), 0, 1, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0201 : BasePool := (.leaf ⟨((2871, -9570, -522), (-4470,
    -855, -8910), (8478, 2790, -4521)), 0, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0202 : BasePool := (.node gPool8p45_pool45Part0200
    gPool8p45_pool45Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0203 : BasePool := (.node gPool8p45_pool45Part0199
    gPool8p45_pool45Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0204 : BasePool := (.node gPool8p45_pool45Part0196
    gPool8p45_pool45Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0205 : BasePool := (.leaf ⟨((2295,
    7830, 5790), (1278, 5655, -8154), (-9654, 2610, 297)), 0, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0206 : BasePool := (.leaf ⟨((-7113, -2610,
    6534), (-6966, 1305, -7062), (990, -9570, -2745)), 0, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0207 : BasePool := (.node gPool8p45_pool45Part0205
    gPool8p45_pool45Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0208 : BasePool := (.leaf ⟨((-8793, 174,
    -4770), (-4710, 1305, 8730), (774, 9918, -1065)), 0, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0209 : BasePool := (.leaf ⟨((-5895, 6954, 4122),
    (7710, 3303, 5454), (2430, 6390, -7305)), 0, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0210 : BasePool := (.node gPool8p45_pool45Part0208
    gPool8p45_pool45Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0211 : BasePool := (.node gPool8p45_pool45Part0207
    gPool8p45_pool45Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0212 : BasePool := (.leaf ⟨((-6615,
    -3078, 6846), (6030, 3255, 7290), (-4470, 8946, -297)), 0, 5, 24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0213 : BasePool := (.leaf ⟨((-4455, -8190,
    -3630), (6570, -231, -7542), (6090, -5742, 5481)), 0, 6, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0214 : BasePool := (.node gPool8p45_pool45Part0212
    gPool8p45_pool45Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0215 : BasePool := (.leaf ⟨((1805,
    -9220, -3440), (-6404, 1555, -7528), (7472, 3560, -5621)), 2, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0216 : BasePool := (.leaf ⟨((-9989, 340,
    452), (-452, -9605, -2764), (340, -2780, 9605)), 2, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0217 : BasePool := (.node gPool8p45_pool45Part0215
    gPool8p45_pool45Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0218 : BasePool := (.node gPool8p45_pool45Part0214
    gPool8p45_pool45Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0219 : BasePool := (.node gPool8p45_pool45Part0211
    gPool8p45_pool45Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0220 : BasePool := (.node gPool8p45_pool45Part0204
    gPool8p45_pool45Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0221 : BasePool := (.leaf ⟨((8075, 1856, 5608), (1120,
    8845,
    -4540), (-5800, 4292, 6931)), 2, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0222 : BasePool := (.leaf ⟨((-6805, 6752, -2864), (4640,
    6989, 5452), (5680, 2380, -7885)), 2, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0223 : BasePool := (.node gPool8p45_pool45Part0221
    gPool8p45_pool45Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0224 : BasePool := (.leaf ⟨((2605, -9320, 2540), (9640,
    2677, -64), (-620, 2464, 9677)), 2, 5, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0225 : BasePool := (.leaf ⟨((5555, -8224, -1268), (8320,
    5515, 680), (140, -1432, 9901)), 2, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0226 : BasePool := (.node gPool8p45_pool45Part0224
    gPool8p45_pool45Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0227 : BasePool := (.node gPool8p45_pool45Part0223
    gPool8p45_pool45Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0228 : BasePool := (.leaf ⟨((5435, 5492, -6356), (-7580,
    6469, -892), (3620, 5300, 7675)), 2, 6, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0229 : BasePool := (.leaf ⟨((-3853, -4004, -8320), (8996,
    403, -4360), (2080, -9160, 3445)), 3, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0230 : BasePool := (.node gPool8p45_pool45Part0228
    gPool8p45_pool45Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0231 : BasePool := (.leaf ⟨((-3205, -6140, 7220), (4532,
    5701, 6860), (-8324, 5468, 955)), 3, 1, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0232 : BasePool := (.leaf ⟨((8821, -4672, -680), (4640,
    8845, -580), (872, 196, 9965)), 3, 1, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0233 : BasePool := (.node gPool8p45_pool45Part0231
    gPool8p45_pool45Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0234 : BasePool := (.node gPool8p45_pool45Part0230
    gPool8p45_pool45Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0235 : BasePool := (.node gPool8p45_pool45Part0227
    gPool8p45_pool45Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0236 : BasePool := (.leaf ⟨((827, 8236, -5620), (-6236,
    -3973, -6740), (-7780, 4060, 4805)), 3, 1,
    22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0237 : BasePool := (.leaf ⟨((-8005, 5380, 2660), (596,
    5125,
    -8572), (-5972, -6700, -4421)), 3, 2, 5,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0238 : BasePool := (.node gPool8p45_pool45Part0236
    gPool8p45_pool45Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0239 : BasePool := (.leaf ⟨((1525, 8600, -4880), (5608,
    -4819, -6740), (-8144, -1708, -5555)), 3, 4,
    2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0240 : BasePool := (.leaf ⟨((5741, 6712, 4700), (5800,
    725,
    -8120), (-5788, 7384, -3475)), 3, 4, 24,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0241 : BasePool := (.node gPool8p45_pool45Part0239
    gPool8p45_pool45Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0242 : BasePool := (.node gPool8p45_pool45Part0238
    gPool8p45_pool45Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0243 : BasePool := (.leaf ⟨((4595, -8576, -2332), (8480,
    3445, 4040), (-2660, -3832, 8851)),
    3, 6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0244 : BasePool := (.leaf ⟨((9845, 832, -1576), (1760,
    -3149, 9332), (280, -9460, -3245)), 3, 6,
    11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0245 : BasePool := (.node gPool8p45_pool45Part0243
    gPool8p45_pool45Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0246 : BasePool := (.leaf ⟨((-4805, 7916, -3788), (-2020,
    3205, 9260), (8540, 5212, 59)), 3, 6,
    19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0247 : BasePool := (.leaf ⟨((2605, -6740, 6920), (8660,
    4805, 1420), (-4280, 5620, 7085)), 2, 0, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0248 : BasePool := (.node gPool8p45_pool45Part0246
    gPool8p45_pool45Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0249 : BasePool := (.node gPool8p45_pool45Part0245
    gPool8p45_pool45Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0250 : BasePool := (.node gPool8p45_pool45Part0242
    gPool8p45_pool45Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0251 : BasePool := (.node gPool8p45_pool45Part0235
    gPool8p45_pool45Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0252 : BasePool := (.node gPool8p45_pool45Part0220
    gPool8p45_pool45Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0253 : BasePool := (.node gPool8p45_pool45Part0189
    gPool8p45_pool45Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0254 : BasePool := (.node gPool8p45_pool45Part0126
    gPool8p45_pool45Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0255 : BasePool := (.leaf ⟨((-7445, 4480, -4960),
    (4480, -2165, -8680), (-4960, -8680, -395)), 2, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0256 : BasePool := (.leaf ⟨((2605, -8660, 4280),
    (-6740, -4805, -5620), (6920, -1420, -7085)), 2, 0, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0257 : BasePool := (.node gPool8p45_pool45Part0255
    gPool8p45_pool45Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0258 : BasePool := (.leaf ⟨((1431, 2958,
    -9450), (-8358, 5481, 450), (5310, 7830, 3255)), 0, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0259 : BasePool := (.leaf ⟨((6777, -7290, -1014),
    (-6786, -5655, -4698), (2850, 3870, -8775)), 0, 2, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0260 : BasePool := (.node gPool8p45_pool45Part0258
    gPool8p45_pool45Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0261 : BasePool := (.node gPool8p45_pool45Part0257
    gPool8p45_pool45Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0262 : BasePool := (.leaf ⟨((-7335,
    -1422, 6654), (6570, 1065, 7470), (-1770, 9846, 153)), 0, 5, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0263 : BasePool := (.leaf ⟨((5381, -8092,
    2380), (-2380, -4165, -8780), (8092, 4156, -4165)), 2, 1, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0264 : BasePool := (.node gPool8p45_pool45Part0262
    gPool8p45_pool45Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0265 : BasePool := (.leaf ⟨((7795,
    5020, -3760), (6244, -5645, 5408), (592, -6560, -7531)), 2, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0266 : BasePool := (.leaf ⟨((-7405, 6728,
    4), (5240, 5771, -6272), (-4220, -4640, -7795)), 2, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0267 : BasePool := (.node gPool8p45_pool45Part0265
    gPool8p45_pool45Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0268 : BasePool := (.node gPool8p45_pool45Part0264
    gPool8p45_pool45Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0269 : BasePool := (.node gPool8p45_pool45Part0261
    gPool8p45_pool45Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0270 : BasePool := (.leaf ⟨((-8635, -4756, 1708), (5020,
    -7685, 3980), (-580, 4292, 9019)), 2, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0271 : BasePool := (.leaf ⟨((4795, 8764, 548), (-8780,
    4795,
    140), (-140, -548, 9989)), 2, 6, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0272 : BasePool := (.node gPool8p45_pool45Part0270
    gPool8p45_pool45Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0273 : BasePool := (.leaf ⟨((-1267, -5156, 8480), (7844,
    4717, 4040), (-6080, 7160, 3445)), 3, 1, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0274 : BasePool := (.leaf ⟨((1915, -9220, -3380), (5876,
    3835, -7132), (7868, -620, 6149)), 3, 2, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0275 : BasePool := (.node gPool8p45_pool45Part0273
    gPool8p45_pool45Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0276 : BasePool := (.node gPool8p45_pool45Part0272
    gPool8p45_pool45Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0277 : BasePool := (.leaf ⟨((3851, 8632, -3280), (-200,
    -3475, -9380), (-9232, 3676, -1165)), 3, 4, 24,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0278 : BasePool := (.leaf ⟨((-9715, 2320, -580), (-928,
    -1421, 9860), (2204, 9628, 1595)), 3, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0279 : BasePool := (.node gPool8p45_pool45Part0277
    gPool8p45_pool45Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0280 : BasePool := (.leaf ⟨((6345, -630, 7710), (4770,
    8169,
    -3258), (-6090, 5742, 5481)), 0, 5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0281 : BasePool := (.leaf ⟨((-3115, -5320, -7880),
    (-9368,
    301, 3500), (-1624, 8468, -5075)), 2, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0282 : BasePool := (.node gPool8p45_pool45Part0280
    gPool8p45_pool45Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0283 : BasePool := (.node gPool8p45_pool45Part0279
    gPool8p45_pool45Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0284 : BasePool := (.node gPool8p45_pool45Part0276
    gPool8p45_pool45Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0285 : BasePool := (.node gPool8p45_pool45Part0269
    gPool8p45_pool45Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0286 : BasePool := (.leaf ⟨((3605, 2320, -9040), (-9040,
    3277, -2764), (2320, 9164,
    3277)), 3, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0287 : BasePool := (.leaf ⟨((3973, -8236, 4060), (-9164,
    -3277, 2320), (-580, -4640,
    -8845)), 3, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0288 : BasePool := (.node gPool8p45_pool45Part0286
    gPool8p45_pool45Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0289 : BasePool := (.leaf ⟨((8845, -1856, 4292), (-2320,
    -9715, 580), (4060, -1508,
    -9019)), 2, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0290 : BasePool := (.leaf ⟨((4205, 4060, 8120), (-2660,
    -8005, 5380), (8680, -4420,
    -2285)), 3, 0, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0291 : BasePool := (.node gPool8p45_pool45Part0289
    gPool8p45_pool45Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0292 : BasePool := (.node gPool8p45_pool45Part0288
    gPool8p45_pool45Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0293 : BasePool := (.leaf ⟨((3245, -8180, 4760), (-2380,
    4165, 8780),
    (-9160, -3980, -595)), 3, 0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0294 : BasePool := (.leaf ⟨((-3063, -6534, 6930), (-6930,
    -3465, -6330),
    (6534, -6738, -3465)), 0, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0295 : BasePool := (.node gPool8p45_pool45Part0293
    gPool8p45_pool45Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0296 : BasePool := (.leaf ⟨((-7305, 2430, -6390), (6390,
    5751,
    -5118), (2430, -7818, -5751)), 0, 6, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0297 : BasePool := (.leaf ⟨((8505, 450, -5250), (3510,
    6951,
    6282),
    (3930, -7182, 5751)), 0, 6, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0298 : BasePool := (.node gPool8p45_pool45Part0296
    gPool8p45_pool45Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0299 : BasePool := (.node gPool8p45_pool45Part0295
    gPool8p45_pool45Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0300 : BasePool := (.node gPool8p45_pool45Part0292
    gPool8p45_pool45Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0301 : BasePool := (.leaf ⟨((-245, 9040, 4280),
    (-2992, 4019, -8660), (-9544, -1492, 2605)), 2, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0302 : BasePool := (.leaf ⟨((-9715, -2020, -1280),
    (1508, -9331, 3280), (-1856, 2992, 9365)), 2, 1, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0303 : BasePool := (.node gPool8p45_pool45Part0301
    gPool8p45_pool45Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0304 : BasePool := (.leaf ⟨((955, 9940, 620),
    (-1660, 773, -9836), (-9820, 836, 1723)), 2, 5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0305 : BasePool := (.leaf ⟨((-9845, -1760, -280), (-1280,
    8077, -5764), (1240, -5636, -8173)), 2, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0306 : BasePool := (.node gPool8p45_pool45Part0304
    gPool8p45_pool45Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0307 : BasePool := (.node gPool8p45_pool45Part0303
    gPool8p45_pool45Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0308 : BasePool := (.leaf ⟨((365, 9992,
    -356), (-9320, 469, 3608), (3620, 200, 9325)), 2, 6, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0309 : BasePool := (.leaf ⟨((-3245, -1100, -9400),
    (9460, -83, -3256), (280, -9944, 1067)), 2, 6, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0310 : BasePool := (.node gPool8p45_pool45Part0308
    gPool8p45_pool45Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0311 : BasePool := (.leaf ⟨((-325, 2332, -9724),
    (-7700, 6149, 1732), (6380, 7540, 1595)), 3, 5, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0312 : BasePool := (.leaf ⟨((-2605, -9512, -1684),
    (1240, -2059, 9712), (-9580, 2320, 1715)), 3, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0313 : BasePool := (.node gPool8p45_pool45Part0311
    gPool8p45_pool45Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0314 : BasePool := (.node gPool8p45_pool45Part0310
    gPool8p45_pool45Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0315 : BasePool := (.node gPool8p45_pool45Part0307
    gPool8p45_pool45Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0316 : BasePool := (.node gPool8p45_pool45Part0300
    gPool8p45_pool45Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0317 : BasePool := (.node gPool8p45_pool45Part0285
    gPool8p45_pool45Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0318 : BasePool := (.leaf ⟨((1363, 5684, -8120), (5684,
    -7163, -4060), (-8120, -4060, -4205)), 3, 1, 14,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0319 : BasePool := (.leaf ⟨((2765, 3920, -8780), (8320,
    -5555, 140), (-4820, -7340, -4795)), 2, 0, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0320 : BasePool := (.node gPool8p45_pool45Part0318
    gPool8p45_pool45Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0321 : BasePool := (.leaf ⟨((-7795, -6140, 1280), (-3940,
    3205, -8620), (4880, -7220, -4915)), 3, 0, 14,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0322 : BasePool := (.leaf ⟨((1305, -6090, 7830), (-9006,
    2583, 3510), (-4158, -7506, -5145)), 0, 4, 2,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0323 : BasePool := (.node gPool8p45_pool45Part0321
    gPool8p45_pool45Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0324 : BasePool := (.node gPool8p45_pool45Part0320
    gPool8p45_pool45Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0325 : BasePool := (.leaf ⟨((-5845, -7480, 3160), (-4840,
    83, -8756), (6520, -6644, -3667)),
    2, 5, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0326 : BasePool := (.leaf ⟨((365, -9628, -2696), (7780,
    -1421, 6128), (-6280, -2320, 7435)), 2, 6,
    7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0327 : BasePool := (.node gPool8p45_pool45Part0325
    gPool8p45_pool45Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0328 : BasePool := (.leaf ⟨((4651, -8680, 1768), (-568,
    -2285, -9724), (8840, 4420, -1555)), 3, 2,
    12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0329 : BasePool := (.leaf ⟨((7571, 4060, -5128), (-1828,
    8845, 4304), (6280, -2320, 7435)), 3, 3, 2,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0330 : BasePool := (.node gPool8p45_pool45Part0328
    gPool8p45_pool45Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0331 : BasePool := (.node gPool8p45_pool45Part0327
    gPool8p45_pool45Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0332 : BasePool := (.node gPool8p45_pool45Part0324
    gPool8p45_pool45Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0333 : BasePool := (.leaf ⟨((-9941, 200, -1112), (-1112,
    -3475, 9316), (-200, 9380,
    3475)), 3, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0334 : BasePool := (.leaf ⟨((-5075, -7192, 4756), (8600,
    -4619, 2192), (620, 5200, 8525)),
    3, 6, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0335 : BasePool := (.node gPool8p45_pool45Part0333
    gPool8p45_pool45Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0336 : BasePool := (.leaf ⟨((7305, 6390, -2430), (-6570,
    7545, 90), (1890, 1530, 9705)),
    0, 0, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0337 : BasePool := (.leaf ⟨((-2605, 7340, 6280), (2540,
    -5755, 7780), (9320, 3620, -365)), 2, 0,
    9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0338 : BasePool := (.node gPool8p45_pool45Part0336
    gPool8p45_pool45Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0339 : BasePool := (.node gPool8p45_pool45Part0335
    gPool8p45_pool45Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0340 : BasePool := (.leaf ⟨((7405, -4040, -5380), (-5240,
    1555, -8380), (4220, 9020,
    -965)), 2, 0, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0341 : BasePool := (.leaf ⟨((7685, 6380, 580), (4820,
    -6355,
    6040), (4220, -4360, -7955)),
    2, 0, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0342 : BasePool := (.node gPool8p45_pool45Part0340
    gPool8p45_pool45Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0343 : BasePool := (.leaf ⟨((-235, -1280, 9920), (-1280,
    9845, 1240), (-9920, -1240,
    -395)), 3, 0, 24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0344 : BasePool := (.leaf ⟨((-4455, 7686, -4602), (-8190,
    -5577, -1386), (-3630, 3150,
    8775)), 0, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0345 : BasePool := (.node gPool8p45_pool45Part0343
    gPool8p45_pool45Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0346 : BasePool := (.node gPool8p45_pool45Part0342
    gPool8p45_pool45Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0347 : BasePool := (.node gPool8p45_pool45Part0339
    gPool8p45_pool45Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0348 : BasePool := (.node gPool8p45_pool45Part0332
    gPool8p45_pool45Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0349 : BasePool := (.leaf ⟨((6345, -7710, -630), (-6090,
    -5481, 5742), (-4770, -3258, -8169)), 0, 5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0350 : BasePool := (.leaf ⟨((-9801, -18, -2010), (1782,
    4551,
    -8730), (930, -8910, -4455)), 0, 1, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0351 : BasePool := (.node gPool8p45_pool45Part0349
    gPool8p45_pool45Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0352 : BasePool := (.leaf ⟨((-7305, 6570, 1890), (5778,
    4455, 6846), (3654, 6090, -7047)), 0, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0353 : BasePool := (.leaf ⟨((9351, 2610, -2418), (-3510,
    5655,
    -7470), (-582, 7830, 6201)), 0, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0354 : BasePool := (.node gPool8p45_pool45Part0352
    gPool8p45_pool45Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0355 : BasePool := (.node gPool8p45_pool45Part0351
    gPool8p45_pool45Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0356 : BasePool := (.leaf ⟨((-7785, 6030, 1770),
    (1926, -393, 9810), (5982, 7974, -855)), 0, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0357 : BasePool := (.leaf ⟨((-3955, 1760, -9020), (-9152,
    139, 4040), (836, 9848, 1555)), 2, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0358 : BasePool := (.node gPool8p45_pool45Part0356
    gPool8p45_pool45Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0359 : BasePool := (.leaf ⟨((-3605, -7280, 5840), (8624,
    -205, 5068), (-3568, 6860, 6349)), 2, 3, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0360 : BasePool := (.leaf ⟨((2059, -9512, -2320), (-9640,
    -1555,
    -2180), (1712, 2684, -9485)), 2, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0361 : BasePool := (.node gPool8p45_pool45Part0359
    gPool8p45_pool45Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0362 : BasePool := (.node gPool8p45_pool45Part0358
    gPool8p45_pool45Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0363 : BasePool := (.node gPool8p45_pool45Part0355
    gPool8p45_pool45Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0364 : BasePool := (.leaf ⟨((-7795, -4,
    -6272), (-4220, 7405, 5240), (4640, 6728, -5771)), 2, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0365 : BasePool := (.leaf ⟨((5555, -1708,
    -8144), (-6740, 4819, -5608), (4880, 8600, 1525)), 2, 5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0366 : BasePool := (.node gPool8p45_pool45Part0364
    gPool8p45_pool45Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0367 : BasePool := (.leaf ⟨((-7405,
    6460, 1880), (6212, 5491, 5600), (2584, 5312, -8075)), 3, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0368 : BasePool := (.leaf ⟨((-2995, 1420,
    9440), (9484, -685, 3112), (1088, 9880, -1141)), 3, 2, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0369 : BasePool := (.node gPool8p45_pool45Part0367
    gPool8p45_pool45Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0370 : BasePool := (.node gPool8p45_pool45Part0366
    gPool8p45_pool45Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0371 : BasePool := (.leaf ⟨((6541, -5788, -4880), (2660,
    7795, -5680), (7088, 2416, 6635)), 3, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0372 : BasePool := (.leaf ⟨((-7445, 6560, -1280), (-2912,
    -1459, 9460), (6016, 7412, 2995)), 3, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0373 : BasePool := (.node gPool8p45_pool45Part0371
    gPool8p45_pool45Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0374 : BasePool := (.leaf ⟨((-6349, 5932, -4960), (-7340,
    -2605, 6280), (2432, 7624, 6005)), 3, 4, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0375 : BasePool := (.leaf ⟨((-6005, 4640, 6520), (-8000,
    -3277, -5036), (-200, -8236, 5677)), 3, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0376 : BasePool := (.node gPool8p45_pool45Part0374
    gPool8p45_pool45Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0377 : BasePool := (.node gPool8p45_pool45Part0373
    gPool8p45_pool45Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0378 : BasePool := (.node gPool8p45_pool45Part0370
    gPool8p45_pool45Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0379 : BasePool := (.node gPool8p45_pool45Part0363
    gPool8p45_pool45Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0380 : BasePool := (.node gPool8p45_pool45Part0348
    gPool8p45_pool45Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0381 : BasePool := (.node gPool8p45_pool45Part0317
    gPool8p45_pool45Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0382 : BasePool := (.leaf ⟨((3245, 9460, -280), (1100,
    -83,
    9944), (9400,
    -3256, -1067)), 3, 6, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0383 : BasePool := (.leaf ⟨((1595, -8236, 5452), (6380,
    5075, 5800), (-7540, 2552,
    6061)), 2, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0384 : BasePool := (.node gPool8p45_pool45Part0382
    gPool8p45_pool45Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0385 : BasePool := (.leaf ⟨((-3115, 5320, 7880), (6920,
    6955, -1960), (-6520, 4840,
    -5845)), 3, 0, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0386 : BasePool := (.leaf ⟨((595, 8680, 4940), (-4760,
    4597,
    -7504), (-8780, -1904,
    4403)), 2, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0387 : BasePool := (.node gPool8p45_pool45Part0385
    gPool8p45_pool45Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0388 : BasePool := (.node gPool8p45_pool45Part0384
    gPool8p45_pool45Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0389 : BasePool := (.leaf ⟨((-7685, -6196, -1628), (-580,
    3205, -9460),
    (6380, -7172, -2821)), 3, 5, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0390 : BasePool := (.leaf ⟨((3205, 7220, -6140), (-2020,
    6853, 7004), (9260,
    -1004, 3653)), 3, 5, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0391 : BasePool := (.node gPool8p45_pool45Part0389
    gPool8p45_pool45Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0392 : BasePool := (.leaf ⟨((7337, -1334, -6670), (5750,
    -4025, 7130),
    (-3634, -9062, -2185)), 3, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0393 : BasePool := (.leaf ⟨((4953, 4446, 7470), (-4950,
    -5625, 6630), (7146,
    -6978, -585)), 0, 4, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0394 : BasePool := (.node gPool8p45_pool45Part0392
    gPool8p45_pool45Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0395 : BasePool := (.node gPool8p45_pool45Part0391
    gPool8p45_pool45Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0396 : BasePool := (.node gPool8p45_pool45Part0388
    gPool8p45_pool45Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0397 : BasePool := (.leaf ⟨((-7785, 2202, 5886), (3630,
    9225, 1350), (-5130, 3186, -7977)), 0, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0398 : BasePool := (.leaf ⟨((5415, -7974, -2682), (-3870,
    -5193, 7626), (-7470, -3090, -5895)), 0, 5, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0399 : BasePool := (.node gPool8p45_pool45Part0397
    gPool8p45_pool45Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0400 : BasePool := (.leaf ⟨((499, 700, 9968), (7868,
    6125, -824), (-6160, 7880, -245)), 2, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0401 : BasePool := (.leaf ⟨((-6283, -4256, -6520), (6656,
    -7283,
    -1660), (-4040, -5380, 7405)), 3, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0402 : BasePool := (.node gPool8p45_pool45Part0400
    gPool8p45_pool45Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0403 : BasePool := (.node gPool8p45_pool45Part0399
    gPool8p45_pool45Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0404 : BasePool := (.leaf ⟨((-3629, 5972, -7160),
    (-980, -7885, -6080), (-9272, -1504, 3445)), 3, 4, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0405 : BasePool := (.leaf ⟨((-5755, -2540, -7780),
    (-7340, -2605, 6280), (-3620, 9320, -365)), 3, 0, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0406 : BasePool := (.node gPool8p45_pool45Part0404
    gPool8p45_pool45Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0407 : BasePool := (.leaf ⟨((903, -3654, 9270),
    (9810, -1305, -1470), (1746, 9222, 3465)), 0, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0408 : BasePool := (.leaf ⟨((-4213, 2216, 8800), (8984,
    2387, 3700), (-1280, 9460, -2995)), 2, 1, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0409 : BasePool := (.node gPool8p45_pool45Part0407
    gPool8p45_pool45Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0410 : BasePool := (.node gPool8p45_pool45Part0406
    gPool8p45_pool45Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0411 : BasePool := (.node gPool8p45_pool45Part0403
    gPool8p45_pool45Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0412 : BasePool := (.node gPool8p45_pool45Part0396
    gPool8p45_pool45Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0413 : BasePool := (.leaf ⟨((-8459, -4088, 3440), (4360,
    -9005, 20), (3088, 1516, 9395)), 2, 4, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0414 : BasePool := (.leaf ⟨((-6035, -3016, -7388),
    (-7480,
    5365, 3920), (2780, 7888, -5491)), 3, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0415 : BasePool := (.node gPool8p45_pool45Part0413
    gPool8p45_pool45Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0416 : BasePool := (.leaf ⟨((-5965, -6380, 4880), (-7220,
    1595, -6740), (3520, -7540, -5555)), 3, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0417 : BasePool := (.leaf ⟨((7955, -760, -6020), (2248,
    9589, 1760), (5636, -2752, 7795)), 2, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0418 : BasePool := (.node gPool8p45_pool45Part0416
    gPool8p45_pool45Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0419 : BasePool := (.node gPool8p45_pool45Part0415
    gPool8p45_pool45Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0420 : BasePool := (.leaf ⟨((-6805, -7328, -304), (1760,
    -1229, -9772), (7120, -6700, 2125)), 3, 5, 2,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0421 : BasePool := (.leaf ⟨((-4393, -5474, -7130),
    (-6670,
    -3335, 6670), (-6026, 7682, -2185)), 4, 1, 0,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0422 : BasePool := (.node gPool8p45_pool45Part0420
    gPool8p45_pool45Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0423 : BasePool := (.leaf ⟨((-7445, -4960, 4480), (-4960,
    -395, -8680), (4480, -8680, -2165)), 3, 0,
    9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0424 : BasePool := (.leaf ⟨((-3475, -8120, -4700), (200,
    -5075, 8620), (-9380, 2900, 1925)), 4, 0, 12,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0425 : BasePool := (.node gPool8p45_pool45Part0423
    gPool8p45_pool45Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0426 : BasePool := (.node gPool8p45_pool45Part0422
    gPool8p45_pool45Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0427 : BasePool := (.node gPool8p45_pool45Part0419
    gPool8p45_pool45Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0428 : BasePool := (.leaf ⟨((2985, -3870, -8730), (-9414,
    -2727, -2010), (-1602,
    8814, -4455)), 0, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0429 : BasePool := (.leaf ⟨((-3465, -6930, -6330),
    (-8298,
    5415, -1386), (4386,
    4770, -7623)), 0, 3, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0430 : BasePool := (.node gPool8p45_pool45Part0428
    gPool8p45_pool45Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0431 : BasePool := (.leaf ⟨((2745, -4950, -8250), (-990,
    -8679, 4878),
    (-9570, -522, -2871)), 0, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0432 : BasePool := (.leaf ⟨((-1305, -9918, -174), (-5130,
    825, -8550),
    (8490, -1026, -5193)), 0, 5, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0433 : BasePool := (.node gPool8p45_pool45Part0431
    gPool8p45_pool45Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0434 : BasePool := (.node gPool8p45_pool45Part0430
    gPool8p45_pool45Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0435 : BasePool := (.leaf ⟨((-3595, -7960, -4880), (2072,
    -5779, 7900), (-9104, 1828, 3725)), 2, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0436 : BasePool := (.leaf ⟨((7301, -532, 6820), (5180,
    -6085,
    -6020), (4468, 7924, -4165)), 2, 1, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0437 : BasePool := (.node gPool8p45_pool45Part0435
    gPool8p45_pool45Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0438 : BasePool := (.leaf ⟨((3851, -3280, 8632), (9232,
    1165, -3676), (200, 9380, 3475)), 2, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0439 : BasePool := (.leaf ⟨((-3661, 6080, -7052), (-4448,
    5515,
    7064), (8180, 5720, 685)), 2, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0440 : BasePool := (.node gPool8p45_pool45Part0438
    gPool8p45_pool45Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0441 : BasePool := (.node gPool8p45_pool45Part0437
    gPool8p45_pool45Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0442 : BasePool := (.node gPool8p45_pool45Part0434
    gPool8p45_pool45Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0443 : BasePool := (.node gPool8p45_pool45Part0427
    gPool8p45_pool45Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0444 : BasePool := (.node gPool8p45_pool45Part0412
    gPool8p45_pool45Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0445 : BasePool := (.leaf ⟨((1925, 1412, -9716), (-2900,
    9541, 812), (9380, 2660, 2245)), 2, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0446 : BasePool := (.leaf ⟨((-8173,
    2236, -5320), (764, -8723, -4840), (-5720, -4360, 6955)), 3, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0447 : BasePool := (.node gPool8p45_pool45Part0445
    gPool8p45_pool45Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0448 : BasePool := (.leaf ⟨((1301, -32, 9920), (4640,
    8845,
    -580), (-8768, 4676, 1165)), 3, 1, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0449 : BasePool := (.leaf ⟨((5515,
    -8320, -680), (8224, 5555, -1268), (1432, 140, 9901)), 3, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0450 : BasePool := (.node gPool8p45_pool45Part0448
    gPool8p45_pool45Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0451 : BasePool := (.node gPool8p45_pool45Part0447
    gPool8p45_pool45Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0452 : BasePool := (.leaf ⟨((7405, -232, 6724), (4040,
    8149,
    -4168), (-5380, 5800, 6125)), 3, 5, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0453 : BasePool := (.leaf ⟨((-5621, -7528, 3440), (3560,
    1555, 9220), (-7472, 6404, 1805)), 4, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0454 : BasePool := (.node gPool8p45_pool45Part0452
    gPool8p45_pool45Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0455 : BasePool := (.leaf ⟨((-1915, -20, 9820), (-5348,
    -8389, -1060), (8236, -5452, 1595)), 4, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0456 : BasePool := (.leaf ⟨((-3539, -9352, -340), (-6040,
    2005, 7720), (-7148, 2936, -6355)), 4, 1, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0457 : BasePool := (.node gPool8p45_pool45Part0455
    gPool8p45_pool45Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0458 : BasePool := (.node gPool8p45_pool45Part0454
    gPool8p45_pool45Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0459 : BasePool := (.node gPool8p45_pool45Part0451
    gPool8p45_pool45Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0460 : BasePool := (.leaf ⟨((811, -9880, 1352), (-1352,
    1235, 9836), (-9880, -980, -1235)), 4, 3,
    3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0461 : BasePool := (.leaf ⟨((365, -9320, -3620), (-2456,
    -3595, 9008), (-9692, 560, -2419)), 4, 3, 3,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0462 : BasePool := (.node gPool8p45_pool45Part0460
    gPool8p45_pool45Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0463 : BasePool := (.leaf ⟨((5051, 8620, 532), (-5732,
    2885,
    7676), (6460, -4180, 6395)), 4, 3, 4,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0464 : BasePool := (.leaf ⟨((4309, -6712, -6040), (-8680,
    -1235, -4820), (2488, 7316, -6355)), 4, 4, 12,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0465 : BasePool := (.node gPool8p45_pool45Part0463
    gPool8p45_pool45Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0466 : BasePool := (.node gPool8p45_pool45Part0462
    gPool8p45_pool45Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0467 : BasePool := (.leaf ⟨((1525, 8600, 4880), (5608,
    -4819, 6740), (8144, 1708, -5555)),
    4, 4, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0468 : BasePool := (.leaf ⟨((-8645, 4540, 2180), (-52,
    -4411, 8980), (5036, 7748, 3835)), 2, 1, 2,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0469 : BasePool := (.node gPool8p45_pool45Part0467
    gPool8p45_pool45Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0470 : BasePool := (.leaf ⟨((4595, -2960, -8380), (-4640,
    -8845, 580), (-7580, 3620, -5435)), 3, 0,
    21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0471 : BasePool := (.leaf ⟨((-5911, 2990, 7498), (-8050,
    -1495, -5750), (-598, -9430, 3289)), 2, 3, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0472 : BasePool := (.node gPool8p45_pool45Part0470
    gPool8p45_pool45Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0473 : BasePool := (.node gPool8p45_pool45Part0469
    gPool8p45_pool45Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0474 : BasePool := (.node gPool8p45_pool45Part0466
    gPool8p45_pool45Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0475 : BasePool := (.node gPool8p45_pool45Part0459
    gPool8p45_pool45Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0476 : BasePool := (.leaf ⟨((4025, 2254, 8878), (8050,
    -5497, -2254), (4370,
    8050, -4025)), 4, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0477 : BasePool := (.leaf ⟨((5965, 3664, 7148), (-4880,
    8725, -400), (-6380, -3248,
    6989)), 2, 6, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0478 : BasePool := (.node gPool8p45_pool45Part0476
    gPool8p45_pool45Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0479 : BasePool := (.leaf ⟨((7795, -1180, -6160), (2204,
    9715, 928), (5872, -2080,
    7829)), 4, 3, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0480 : BasePool := (.leaf ⟨((7685, 5452, -3364), (6380,
    -6989, 3248), (-580, -4640,
    -8845)), 3, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0481 : BasePool := (.node gPool8p45_pool45Part0479
    gPool8p45_pool45Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0482 : BasePool := (.node gPool8p45_pool45Part0478
    gPool8p45_pool45Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0483 : BasePool := (.leaf ⟨((7015, -6854, 1978), (-7130,
    -6647, 2254),
    (-230, -2990, -9545)), 1, 5, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0484 : BasePool := (.leaf ⟨((-2125, -5620, 8000), (6700,
    5125, 5380),
    (-7120, 6500, 2675)), 1, 0, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0485 : BasePool := (.node gPool8p45_pool45Part0483
    gPool8p45_pool45Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0486 : BasePool := (.leaf ⟨((-2555, 6820, -6860), (-2020,
    -7315,
    -6520), (-9460, -280, 3245)), 1, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0487 : BasePool := (.leaf ⟨((9365, 80, -3520), (-80,
    -9995,
    -440),
    (-3520, 440, -9355)), 1, 0, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0488 : BasePool := (.node gPool8p45_pool45Part0486
    gPool8p45_pool45Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0489 : BasePool := (.node gPool8p45_pool45Part0485
    gPool8p45_pool45Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0490 : BasePool := (.node gPool8p45_pool45Part0482
    gPool8p45_pool45Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0491 : BasePool := (.leaf ⟨((4435, 5320, -7220),
    (5320, -8045, -2660), (-7220, -2660, -6395)), 1, 0, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0492 : BasePool := (.leaf ⟨((-6835, 7220, -1120),
    (-620, 955, 9940), (7280, 6860, -205)), 1, 0, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0493 : BasePool := (.node gPool8p45_pool45Part0491
    gPool8p45_pool45Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0494 : BasePool := (.leaf ⟨((-1915, -9820, -20),
    (9220, -1805, 3440), (-3380, 640, 9395)), 2, 0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0495 : BasePool := (.leaf ⟨((-2871, 2610, 9222), (6570,
    7545, -90), (-6978, 6030, -3879)), 0, 2, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0496 : BasePool := (.node gPool8p45_pool45Part0494
    gPool8p45_pool45Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0497 : BasePool := (.node gPool8p45_pool45Part0493
    gPool8p45_pool45Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0498 : BasePool := (.leaf ⟨((9705, -1530, 1890),
    (1998, 585, -9786), (1386, 9870, 873)), 0, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0499 : BasePool := (.leaf ⟨((9495, 2982, 1026), (-1470,
    7065, -6930), (-2790, 6426, 7143)), 0, 5, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0500 : BasePool := (.node gPool8p45_pool45Part0498
    gPool8p45_pool45Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0501 : BasePool := (.leaf ⟨((-5145, -7830, -3510),
    (3510, -5655, 7470), (-7830, 2610, 5655)), 0, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0502 : BasePool := (.leaf ⟨((3115, 6520, -6920), (-7880,
    5845, 1960), (5320, 4840, 6955)), 1, 0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0503 : BasePool := (.node gPool8p45_pool45Part0501
    gPool8p45_pool45Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0504 : BasePool := (.node gPool8p45_pool45Part0500
    gPool8p45_pool45Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0505 : BasePool := (.node gPool8p45_pool45Part0497
    gPool8p45_pool45Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0506 : BasePool := (.node gPool8p45_pool45Part0490
    gPool8p45_pool45Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0507 : BasePool := (.node gPool8p45_pool45Part0475
    gPool8p45_pool45Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0508 : BasePool := (.node gPool8p45_pool45Part0444
    gPool8p45_pool45Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0509 : BasePool := (.node gPool8p45_pool45Part0381
    gPool8p45_pool45Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p45_pool45Part0510 : BasePool := (.node gPool8p45_pool45Part0254
    gPool8p45_pool45Part0509)

/-- Generated certificate root. -/
noncomputable def pool45 : BasePool := gPool8p45_pool45Part0510

theorem pool45_ok : poolValid 23 29 dirs23 dirs29 pool45 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
