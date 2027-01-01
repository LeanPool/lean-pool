/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p99 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool99` for the quad geo pool8p99 case. -/
noncomputable abbrev gPool8p99_pool99Part0000 : BasePool := (.leaf ⟨((1427, -5020, -8536), (-6940,
    5645, -4480), (7064, 6560, -2677)), 1, 3, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0001 : BasePool := (.leaf ⟨((139, -9152, -4040), (1760,
    -3955,
    9020), (-9848, -836, 1555)), 1, 4, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0002 : BasePool := (.node gPool8p99_pool99Part0000
    gPool8p99_pool99Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0003 : BasePool := (.leaf ⟨((-1363, 9716, 1960), (5684,
    2387,
    -7880), (-8120, 40, -5845)), 2, 1, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0004 : BasePool := (.leaf ⟨((979, -7340, 6728), (6572,
    5555,
    5104),
    (-7480, 3920, 5365)), 2, 3, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0005 : BasePool := (.node gPool8p99_pool99Part0003
    gPool8p99_pool99Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0006 : BasePool := (.node gPool8p99_pool99Part0002
    gPool8p99_pool99Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0007 : BasePool := (.leaf ⟨((-2603, 8840, -3896), (2600,
    -3245, -9100), (-9304, -3380, -1453)), 3, 3, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0008 : BasePool := (.leaf ⟨((6955, 3752, 6136), (4360,
    4589, -7748), (-5720, 8060, 1555)), 3, 5, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0009 : BasePool := (.node gPool8p99_pool99Part0007
    gPool8p99_pool99Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0010 : BasePool := (.leaf ⟨((-8525, -1900, 4880),
    (-5228, 3629, -7720), (-304, -9128, -4085)), 4, 4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0011 : BasePool := (.leaf ⟨((-6469, 2092, -7340),
    (-2780, 8315, 4820), (7108, 5156, -4795)), 4, 4, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0012 : BasePool := (.node gPool8p99_pool99Part0010
    gPool8p99_pool99Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0013 : BasePool := (.node gPool8p99_pool99Part0009
    gPool8p99_pool99Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0014 : BasePool := (.node gPool8p99_pool99Part0006
    gPool8p99_pool99Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0015 : BasePool := (.leaf ⟨((1235, -5144, -8492), (8680,
    -3595, 3440), (-4820, -7792, 4019)), 4, 5, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0016 : BasePool := (.leaf ⟨((595, 7028, -7096), (4940,
    5971,
    6328), (8680, -3880, -3115)), 4, 5, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0017 : BasePool := (.node gPool8p99_pool99Part0015
    gPool8p99_pool99Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0018 : BasePool := (.leaf ⟨((-5419, -4360, 7192), (8408,
    -2605, 4756), (-200, 8620, 5075)), 2, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0019 : BasePool := (.leaf ⟨((5125, 5380, 6700), (8396,
    -4795, -2572), (1828, 6940, -6971)), 1, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0020 : BasePool := (.node gPool8p99_pool99Part0018
    gPool8p99_pool99Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0021 : BasePool := (.node gPool8p99_pool99Part0017
    gPool8p99_pool99Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0022 : BasePool := (.leaf ⟨((-7929, -5922, -1470), (378,
    1929, -9810), (6090, -7830, -1305)), 0, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0023 : BasePool := (.leaf ⟨((8505, 3510, 3930), (450,
    6951,
    -7182), (-5250, 6282, 5751)), 0, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0024 : BasePool := (.node gPool8p99_pool99Part0022
    gPool8p99_pool99Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0025 : BasePool := (.leaf ⟨((-7685, -6380, 580), (-1628,
    2821, 9460), (-6196, 7172, -3205)), 1, 1, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0026 : BasePool := (.leaf ⟨((8891, 4388, 1340), (20,
    2885,
    -9580), (-4588, 8516, 2555)), 1, 1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0027 : BasePool := (.node gPool8p99_pool99Part0025
    gPool8p99_pool99Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0028 : BasePool := (.node gPool8p99_pool99Part0024
    gPool8p99_pool99Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0029 : BasePool := (.node gPool8p99_pool99Part0021
    gPool8p99_pool99Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0030 : BasePool := (.node gPool8p99_pool99Part0014
    gPool8p99_pool99Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0031 : BasePool := (.leaf ⟨((8635, -4220, -2780), (-2548,
    -8389, 4820), (-4364, -3452,
    -8315)), 1, 1, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0032 : BasePool := (.leaf ⟨((8723, -2236, -4360), (764,
    -8173, 5720), (-4840, -5320,
    -6955)), 1, 1, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0033 : BasePool := (.node gPool8p99_pool99Part0031
    gPool8p99_pool99Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0034 : BasePool := (.leaf ⟨((-7829, -4880, -3872),
    (-6128,
    4915, 6196), (-1120,
    7220, -6835)), 1, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0035 : BasePool := (.leaf ⟨((-9043, 1460, -4024), (3980,
    -595, -9160), (-1576,
    -9880, -43)), 1, 2, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0036 : BasePool := (.node gPool8p99_pool99Part0034
    gPool8p99_pool99Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0037 : BasePool := (.node gPool8p99_pool99Part0033
    gPool8p99_pool99Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0038 : BasePool := (.leaf ⟨((6125, 7784, 1412), (-7880,
    5845, 1960),
    (700, -2312, 9709)), 1, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0039 : BasePool := (.leaf ⟨((5755, 7300, 3700), (-2540,
    5893, -7676), (-7780,
    3476, 5243)), 1, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0040 : BasePool := (.node gPool8p99_pool99Part0038
    gPool8p99_pool99Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0041 : BasePool := (.leaf ⟨((-5485, 2204, 8072), (2020,
    9715, -1280), (-8120,
    928, -5771)), 1, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0042 : BasePool := (.leaf ⟨((-6125, 700, 7880), (-1412,
    9709, -1960), (-7784, -2312,
    -5845)), 2, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0043 : BasePool := (.node gPool8p99_pool99Part0041
    gPool8p99_pool99Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0044 : BasePool := (.node gPool8p99_pool99Part0040
    gPool8p99_pool99Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0045 : BasePool := (.node gPool8p99_pool99Part0037
    gPool8p99_pool99Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0046 : BasePool := (.leaf ⟨((-1595, -9860, -580), (-8492,
    1669,
    -5020), (5044, -308, -8635)), 2, 1, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0047 : BasePool := (.leaf ⟨((8309, 1760, -5288), (-4288,
    -4045,
    -8084), (-3560, 8980, -2605)), 2, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0048 : BasePool := (.node gPool8p99_pool99Part0046
    gPool8p99_pool99Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0049 : BasePool := (.leaf ⟨((-4787, -3440, 8084), (-3440,
    9205, 1880), (-8084, -1880, -5587)), 2, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0050 : BasePool := (.leaf ⟨((7699, -6140, -1768), (-6268,
    -7795, -224), (-1240, 1280, -9845)), 2, 2, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0051 : BasePool := (.node gPool8p99_pool99Part0049
    gPool8p99_pool99Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0052 : BasePool := (.node gPool8p99_pool99Part0048
    gPool8p99_pool99Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0053 : BasePool := (.leaf ⟨((8845, 1120,
    -4540), (1856, 8075, 5608), (4292, -5800, 6931)), 2, 2, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0054 : BasePool := (.leaf ⟨((-3259, -8788,
    -3500), (-8380, 965, 5380), (-4388, 4684, -7675)), 2, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0055 : BasePool := (.node gPool8p99_pool99Part0053
    gPool8p99_pool99Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0056 : BasePool := (.leaf ⟨((-3091,
    -9412, -1400), (260, -1555, 9880), (-9512, 3016, 725)), 2, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0057 : BasePool := (.leaf ⟨((2549, -4432,
    -8600), (5680, 7885, -2380), (7832, -4276, 4525)), 2, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0058 : BasePool := (.node gPool8p99_pool99Part0056
    gPool8p99_pool99Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0059 : BasePool := (.node gPool8p99_pool99Part0055
    gPool8p99_pool99Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0060 : BasePool := (.node gPool8p99_pool99Part0052
    gPool8p99_pool99Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0061 : BasePool := (.node gPool8p99_pool99Part0045
    gPool8p99_pool99Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0062 : BasePool := (.node gPool8p99_pool99Part0030
    gPool8p99_pool99Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0063 : BasePool := (.leaf ⟨((-3205, -9460, 580), (7172,
    -2821, -6380), (6196, -1628, 7685)), 2, 4,
    22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0064 : BasePool := (.leaf ⟨((-8891, 4588, 20), (1340,
    2555,
    9580), (4388, 8516, -2885)), 2, 4, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0065 : BasePool := (.node gPool8p99_pool99Part0063
    gPool8p99_pool99Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0066 : BasePool := (.leaf ⟨((9965, 872, 196), (-680,
    8821,
    -4672), (-580, 4640, 8845)), 2, 5, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0067 : BasePool := (.leaf ⟨((-5075, -4664, -7252), (8120,
    245, -5840), (2900, -8848, 3661)), 2, 5, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0068 : BasePool := (.node gPool8p99_pool99Part0066
    gPool8p99_pool99Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0069 : BasePool := (.node gPool8p99_pool99Part0065
    gPool8p99_pool99Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0070 : BasePool := (.leaf ⟨((-9485, -3164, -352), (2980,
    -8435, -4480), (1120, -4352, 8939)), 2, 5,
    11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0071 : BasePool := (.leaf ⟨((2995, 3700, -8800), (-1420,
    9293, 3424), (9440, 224, 3307)), 2, 5, 11,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0072 : BasePool := (.node gPool8p99_pool99Part0070
    gPool8p99_pool99Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0073 : BasePool := (.leaf ⟨((5755, -1508, -8044), (-2540,
    9019, -3508), (7780, 4060, 4805)), 2, 5,
    19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0074 : BasePool := (.leaf ⟨((3947, 8896, -2320), (-8704,
    2803, -4060), (-2960, 3620, 8845)), 3, 1, 4,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0075 : BasePool := (.node gPool8p99_pool99Part0073
    gPool8p99_pool99Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0076 : BasePool := (.node gPool8p99_pool99Part0072
    gPool8p99_pool99Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0077 : BasePool := (.node gPool8p99_pool99Part0069
    gPool8p99_pool99Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0078 : BasePool := (.leaf ⟨((7571, 1828, -6280), (4060,
    -8845, 2320), (-5128, -4304,
    -7435)), 3, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0079 : BasePool := (.leaf ⟨((9461, -1352, 2960), (-200,
    -9325, -3620), (3248, 3364,
    -8845)), 3, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0080 : BasePool := (.node gPool8p99_pool99Part0078
    gPool8p99_pool99Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0081 : BasePool := (.leaf ⟨((-6733, -944, 7340), (3056,
    8683, 3920), (-6740, 4880,
    -5555)), 3, 1, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0082 : BasePool := (.leaf ⟨((6971, -5972, 3980), (260,
    5755,
    8180), (-7172, -5596,
    4165)), 3, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0083 : BasePool := (.node gPool8p99_pool99Part0081
    gPool8p99_pool99Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0084 : BasePool := (.node gPool8p99_pool99Part0080
    gPool8p99_pool99Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0085 : BasePool := (.leaf ⟨((1939, 9800, -548), (-9352,
    1675, -3136),
    (-2980, 1120, 9485)), 3, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0086 : BasePool := (.leaf ⟨((-8525, 5228, 304), (1900,
    3629,
    -9128), (-4880,
    -7720, -4085)), 3, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0087 : BasePool := (.node gPool8p99_pool99Part0085
    gPool8p99_pool99Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0088 : BasePool := (.leaf ⟨((7885, -4276, 4432), (2380,
    -4525, -8600),
    (5680, 7832, -2549)), 3, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0089 : BasePool := (.leaf ⟨((-7405, 2584, 6212), (1880,
    -8075, 5600), (6460,
    5312, 5491)), 3, 5, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0090 : BasePool := (.node gPool8p99_pool99Part0088
    gPool8p99_pool99Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0091 : BasePool := (.node gPool8p99_pool99Part0087
    gPool8p99_pool99Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0092 : BasePool := (.node gPool8p99_pool99Part0084
    gPool8p99_pool99Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0093 : BasePool := (.node gPool8p99_pool99Part0077
    gPool8p99_pool99Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0094 : BasePool := (.leaf ⟨((4309, -2488, -8680),
    (6040, -6355, 4820), (-6712, -7316, -1235)), 4, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0095 : BasePool := (.leaf ⟨((-493, -6824, 7300),
    (-1624, -7157, -6800), (9860, -1520, -755)), 4, 1, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0096 : BasePool := (.node gPool8p99_pool99Part0094
    gPool8p99_pool99Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0097 : BasePool := (.leaf ⟨((-5771, 1280,
    8072), (928, -9715, 2204), (8120, 2020, 5485)), 4, 2, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0098 : BasePool := (.leaf ⟨((-9997, -260, 304),
    (-260, -1555, -9880), (304, -9880, 1547)), 4, 2, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0099 : BasePool := (.node gPool8p99_pool99Part0097
    gPool8p99_pool99Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0100 : BasePool := (.node gPool8p99_pool99Part0096
    gPool8p99_pool99Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0101 : BasePool := (.leaf ⟨((5069,
    8308, 2320), (3700, -4525, 8120), (7792, -3256, -5365)), 4, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0102 : BasePool := (.leaf ⟨((8891, -4388,
    -1340), (-20, 2885, -9580), (4588, 8516, 2555)), 4, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0103 : BasePool := (.node gPool8p99_pool99Part0101
    gPool8p99_pool99Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0104 : BasePool := (.leaf ⟨((2363, 9316,
    -2780), (-9716, 2363, -340), (340, 2780, 9605)), 4, 4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0105 : BasePool := (.leaf ⟨((5125, 4292, -7444),
    (1900, -9019, -3892), (-8380, 580, -5435)), 4, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0106 : BasePool := (.node gPool8p99_pool99Part0104
    gPool8p99_pool99Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0107 : BasePool := (.node gPool8p99_pool99Part0103
    gPool8p99_pool99Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0108 : BasePool := (.node gPool8p99_pool99Part0100
    gPool8p99_pool99Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0109 : BasePool := (.leaf ⟨((-7955, -3004, -5272),
    (-5180,
    -1165, 8480), (-3160, 9472, -629)), 4, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0110 : BasePool := (.leaf ⟨((1805, 3364, -9248), (2780,
    8845, 3760), (9440, -3248, 661)), 4, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0111 : BasePool := (.node gPool8p99_pool99Part0109
    gPool8p99_pool99Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0112 : BasePool := (.leaf ⟨((-9395, 3440, 20), (-2320,
    -6293, -7424), (-2540, -6976, 6707)), 4, 5, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0113 : BasePool := (.leaf ⟨((-8747, 3304, 3560), (-2696,
    2797, -9220), (-4040, -9020, -1555)), 2, 1, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0114 : BasePool := (.node gPool8p99_pool99Part0112
    gPool8p99_pool99Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0115 : BasePool := (.node gPool8p99_pool99Part0111
    gPool8p99_pool99Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0116 : BasePool := (.leaf ⟨((-1459, 6560, -7412), (-2912,
    -7445, -6016), (-9460, 1280, 2995)), 2, 2, 9,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0117 : BasePool := (.leaf ⟨((-7685, -6380, -580), (6404,
    -7675, -428), (-172, -700, 9979)), 2, 2, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0118 : BasePool := (.node gPool8p99_pool99Part0116
    gPool8p99_pool99Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0119 : BasePool := (.leaf ⟨((9101, -3632, -2020), (1520,
    7435, -6520), (3868, 5624, 7315)), 3, 1, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0120 : BasePool := (.leaf ⟨((1555, -9220, -3560), (6404,
    -1805, 7472), (-7528, -3440, 5621)), 3, 2, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0121 : BasePool := (.node gPool8p99_pool99Part0119
    gPool8p99_pool99Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0122 : BasePool := (.node gPool8p99_pool99Part0118
    gPool8p99_pool99Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0123 : BasePool := (.node gPool8p99_pool99Part0115
    gPool8p99_pool99Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0124 : BasePool := (.node gPool8p99_pool99Part0108
    gPool8p99_pool99Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0125 : BasePool := (.node gPool8p99_pool99Part0093
    gPool8p99_pool99Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0126 : BasePool := (.node gPool8p99_pool99Part0062
    gPool8p99_pool99Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0127 : BasePool := (.leaf ⟨((-4205, -8932, 1624), (2660,
    499, 9632),
    (-8680, 4480, 2165)), 3, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0128 : BasePool := (.leaf ⟨((5755, 1508, 8044), (2540,
    9019,
    -3508), (-7780,
    4060, 4805)), 3, 5, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0129 : BasePool := (.node gPool8p99_pool99Part0127
    gPool8p99_pool99Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0130 : BasePool := (.leaf ⟨((-6989, 3248, 6380), (-7120,
    -4085, -5720), (748,
    -8536, 5165)), 4, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0131 : BasePool := (.leaf ⟨((-3445, -9272, 1504), (7160,
    -3629, -5972), (6080, -980,
    7885)), 4, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0132 : BasePool := (.node gPool8p99_pool99Part0130
    gPool8p99_pool99Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0133 : BasePool := (.node gPool8p99_pool99Part0129
    gPool8p99_pool99Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0134 : BasePool := (.leaf ⟨((3277, 9040, -2764), (-2320,
    3605, 9040),
    (9164, -2320, 3277)), 2, 2, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0135 : BasePool := (.leaf ⟨((7445, 4960, 4480), (6560,
    -6707, -3476), (1280,
    5524, -8243)), 4, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0136 : BasePool := (.node gPool8p99_pool99Part0134
    gPool8p99_pool99Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0137 : BasePool := (.leaf ⟨((-7237, 1684, -6700), (5884,
    6587, -4700),
    (3620, -7340, -5755)), 3, 1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0138 : BasePool := (.leaf ⟨((2059, 8240, -5288), (-7888,
    -1805, -5884),
    (-5800, 5380, 6125)), 3, 2, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0139 : BasePool := (.node gPool8p99_pool99Part0137
    gPool8p99_pool99Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0140 : BasePool := (.node gPool8p99_pool99Part0136
    gPool8p99_pool99Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0141 : BasePool := (.node gPool8p99_pool99Part0133
    gPool8p99_pool99Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0142 : BasePool := (.leaf ⟨((4887, -7734, -4050),
    (5790, 6345, -5130), (6534, 162, 7575)), 0, 1, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0143 : BasePool := (.leaf ⟨((-4787, 8084, 3440), (-8084,
    -5587, 1880), (3440, -1880, 9205)), 4, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0144 : BasePool := (.node gPool8p99_pool99Part0142
    gPool8p99_pool99Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0145 : BasePool := (.leaf ⟨((-6131, 7792, -1340),
    (-6640, -5995, -4480), (-4292, -1856, 8845)), 1, 1, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0146 : BasePool := (.leaf ⟨((8275, -3212, -4616),
    (5300, 1709, 8312), (-1880, -9320, 3115)), 1, 5, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0147 : BasePool := (.node gPool8p99_pool99Part0145
    gPool8p99_pool99Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0148 : BasePool := (.node gPool8p99_pool99Part0144
    gPool8p99_pool99Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0149 : BasePool := (.leaf ⟨((-2197,
    -8320, 5104), (3520, -5555, -7540), (9104, 140, 4147)), 2, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0150 : BasePool := (.leaf ⟨((1235, -6712,
    -7316), (-8680, -4309, 2488), (-4820, 6040, -6355)), 2, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0151 : BasePool := (.node gPool8p99_pool99Part0149
    gPool8p99_pool99Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0152 : BasePool := (.leaf ⟨((-4595,
    -8480, 2660), (-4640, 4843, 7424), (-7580, 2176, -6157)), 2, 5, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0153 : BasePool := (.leaf ⟨((-3851,
    -1168, 9160), (8240, 4045, 3980), (-4168, 9076, -595)), 3, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0154 : BasePool := (.node gPool8p99_pool99Part0152
    gPool8p99_pool99Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0155 : BasePool := (.node gPool8p99_pool99Part0151
    gPool8p99_pool99Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0156 : BasePool := (.node gPool8p99_pool99Part0148
    gPool8p99_pool99Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0157 : BasePool := (.node gPool8p99_pool99Part0141
    gPool8p99_pool99Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0158 : BasePool := (.leaf ⟨((3347, -680, -9404), (-6920,
    -6955, -1960), (-6404, 7160, -2797)), 4,
    2, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0159 : BasePool := (.leaf ⟨((-4205, -4060, 8120), (-8540,
    -1267, -5056), (3080, -9056, -2933)), 4, 5,
    17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0160 : BasePool := (.node gPool8p99_pool99Part0158
    gPool8p99_pool99Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0161 : BasePool := (.leaf ⟨((-7955, 5272, -3004), (3160,
    -629, -9472), (-5180, -8480, -1165)),
    2, 5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0162 : BasePool := (.leaf ⟨((365, 3620, 9320), (-9692,
    2419,
    -560), (-2456, -9008, 3595)), 1, 1,
    17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0163 : BasePool := (.node gPool8p99_pool99Part0161
    gPool8p99_pool99Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0164 : BasePool := (.node gPool8p99_pool99Part0160
    gPool8p99_pool99Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0165 : BasePool := (.leaf ⟨((-4909, 4088, 7700), (8680,
    3115, 3880), (-812, 8584,
    -5075)), 1, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0166 : BasePool := (.leaf ⟨((-5683, -1760, -8044),
    (-3520,
    9355, 440), (7444, 3080,
    -5933)), 3, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0167 : BasePool := (.node gPool8p99_pool99Part0165
    gPool8p99_pool99Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0168 : BasePool := (.leaf ⟨((5125, -5620, -6500), (-8324,
    -5125, -2132), (-2132,
    6500, -7301)), 3, 2, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0169 : BasePool := (.leaf ⟨((-1229, 4928, -8620), (9920,
    235, -1280), (-428, -8704,
    -4915)), 4, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0170 : BasePool := (.node gPool8p99_pool99Part0168
    gPool8p99_pool99Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0171 : BasePool := (.node gPool8p99_pool99Part0167
    gPool8p99_pool99Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0172 : BasePool := (.node gPool8p99_pool99Part0164
    gPool8p99_pool99Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0173 : BasePool := (.leaf ⟨((-1235, -8680, 4820), (5144,
    3595,
    7792), (-8492, 3440, 4019)), 4, 2, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0174 : BasePool := (.leaf ⟨((-4499, 8540, -2632), (8932,
    4205,
    -1624), (-280, -3080, -9515)), 4, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0175 : BasePool := (.node gPool8p99_pool99Part0173
    gPool8p99_pool99Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0176 : BasePool := (.leaf ⟨((4393, 6670, 6026), (-5474,
    -3335, 7682), (7130, -6670, 2185)), 2, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0177 : BasePool := (.leaf ⟨((3177, -3510, -8814), (6786,
    -5655,
    4698), (-6630, -7470, 585)), 0, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0178 : BasePool := (.node gPool8p99_pool99Part0176
    gPool8p99_pool99Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0179 : BasePool := (.node gPool8p99_pool99Part0175
    gPool8p99_pool99Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0180 : BasePool := (.leaf ⟨((2827, 9160, -2864),
    (9400, -3245, -1100), (-1936, -2380, -9523)), 1, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0181 : BasePool := (.leaf ⟨((-4717, 7160, 5156),
    (-4040, 3445, -8480), (-7844, -6080, 1267)), 1, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0182 : BasePool := (.node gPool8p99_pool99Part0180
    gPool8p99_pool99Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0183 : BasePool := (.leaf ⟨((-1397, 7480,
    6496), (-4360, -6355, 6380), (8896, -1940, 4147)), 1, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0184 : BasePool := (.leaf ⟨((6131, -7780, -1408),
    (-7708, -5485, -3256), (1760, 3080, -9355)), 1, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0185 : BasePool := (.node gPool8p99_pool99Part0183
    gPool8p99_pool99Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0186 : BasePool := (.node gPool8p99_pool99Part0182
    gPool8p99_pool99Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0187 : BasePool := (.node gPool8p99_pool99Part0179
    gPool8p99_pool99Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0188 : BasePool := (.node gPool8p99_pool99Part0172
    gPool8p99_pool99Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0189 : BasePool := (.node gPool8p99_pool99Part0157
    gPool8p99_pool99Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0190 : BasePool := (.leaf ⟨((235, -9920, -1280), (-6976,
    755, -7132), (7168, 1060, -6899)), 1, 3, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0191 : BasePool := (.leaf ⟨((-1595, 5452, 8236), (9860,
    389,
    1652), (580, 8380, -5435)), 1, 5, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0192 : BasePool := (.node gPool8p99_pool99Part0190
    gPool8p99_pool99Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0193 : BasePool := (.leaf ⟨((1555, 4792, 8644), (-5240,
    7819, -3392), (-8380, -4000, 3725)), 1, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0194 : BasePool := (.leaf ⟨((1915, -7868, -5876), (-3380,
    -6149, 7132), (-9220, 620, -3835)), 1, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0195 : BasePool := (.node gPool8p99_pool99Part0193
    gPool8p99_pool99Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0196 : BasePool := (.node gPool8p99_pool99Part0192
    gPool8p99_pool99Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0197 : BasePool := (.leaf ⟨((-1285, 9716, 2012), (9820,
    955,
    1660), (1420, 2188, -9659)), 1, 6, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0198 : BasePool := (.leaf ⟨((-395, 1240, 9920), (-7192,
    -6931, 580), (6944, -7108, 1165)), 2, 1, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0199 : BasePool := (.node gPool8p99_pool99Part0197
    gPool8p99_pool99Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0200 : BasePool := (.leaf ⟨((-6061, -7960, 52), (2552,
    -2005, -9464), (7540, -5720, 3245)), 2, 2, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0201 : BasePool := (.leaf ⟨((8627, 3980, 3136), (1420,
    4045,
    -9040), (-4864, 8240, 2923)), 2, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0202 : BasePool := (.node gPool8p99_pool99Part0200
    gPool8p99_pool99Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0203 : BasePool := (.node gPool8p99_pool99Part0199
    gPool8p99_pool99Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0204 : BasePool := (.node gPool8p99_pool99Part0196
    gPool8p99_pool99Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0205 : BasePool := (.leaf ⟨((661, 3760, 9248), (3248,
    -8845,
    3364), (9440, 2780, -1805)), 2, 2, 19,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0206 : BasePool := (.leaf ⟨((-2803, -400, -9596), (-80,
    -9995, 440), (-9604, 200, 2797)), 2, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0207 : BasePool := (.node gPool8p99_pool99Part0205
    gPool8p99_pool99Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0208 : BasePool := (.leaf ⟨((3451, -8468, -4060), (-4060,
    2555, -8780), (8468, 4676, -2555)), 2, 4, 16,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0209 : BasePool := (.leaf ⟨((-8845, -580, -4640), (-1340,
    -9197, 3704), (-4480, 3896, 8053)), 2, 5, 9,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0210 : BasePool := (.node gPool8p99_pool99Part0208
    gPool8p99_pool99Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0211 : BasePool := (.node gPool8p99_pool99Part0207
    gPool8p99_pool99Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0212 : BasePool := (.leaf ⟨((-245, 9544, -2992), (-4280,
    2605, 8660), (9040, 1492, 4019)),
    2, 6, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0213 : BasePool := (.leaf ⟨((5365, 5104, 6728), (-3920,
    -5555, 7340), (7480, -6572, -979)), 2, 6,
    8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0214 : BasePool := (.node gPool8p99_pool99Part0212
    gPool8p99_pool99Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0215 : BasePool := (.leaf ⟨((5755, -7340, 3620), (4700,
    6587, 5884), (-6700, -1684, 7237)), 2, 6,
    11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0216 : BasePool := (.leaf ⟨((365, -2152, -9764), (1880,
    9611, -2048), (9820, -1760, 755)), 2, 6, 12,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0217 : BasePool := (.node gPool8p99_pool99Part0215
    gPool8p99_pool99Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0218 : BasePool := (.node gPool8p99_pool99Part0214
    gPool8p99_pool99Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0219 : BasePool := (.node gPool8p99_pool99Part0211
    gPool8p99_pool99Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0220 : BasePool := (.node gPool8p99_pool99Part0204
    gPool8p99_pool99Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0221 : BasePool := (.leaf ⟨((4805, -5620, -6740), (7780,
    -827, 6236), (-4060,
    -8236, 3973)), 2, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0222 : BasePool := (.leaf ⟨((-2765, 9376, 2132), (-8320,
    -3445, 4360), (4820, -568,
    8749)), 2, 6, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0223 : BasePool := (.node gPool8p99_pool99Part0221
    gPool8p99_pool99Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0224 : BasePool := (.leaf ⟨((-6349, -2432, -7340), (4960,
    6005, -6280), (5932,
    -7624, -2605)), 4, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0225 : BasePool := (.leaf ⟨((3245, -8840, -3380), (-8008,
    -4469, 4000), (-5044,
    1408, -8525)), 4, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0226 : BasePool := (.node gPool8p99_pool99Part0224
    gPool8p99_pool99Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0227 : BasePool := (.node gPool8p99_pool99Part0223
    gPool8p99_pool99Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0228 : BasePool := (.leaf ⟨((1723, 9764, 1340), (-2764,
    -827, 9580),
    (9460, -2020, 2555)), 4, 1, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0229 : BasePool := (.leaf ⟨((3539, 6040, -7148), (-9352,
    2005, -2936),
    (-340, 7720, 6355)), 4, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0230 : BasePool := (.node gPool8p99_pool99Part0228
    gPool8p99_pool99Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0231 : BasePool := (.leaf ⟨((6131, 7780, 1408), (7708,
    -5485, -3256),
    (-1760, 3080, -9355)), 4, 2, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0232 : BasePool := (.leaf ⟨((-43, 4024, 9160), (1576,
    -9043,
    3980), (9880,
    1460, -595)), 4, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0233 : BasePool := (.node gPool8p99_pool99Part0231
    gPool8p99_pool99Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0234 : BasePool := (.node gPool8p99_pool99Part0230
    gPool8p99_pool99Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0235 : BasePool := (.node gPool8p99_pool99Part0227
    gPool8p99_pool99Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0236 : BasePool := (.leaf ⟨((3443, 7876, -5120), (4924,
    -6157,
    -6160), (-8000, -400, -5995)), 4, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0237 : BasePool := (.leaf ⟨((9811, 1352, -1420), (-1960,
    6955,
    -6920), (52, 7064, 7085)), 4, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0238 : BasePool := (.node gPool8p99_pool99Part0236
    gPool8p99_pool99Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0239 : BasePool := (.leaf ⟨((2803, -8704, -4060), (8896,
    3947,
    -2320), (3620, -2960, 8845)), 4, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0240 : BasePool := (.leaf ⟨((-2059, 9712, 1240), (-2320,
    -1715,
    9580), (9512, 1684, 2605)), 4, 4, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0241 : BasePool := (.node gPool8p99_pool99Part0239
    gPool8p99_pool99Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0242 : BasePool := (.node gPool8p99_pool99Part0238
    gPool8p99_pool99Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0243 : BasePool := (.leaf ⟨((-493, -7976, -6020),
    (9976, -43, -760), (580, -6040, 7955)), 4, 4, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0244 : BasePool := (.leaf ⟨((325, 7700, 6380), (-2332,
    -6149, 7540), (9724, -1732, 1595)), 4, 4, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0245 : BasePool := (.node gPool8p99_pool99Part0243
    gPool8p99_pool99Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0246 : BasePool := (.leaf ⟨((5755, 7340, 3620), (-4700,
    6587, -5884), (-6700, 1684, 7237)), 4, 5, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0247 : BasePool := (.leaf ⟨((1915, -8236, 5348), (-9820,
    -1595, 1060), (-20, -5452, -8389)), 4, 6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0248 : BasePool := (.node gPool8p99_pool99Part0246
    gPool8p99_pool99Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0249 : BasePool := (.node gPool8p99_pool99Part0245
    gPool8p99_pool99Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0250 : BasePool := (.node gPool8p99_pool99Part0242
    gPool8p99_pool99Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0251 : BasePool := (.node gPool8p99_pool99Part0235
    gPool8p99_pool99Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0252 : BasePool := (.node gPool8p99_pool99Part0220
    gPool8p99_pool99Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0253 : BasePool := (.node gPool8p99_pool99Part0189
    gPool8p99_pool99Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0254 : BasePool := (.node gPool8p99_pool99Part0126
    gPool8p99_pool99Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0255 : BasePool := (.leaf ⟨((1805, -9248, 3364), (9440,
    661,
    -3248), (2780, 3760, 8845)), 4, 6, 11,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0256 : BasePool := (.leaf ⟨((-8845, -4388, -1616),
    (-4060,
    5491, 7312), (-2320, 7120, -6635)), 4, 6, 12,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0257 : BasePool := (.node gPool8p99_pool99Part0255
    gPool8p99_pool99Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0258 : BasePool := (.leaf ⟨((245, 8848, -4664), (5840,
    3661,
    7252), (8120, -2900, -5075)), 4, 6, 22,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0259 : BasePool := (.leaf ⟨((-6395, 6460, 4180), (6460,
    1555, 7480), (4180, 7480, -5165)), 1, 0, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0260 : BasePool := (.node gPool8p99_pool99Part0258
    gPool8p99_pool99Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0261 : BasePool := (.node gPool8p99_pool99Part0257
    gPool8p99_pool99Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0262 : BasePool := (.leaf ⟨((-9975, 630, 450), (-18,
    5625,
    -8274), (-774, -8250, -5607)), 0, 2, 4,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0263 : BasePool := (.leaf ⟨((3177, 3510, 8814), (-6786,
    -5655, 4698), (6630, -7470, 585)), 0, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0264 : BasePool := (.node gPool8p99_pool99Part0262
    gPool8p99_pool99Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0265 : BasePool := (.leaf ⟨((-3277, -8236, 4640), (-5036,
    5677, 6520), (-8000, -200, -6005)), 1, 1, 16,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0266 : BasePool := (.leaf ⟨((-685, 5720, 8180), (7064,
    -5515, 4448), (7052, 6080, -3661)), 1, 3, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0267 : BasePool := (.node gPool8p99_pool99Part0265
    gPool8p99_pool99Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0268 : BasePool := (.node gPool8p99_pool99Part0264
    gPool8p99_pool99Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0269 : BasePool := (.node gPool8p99_pool99Part0261
    gPool8p99_pool99Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0270 : BasePool := (.leaf ⟨((4309, 8488, -3080), (6280,
    -365, 7780), (6488, -5284, -5485)),
    1, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0271 : BasePool := (.leaf ⟨((1229, -9772, 1760), (6700,
    2125, 7120), (-7328, 304, 6805)), 1, 4, 4,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0272 : BasePool := (.node gPool8p99_pool99Part0270
    gPool8p99_pool99Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0273 : BasePool := (.leaf ⟨((3205, -6140, -7220), (9260,
    3653, 1004), (2020, -7004, 6853)), 1, 5, 2,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0274 : BasePool := (.leaf ⟨((-8555, -1520, -4960),
    (-5104,
    755, 8572), (-928, 9860, -1421)), 2, 3, 22,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0275 : BasePool := (.node gPool8p99_pool99Part0273
    gPool8p99_pool99Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0276 : BasePool := (.node gPool8p99_pool99Part0272
    gPool8p99_pool99Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0277 : BasePool := (.leaf ⟨((6637, 6184, 4220), (-3784,
    7637, -5240), (-6460, 1880, 7405)),
    2, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0278 : BasePool := (.leaf ⟨((-6349, 5932, 4960), (-7340,
    -2605, -6280), (-2432, -7624, 6005)), 4,
    4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0279 : BasePool := (.node gPool8p99_pool99Part0277
    gPool8p99_pool99Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0280 : BasePool := (.leaf ⟨((-4909, -4088, -7700),
    (-8680,
    3115, 3880), (812, 8584, -5075)), 4,
    4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0281 : BasePool := (.leaf ⟨((6469, -892, 7580), (-5300,
    -7675, 3620), (5492, -6356, -5435)), 4, 4,
    17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0282 : BasePool := (.node gPool8p99_pool99Part0280
    gPool8p99_pool99Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0283 : BasePool := (.node gPool8p99_pool99Part0279
    gPool8p99_pool99Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0284 : BasePool := (.node gPool8p99_pool99Part0276
    gPool8p99_pool99Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0285 : BasePool := (.node gPool8p99_pool99Part0269
    gPool8p99_pool99Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0286 : BasePool := (.leaf ⟨((-5075, -8404, 1928), (6380,
    -5165, -5720),
    (5800, -1672, 7979)), 4, 5, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0287 : BasePool := (.leaf ⟨((-3879, 8250, 4122), (3630,
    -2745, 8910), (8478,
    4950, -1929)), 0, 3, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0288 : BasePool := (.node gPool8p99_pool99Part0286
    gPool8p99_pool99Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0289 : BasePool := (.leaf ⟨((-5965, 4880, 6380), (3664,
    8725, -3248),
    (-7148, 400, -6989)), 1, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0290 : BasePool := (.leaf ⟨((8821, 4672, -680), (-4640,
    8845, 580), (872,
    -196, 9965)), 1, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0291 : BasePool := (.node gPool8p99_pool99Part0289
    gPool8p99_pool99Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0292 : BasePool := (.node gPool8p99_pool99Part0288
    gPool8p99_pool99Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0293 : BasePool := (.leaf ⟨((8627, -3136, -3980), (4864,
    2923, 8240),
    (-1420, -9040, 4045)), 2, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0294 : BasePool := (.leaf ⟨((-4045, -9040, -1420), (1760,
    755, -9820),
    (8980, -4220, 1285)), 1, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0295 : BasePool := (.node gPool8p99_pool99Part0293
    gPool8p99_pool99Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0296 : BasePool := (.leaf ⟨((9715, 2236, 848), (580,
    -5645,
    8240),
    (2320, -7952, -5611)), 2, 5, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0297 : BasePool := (.leaf ⟨((5675, -8120, -1400), (7336,
    4205, 5348),
    (-3752, -4060, 8339)), 4, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0298 : BasePool := (.node gPool8p99_pool99Part0296
    gPool8p99_pool99Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0299 : BasePool := (.node gPool8p99_pool99Part0295
    gPool8p99_pool99Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0300 : BasePool := (.node gPool8p99_pool99Part0292
    gPool8p99_pool99Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0301 : BasePool := (.leaf ⟨((3539, -6040, -7148),
    (9352, 2005, 2936), (-340, -7720, 6355)), 2, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0302 : BasePool := (.leaf ⟨((-8635, 580, 5020), (1708,
    -9019, 3980), (4756, 4292, 7685)), 4, 4, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0303 : BasePool := (.node gPool8p99_pool99Part0301
    gPool8p99_pool99Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0304 : BasePool := (.leaf ⟨((-4165, 8180, 3980), (-8452,
    -1861, -5020), (-3364, -5452, 7685)), 1, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0305 : BasePool := (.leaf ⟨((7315, -6428, 2296), (-6820,
    -7021, 2072), (280, -3080, -9515)), 1, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0306 : BasePool := (.node gPool8p99_pool99Part0304
    gPool8p99_pool99Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0307 : BasePool := (.node gPool8p99_pool99Part0303
    gPool8p99_pool99Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0308 : BasePool := (.leaf ⟨((-7435, 6280,
    2320), (2696, -365, 9628), (6128, 7780, -1421)), 4, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0309 : BasePool := (.leaf ⟨((6157, 7424, 2660),
    (2176, -4843, 8480), (7580, -4640, -4595)), 4, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0310 : BasePool := (.node gPool8p99_pool99Part0308
    gPool8p99_pool99Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0311 : BasePool := (.leaf ⟨((725, -9512, 3016),
    (-5800, 2059, 7888), (-8120, -2320, -5365)), 4, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0312 : BasePool := (.leaf ⟨((5491, -5312, 6460),
    (5600, 8075, 1880), (-6212, 2584, 7405)), 1, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0313 : BasePool := (.node gPool8p99_pool99Part0311
    gPool8p99_pool99Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0314 : BasePool := (.node gPool8p99_pool99Part0310
    gPool8p99_pool99Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0315 : BasePool := (.node gPool8p99_pool99Part0307
    gPool8p99_pool99Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0316 : BasePool := (.node gPool8p99_pool99Part0300
    gPool8p99_pool99Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0317 : BasePool := (.node gPool8p99_pool99Part0285
    gPool8p99_pool99Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0318 : BasePool := (.leaf ⟨((3475, 3676, 8632), (-9380,
    1165, 3280), (200, -9232, 3851)), 1, 6, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0319 : BasePool := (.leaf ⟨((-4045, 8240, 3980), (9040,
    2923, 3136), (1420, 4864, -8627)), 1, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0320 : BasePool := (.node gPool8p99_pool99Part0318
    gPool8p99_pool99Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0321 : BasePool := (.leaf ⟨((-4907, -3176, 8120), (824,
    9107, 4060), (-8680, 2660, -4205)), 2, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0322 : BasePool := (.leaf ⟨((-4085, -5720, -7120), (8536,
    -5165, -748), (-3248, -6380, 6989)), 2, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0323 : BasePool := (.node gPool8p99_pool99Part0321
    gPool8p99_pool99Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0324 : BasePool := (.node gPool8p99_pool99Part0320
    gPool8p99_pool99Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0325 : BasePool := (.leaf ⟨((2605, -620, -9640), (8236,
    -5075, 2552), (-5048, -8600, -811)), 2, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0326 : BasePool := (.leaf ⟨((3643, -8060, 4676), (6700,
    5755, 4700), (-6476, 1420, 7493)), 2, 3, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0327 : BasePool := (.node gPool8p99_pool99Part0325
    gPool8p99_pool99Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0328 : BasePool := (.leaf ⟨((-8635, -1708, 4756), (580,
    9019, 4292), (-5020, 3980, -7685)), 2, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0329 : BasePool := (.leaf ⟨((7085, -6388, 3016), (-5620,
    -2509, 7888), (-4280, -7280, -5365)), 2, 5, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0330 : BasePool := (.node gPool8p99_pool99Part0328
    gPool8p99_pool99Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0331 : BasePool := (.node gPool8p99_pool99Part0327
    gPool8p99_pool99Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0332 : BasePool := (.node gPool8p99_pool99Part0324
    gPool8p99_pool99Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0333 : BasePool := (.leaf ⟨((2059, 9512, -2320), (9640,
    -1555, 2180), (1712, -2684, -9485)), 4, 1,
    2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0334 : BasePool := (.leaf ⟨((3115, 6920, -6520), (-3112,
    -5741, -7580), (-8984, 4388, 365)), 4, 1, 19,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0335 : BasePool := (.node gPool8p99_pool99Part0333
    gPool8p99_pool99Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0336 : BasePool := (.leaf ⟨((365, 6520, -7580), (-8984,
    -3115, -3112), (-4388, 6920, 5741)), 4, 2,
    13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0337 : BasePool := (.leaf ⟨((-1525, 3952, 9064), (-400,
    9139, -4052), (-9880, -980, -1235)), 4, 6, 3,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0338 : BasePool := (.node gPool8p99_pool99Part0336
    gPool8p99_pool99Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0339 : BasePool := (.node gPool8p99_pool99Part0335
    gPool8p99_pool99Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0340 : BasePool := (.leaf ⟨((8845, 4540, -1120), (-4292,
    6931, -5800), (-1856, 5608, 8075)),
    2, 4, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0341 : BasePool := (.leaf ⟨((-2317, -6820, 6944), (-6820,
    -3955, -6160), (6944, -6160, -3733)), 1,
    2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0342 : BasePool := (.node gPool8p99_pool99Part0340
    gPool8p99_pool99Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0343 : BasePool := (.leaf ⟨((2005, 7720, 6040), (-2936,
    6355, -7148), (-9352, -340, 3539)), 1,
    2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0344 : BasePool := (.leaf ⟨((3245, -280, 9460), (1576,
    -9845, -832), (9332, 1760, -3149)), 2, 2, 4,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0345 : BasePool := (.node gPool8p99_pool99Part0343
    gPool8p99_pool99Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0346 : BasePool := (.node gPool8p99_pool99Part0342
    gPool8p99_pool99Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0347 : BasePool := (.node gPool8p99_pool99Part0339
    gPool8p99_pool99Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0348 : BasePool := (.node gPool8p99_pool99Part0332
    gPool8p99_pool99Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0349 : BasePool := (.leaf ⟨((-3221, 8320, -4528), (-4672,
    2765, 8404),
    (8240, 4820, 2995)), 2, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0350 : BasePool := (.leaf ⟨((2885, 8516, -4388), (-9580,
    2555, -1340), (-20,
    4588, 8891)), 2, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0351 : BasePool := (.node gPool8p99_pool99Part0349
    gPool8p99_pool99Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0352 : BasePool := (.leaf ⟨((-3595, 7792, -5144), (-3440,
    4019, 8492),
    (8680, 4820, 1235)), 4, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0353 : BasePool := (.leaf ⟨((-7955, 760, 6020), (-6040,
    -43,
    -7976), (-580,
    -9976, 493)), 2, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0354 : BasePool := (.node gPool8p99_pool99Part0352
    gPool8p99_pool99Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0355 : BasePool := (.node gPool8p99_pool99Part0351
    gPool8p99_pool99Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0356 : BasePool := (.leaf ⟨((5755, 2540, -7780), (1508,
    9019, 4060),
    (8044, -3508, 4805)), 4, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0357 : BasePool := (.leaf ⟨((-2005, 9800, -200), (-200,
    -245, -10000), (-9800,
    -2000, 245)), 2, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0358 : BasePool := (.node gPool8p99_pool99Part0356
    gPool8p99_pool99Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0359 : BasePool := (.leaf ⟨((-729, -9978, 90), (-9678,
    729,
    2430), (-2430,
    90, -9705)), 0, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0360 : BasePool := (.leaf ⟨((-7027, 164, -7120), (6236,
    4973, -6040), (3440, -8680,
    -3595)), 1, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0361 : BasePool := (.node gPool8p99_pool99Part0359
    gPool8p99_pool99Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0362 : BasePool := (.node gPool8p99_pool99Part0358
    gPool8p99_pool99Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0363 : BasePool := (.node gPool8p99_pool99Part0355
    gPool8p99_pool99Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0364 : BasePool := (.leaf ⟨((-4781, 3892, -7880), (8780,
    1715,
    -4480), (-392, -9056, -4235)), 1, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0365 : BasePool := (.leaf ⟨((3917, 4556, 8000), (-7756,
    6317, 200),
    (-4960, -6280, 6005)), 1, 1, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0366 : BasePool := (.node gPool8p99_pool99Part0364
    gPool8p99_pool99Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0367 : BasePool := (.leaf ⟨((1925, 9380, 2900), (9716,
    -2245, 812),
    (1412, 2660, -9541)), 1, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0368 : BasePool := (.leaf ⟨((-955, -1660, -9820), (2188,
    -9659, 1420), (-9716,
    -2012, 1285)), 1, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0369 : BasePool := (.node gPool8p99_pool99Part0367
    gPool8p99_pool99Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0370 : BasePool := (.node gPool8p99_pool99Part0366
    gPool8p99_pool99Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0371 : BasePool := (.leaf ⟨((3605, -9328, -304), (9040,
    3571,
    -2372), (2320, 580, 9715)), 1, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0372 : BasePool := (.leaf ⟨((2885, 8516, 4388), (-9580,
    2555, 1340),
    (20, -4588, 8891)), 1, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0373 : BasePool := (.node gPool8p99_pool99Part0371
    gPool8p99_pool99Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0374 : BasePool := (.leaf ⟨((1901, -9820, 232), (668,
    365,
    9976),
    (-9800, -1880, 725)), 2, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0375 : BasePool := (.leaf ⟨((2885, 7652, 5764), (-4180,
    -4411, 7948), (8620,
    -4700, 1925)), 2, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0376 : BasePool := (.node gPool8p99_pool99Part0374
    gPool8p99_pool99Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0377 : BasePool := (.node gPool8p99_pool99Part0373
    gPool8p99_pool99Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0378 : BasePool := (.node gPool8p99_pool99Part0370
    gPool8p99_pool99Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0379 : BasePool := (.node gPool8p99_pool99Part0363
    gPool8p99_pool99Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0380 : BasePool := (.node gPool8p99_pool99Part0348
    gPool8p99_pool99Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0381 : BasePool := (.node gPool8p99_pool99Part0317
    gPool8p99_pool99Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0382 : BasePool := (.leaf ⟨((2939,
    7052, 6460), (-3620, -5435, 7580), (8852, -4564, 955)), 2, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0383 : BasePool := (.leaf ⟨((-1715, 8780,
    4480), (-9580, -2555, 1340), (2320, -4060, 8845)), 3, 0, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0384 : BasePool := (.node gPool8p99_pool99Part0382
    gPool8p99_pool99Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0385 : BasePool := (.leaf ⟨((-2439,
    3090, -9198), (-150, -9495, -3150), (-9702, -630, 2361)), 0, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0386 : BasePool := (.leaf ⟨((-4085,
    7120, -5720), (-3248, -6989, -6380), (-8536, -748, 5165)), 1, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0387 : BasePool := (.node gPool8p99_pool99Part0385
    gPool8p99_pool99Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0388 : BasePool := (.node gPool8p99_pool99Part0384
    gPool8p99_pool99Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0389 : BasePool := (.leaf ⟨((1555, -9860, -680), (-5372,
    -1421, 8320), (-8296, -928, -5515)), 1, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0390 : BasePool := (.leaf ⟨((-9491, 580, 3112), (-188,
    9715,
    -2384), (-3160, -2320, -9205)), 1, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0391 : BasePool := (.node gPool8p99_pool99Part0389
    gPool8p99_pool99Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0392 : BasePool := (.leaf ⟨((-1235, 9880, -980), (-9064,
    -1525, -3952), (-4052, 400, 9139)), 1, 2, 18,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0393 : BasePool := (.leaf ⟨((3245, -6520, 6860), (7736,
    6005, 2048), (-5452, 4640, 6989)), 1, 2, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0394 : BasePool := (.node gPool8p99_pool99Part0392
    gPool8p99_pool99Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0395 : BasePool := (.node gPool8p99_pool99Part0391
    gPool8p99_pool99Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0396 : BasePool := (.node gPool8p99_pool99Part0388
    gPool8p99_pool99Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0397 : BasePool := (.leaf ⟨((-5965, -3520, 7220), (-2176,
    9365, 2768), (-7732, 80, -6349)),
    1, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0398 : BasePool := (.leaf ⟨((2387, 7880, 5684), (-40,
    -5845,
    8120), (9716, -1960, -1363)), 1, 3,
    15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0399 : BasePool := (.node gPool8p99_pool99Part0397
    gPool8p99_pool99Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0400 : BasePool := (.leaf ⟨((-4165, -2380, 8780), (-8092,
    5381, -2380), (-4156, -8092, -4165)),
    1, 4, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0401 : BasePool := (.leaf ⟨((365, 7580, -6520), (4388,
    5741,
    6920), (8984, -3112, -3115)), 1, 4, 9,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0402 : BasePool := (.node gPool8p99_pool99Part0400
    gPool8p99_pool99Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0403 : BasePool := (.node gPool8p99_pool99Part0399
    gPool8p99_pool99Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0404 : BasePool := (.leaf ⟨((4165, 6508, -6356), (-6020,
    -3269, -7292), (-6820, 6860,
    2555)), 1, 5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0405 : BasePool := (.leaf ⟨((-5995, -6160, 5120), (400,
    6157, 7876), (-8000, 4924, -3443)),
    1, 5, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0406 : BasePool := (.node gPool8p99_pool99Part0404
    gPool8p99_pool99Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0407 : BasePool := (.leaf ⟨((5165, 8492, -1144), (-4180,
    1331, -8992), (-7480, 5120,
    4235)), 1, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0408 : BasePool := (.leaf ⟨((-685, -9484, -3112), (-1420,
    -2995, 9440), (-9880, 1088,
    -1141)), 1, 5, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0409 : BasePool := (.node gPool8p99_pool99Part0407
    gPool8p99_pool99Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0410 : BasePool := (.node gPool8p99_pool99Part0406
    gPool8p99_pool99Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0411 : BasePool := (.node gPool8p99_pool99Part0403
    gPool8p99_pool99Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0412 : BasePool := (.node gPool8p99_pool99Part0396
    gPool8p99_pool99Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0413 : BasePool := (.leaf ⟨((-955, 8324, 5468), (-7220,
    3205, -6140), (-6860, -4532, 5701)), 1, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0414 : BasePool := (.leaf ⟨((-3445, -3832, 8576), (-4040,
    8851, 2332), (-8480, -2660, -4595)), 1, 6, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0415 : BasePool := (.node gPool8p99_pool99Part0413
    gPool8p99_pool99Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0416 : BasePool := (.leaf ⟨((7795, -6140, 1280),
    (6268, 7699, -1240), (-224, 1768, 9845)), 2, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0417 : BasePool := (.leaf ⟨((-1165, -9820, -1520),
    (-7588, -109, 6520), (-6416, 1912, -7435)), 2, 1, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0418 : BasePool := (.node gPool8p99_pool99Part0416
    gPool8p99_pool99Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0419 : BasePool := (.node gPool8p99_pool99Part0415
    gPool8p99_pool99Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0420 : BasePool := (.leaf ⟨((3451,
    -3332, 8780), (-2900, -9275, -2380), (8932, -1724, -4165)), 2, 1, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0421 : BasePool := (.leaf ⟨((-109,
    -6520, 7588), (-1912, -7435, -6416), (9820, -1520, -1165)), 2, 2, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0422 : BasePool := (.node gPool8p99_pool99Part0420
    gPool8p99_pool99Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0423 : BasePool := (.leaf ⟨((-6283, -6520, -4256), (4040,
    -7405, 5380), (-6656, 1660, 7283)), 2, 3, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0424 : BasePool := (.leaf ⟨((-4589, -7748, -4360),
    (-8060,
    1555, 5720), (-3752, 6136, -6955)), 2, 4, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0425 : BasePool := (.node gPool8p99_pool99Part0423
    gPool8p99_pool99Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0426 : BasePool := (.node gPool8p99_pool99Part0422
    gPool8p99_pool99Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0427 : BasePool := (.node gPool8p99_pool99Part0419
    gPool8p99_pool99Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0428 : BasePool := (.leaf ⟨((-8203, -4696, 3280), (-4904,
    2797, -8260), (2960, -8380, -4595)), 2,
    4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0429 : BasePool := (.leaf ⟨((6971, 5972, -3980), (-260,
    5755, 8180), (7172, -5596, 4165)), 2, 4, 16,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0430 : BasePool := (.node gPool8p99_pool99Part0428
    gPool8p99_pool99Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0431 : BasePool := (.leaf ⟨((-2125, 8000, 5620), (9632,
    2699, -200), (-1676, 5368, -8275)), 2, 4,
    24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0432 : BasePool := (.leaf ⟨((-6035, -4964, 6248), (2780,
    6035, 7480), (-7480, 6248, -2261)), 2, 5, 17,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0433 : BasePool := (.node gPool8p99_pool99Part0431
    gPool8p99_pool99Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0434 : BasePool := (.node gPool8p99_pool99Part0430
    gPool8p99_pool99Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0435 : BasePool := (.leaf ⟨((-2555, -8516, -4588), (9580,
    -2885, 20), (-1340, -4388, 8891)),
    2, 5, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0436 : BasePool := (.leaf ⟨((-3595, 6040, -7120), (-872,
    7379, 6700), (9296, 3028, -2125)), 3, 1,
    4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0437 : BasePool := (.node gPool8p99_pool99Part0435
    gPool8p99_pool99Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0438 : BasePool := (.leaf ⟨((3323, 8764, 3500), (-1036,
    4027, -9100), (-9380, 2660, 2245)), 3, 1,
    4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0439 : BasePool := (.leaf ⟨((7885, 6080, -980), (-5312,
    5909, -6080), (-3116, 5312, 7885)), 3, 1, 4,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0440 : BasePool := (.node gPool8p99_pool99Part0438
    gPool8p99_pool99Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0441 : BasePool := (.node gPool8p99_pool99Part0437
    gPool8p99_pool99Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0442 : BasePool := (.node gPool8p99_pool99Part0434
    gPool8p99_pool99Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0443 : BasePool := (.node gPool8p99_pool99Part0427
    gPool8p99_pool99Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0444 : BasePool := (.node gPool8p99_pool99Part0412
    gPool8p99_pool99Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0445 : BasePool := (.leaf ⟨((461, 2848, -9580), (-4640,
    8555, 2320),
    (8852, 4336, 1715)), 3, 1, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0446 : BasePool := (.leaf ⟨((-9101, -3868, -1520),
    (-2020,
    7315, -6520),
    (3632, -5624, -7435)), 3, 1, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0447 : BasePool := (.node gPool8p99_pool99Part0445
    gPool8p99_pool99Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0448 : BasePool := (.leaf ⟨((-3323, 9380, 1036), (3500,
    2245,
    -9100), (-8764, -2660, -4027)), 3, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0449 : BasePool := (.leaf ⟨((8683, 3920, -3056), (-4880,
    5555,
    -6740), (-944, 7340, 6733)), 3, 2, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0450 : BasePool := (.node gPool8p99_pool99Part0448
    gPool8p99_pool99Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0451 : BasePool := (.node gPool8p99_pool99Part0447
    gPool8p99_pool99Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0452 : BasePool := (.leaf ⟨((3277, 9164, 2320),
    (-9164, 2477, 3160), (2320, -3160, 9205)), 3, 4, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0453 : BasePool := (.leaf ⟨((-3269, -6508, -6860),
    (6020, 4165, -6820), (7292, -6356, 2555)), 3, 4, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0454 : BasePool := (.node gPool8p99_pool99Part0452
    gPool8p99_pool99Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0455 : BasePool := (.leaf ⟨((9541, 812, -2900),
    (2660, 2245, 9380), (1412, -9716, 1925)), 3, 4, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0456 : BasePool := (.leaf ⟨((1939, 548, -9800), (-2980,
    -9485, -1120), (-9352, 3136, -1675)), 3, 4, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0457 : BasePool := (.node gPool8p99_pool99Part0455
    gPool8p99_pool99Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0458 : BasePool := (.node gPool8p99_pool99Part0454
    gPool8p99_pool99Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0459 : BasePool := (.node gPool8p99_pool99Part0451
    gPool8p99_pool99Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0460 : BasePool := (.leaf ⟨((-6005,
    -6280, 4960), (200, -6317, -7756), (8000, -4556, 3917)), 3, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0461 : BasePool := (.leaf ⟨((2605, -9640,
    -620), (-9320, -2677, 2464), (-2540, -64, -9677)), 3, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0462 : BasePool := (.node gPool8p99_pool99Part0460
    gPool8p99_pool99Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0463 : BasePool := (.leaf ⟨((9205, 1136,
    -3752), (-3920, 2765, -8780), (40, 9548, 2989)), 3, 5, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0464 : BasePool := (.leaf ⟨((5621, -7472, -3560),
    (-3440, 1805, -9220), (7528, 6404, -1555)), 4, 1, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0465 : BasePool := (.node gPool8p99_pool99Part0463
    gPool8p99_pool99Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0466 : BasePool := (.node gPool8p99_pool99Part0462
    gPool8p99_pool99Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0467 : BasePool := (.leaf ⟨((-5701,
    -5468, -6140), (6860, 955, -7220), (4532, -8324, 3205)), 4, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0468 : BasePool := (.leaf ⟨((629, 9472,
    3160), (-8480, -1165, 5180), (5272, -3004, 7955)), 4, 1, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0469 : BasePool := (.node gPool8p99_pool99Part0467
    gPool8p99_pool99Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0470 : BasePool := (.leaf ⟨((7301,
    6268, 2740), (6380, -7685, 580), (2468, 1324, -9605)), 4, 1, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0471 : BasePool := (.leaf ⟨((2059, -2320,
    9512), (-9712, -1715, 1684), (1240, -9580, -2605)), 4, 2, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0472 : BasePool := (.node gPool8p99_pool99Part0470
    gPool8p99_pool99Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0473 : BasePool := (.node gPool8p99_pool99Part0469
    gPool8p99_pool99Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0474 : BasePool := (.node gPool8p99_pool99Part0466
    gPool8p99_pool99Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0475 : BasePool := (.node gPool8p99_pool99Part0459
    gPool8p99_pool99Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0476 : BasePool := (.leaf ⟨((389, -9860, -1652), (-5452,
    -1595, 8236), (-8380, 580, -5435)), 4, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0477 : BasePool := (.leaf ⟨((-2317, 6820, -6944), (6820,
    -3955, -6160), (-6944, -6160, -3733)), 4, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0478 : BasePool := (.node gPool8p99_pool99Part0476
    gPool8p99_pool99Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0479 : BasePool := (.leaf ⟨((43, -6040, 7976), (760,
    7955,
    6020), (-9976, 580, 493)), 4, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0480 : BasePool := (.leaf ⟨((-6587, 7340, -1684), (4700,
    5755, 6700), (5884, 3620, -7237)), 4, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0481 : BasePool := (.node gPool8p99_pool99Part0479
    gPool8p99_pool99Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0482 : BasePool := (.node gPool8p99_pool99Part0478
    gPool8p99_pool99Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0483 : BasePool := (.leaf ⟨((1267, 7844, 6080), (-5156,
    -4717, 7160), (8480, -4040, 3445)), 4, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0484 : BasePool := (.leaf ⟨((2939, -7052, 6460), (3620,
    -5435, -7580), (8852, 4564, 955)), 4, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0485 : BasePool := (.node gPool8p99_pool99Part0483
    gPool8p99_pool99Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0486 : BasePool := (.leaf ⟨((1555, 6404, -7528), (9220,
    1805, 3440), (3560, -7472, -5621)), 4, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0487 : BasePool := (.leaf ⟨((-6131, -1340, 7792), (4292,
    -8845, 1856), (6640, 4480, 5995)), 1, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0488 : BasePool := (.node gPool8p99_pool99Part0486
    gPool8p99_pool99Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0489 : BasePool := (.node gPool8p99_pool99Part0485
    gPool8p99_pool99Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0490 : BasePool := (.node gPool8p99_pool99Part0482
    gPool8p99_pool99Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0491 : BasePool := (.leaf ⟨((139, -4040, -9152), (-9848,
    1555, -836), (1760, 9020, -3955)), 1, 3,
    23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0492 : BasePool := (.leaf ⟨((-3445, 8576, -3832), (-8480,
    -4595, -2660), (-4040, 2332, 8851)), 1, 5, 11,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0493 : BasePool := (.node gPool8p99_pool99Part0491
    gPool8p99_pool99Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0494 : BasePool := (.leaf ⟨((2603, 9304, -2600), (-3896,
    -1453, -9100), (-8840, 3380, 3245)), 4, 1,
    24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0495 : BasePool := (.leaf ⟨((-7445, 6560, 1280), (-2912,
    -1459, -9460), (-6016, -7412, 2995)), 4, 4, 13,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0496 : BasePool := (.node gPool8p99_pool99Part0494
    gPool8p99_pool99Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0497 : BasePool := (.node gPool8p99_pool99Part0493
    gPool8p99_pool99Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0498 : BasePool := (.leaf ⟨((-59, -7700, -6388), (9988,
    325,
    -484), (580, -6380, 7685)), 2,
    3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0499 : BasePool := (.leaf ⟨((3115, 8680, -3880), (-7096,
    -595, -7028), (-6328, 4940, 5971)), 2, 2, 3,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0500 : BasePool := (.node gPool8p99_pool99Part0498
    gPool8p99_pool99Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0501 : BasePool := (.leaf ⟨((-9659, -1420, 2188), (-2012,
    -1285, -9716), (1660, -9820, 955)), 3, 2,
    20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0502 : BasePool := (.leaf ⟨((3475, 200, 9380), (1112,
    -9941,
    -200), (9316, 1112, -3475)), 4, 4, 1,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0503 : BasePool := (.node gPool8p99_pool99Part0501
    gPool8p99_pool99Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0504 : BasePool := (.node gPool8p99_pool99Part0500
    gPool8p99_pool99Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0505 : BasePool := (.node gPool8p99_pool99Part0497
    gPool8p99_pool99Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0506 : BasePool := (.node gPool8p99_pool99Part0490
    gPool8p99_pool99Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0507 : BasePool := (.node gPool8p99_pool99Part0475
    gPool8p99_pool99Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0508 : BasePool := (.node gPool8p99_pool99Part0444
    gPool8p99_pool99Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0509 : BasePool := (.node gPool8p99_pool99Part0381
    gPool8p99_pool99Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99Part0510 : BasePool := (.node gPool8p99_pool99Part0254
    gPool8p99_pool99Part0509)

/-- Generated certificate root. -/
noncomputable def pool99 : BasePool := gPool8p99_pool99Part0510

theorem pool99_ok : poolValid 23 29 dirs23 dirs29 pool99 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
