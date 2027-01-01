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
noncomputable abbrev gPool8p99_pool99_part_0000 : BasePool := (.leaf ⟨((1427, -5020, -8536), (-6940,
    5645, -4480), (7064, 6560, -2677)), 1, 3, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0001 : BasePool := (.leaf ⟨((139, -9152, -4040), (1760,
    -3955,
    9020), (-9848, -836, 1555)), 1, 4, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0002 : BasePool := (.node gPool8p99_pool99_part_0000
    gPool8p99_pool99_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0003 : BasePool := (.leaf ⟨((-1363, 9716, 1960), (5684,
    2387,
    -7880), (-8120, 40, -5845)), 2, 1, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0004 : BasePool := (.leaf ⟨((979, -7340, 6728), (6572,
    5555,
    5104),
    (-7480, 3920, 5365)), 2, 3, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0005 : BasePool := (.node gPool8p99_pool99_part_0003
    gPool8p99_pool99_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0006 : BasePool := (.node gPool8p99_pool99_part_0002
    gPool8p99_pool99_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0007 : BasePool := (.leaf ⟨((-2603, 8840, -3896), (2600,
    -3245, -9100), (-9304, -3380, -1453)), 3, 3, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0008 : BasePool := (.leaf ⟨((6955, 3752, 6136), (4360,
    4589, -7748), (-5720, 8060, 1555)), 3, 5, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0009 : BasePool := (.node gPool8p99_pool99_part_0007
    gPool8p99_pool99_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0010 : BasePool := (.leaf ⟨((-8525, -1900, 4880),
    (-5228, 3629, -7720), (-304, -9128, -4085)), 4, 4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0011 : BasePool := (.leaf ⟨((-6469, 2092, -7340),
    (-2780, 8315, 4820), (7108, 5156, -4795)), 4, 4, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0012 : BasePool := (.node gPool8p99_pool99_part_0010
    gPool8p99_pool99_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0013 : BasePool := (.node gPool8p99_pool99_part_0009
    gPool8p99_pool99_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0014 : BasePool := (.node gPool8p99_pool99_part_0006
    gPool8p99_pool99_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0015 : BasePool := (.leaf ⟨((1235, -5144, -8492), (8680,
    -3595, 3440), (-4820, -7792, 4019)), 4, 5, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0016 : BasePool := (.leaf ⟨((595, 7028, -7096), (4940,
    5971,
    6328), (8680, -3880, -3115)), 4, 5, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0017 : BasePool := (.node gPool8p99_pool99_part_0015
    gPool8p99_pool99_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0018 : BasePool := (.leaf ⟨((-5419, -4360, 7192), (8408,
    -2605, 4756), (-200, 8620, 5075)), 2, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0019 : BasePool := (.leaf ⟨((5125, 5380, 6700), (8396,
    -4795, -2572), (1828, 6940, -6971)), 1, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0020 : BasePool := (.node gPool8p99_pool99_part_0018
    gPool8p99_pool99_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0021 : BasePool := (.node gPool8p99_pool99_part_0017
    gPool8p99_pool99_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0022 : BasePool := (.leaf ⟨((-7929, -5922, -1470), (378,
    1929, -9810), (6090, -7830, -1305)), 0, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0023 : BasePool := (.leaf ⟨((8505, 3510, 3930), (450,
    6951,
    -7182), (-5250, 6282, 5751)), 0, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0024 : BasePool := (.node gPool8p99_pool99_part_0022
    gPool8p99_pool99_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0025 : BasePool := (.leaf ⟨((-7685, -6380, 580), (-1628,
    2821, 9460), (-6196, 7172, -3205)), 1, 1, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0026 : BasePool := (.leaf ⟨((8891, 4388, 1340), (20,
    2885,
    -9580), (-4588, 8516, 2555)), 1, 1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0027 : BasePool := (.node gPool8p99_pool99_part_0025
    gPool8p99_pool99_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0028 : BasePool := (.node gPool8p99_pool99_part_0024
    gPool8p99_pool99_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0029 : BasePool := (.node gPool8p99_pool99_part_0021
    gPool8p99_pool99_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0030 : BasePool := (.node gPool8p99_pool99_part_0014
    gPool8p99_pool99_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0031 : BasePool := (.leaf ⟨((8635, -4220, -2780), (-2548,
    -8389, 4820), (-4364, -3452,
    -8315)), 1, 1, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0032 : BasePool := (.leaf ⟨((8723, -2236, -4360), (764,
    -8173, 5720), (-4840, -5320,
    -6955)), 1, 1, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0033 : BasePool := (.node gPool8p99_pool99_part_0031
    gPool8p99_pool99_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0034 : BasePool := (.leaf ⟨((-7829, -4880, -3872),
    (-6128,
    4915, 6196), (-1120,
    7220, -6835)), 1, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0035 : BasePool := (.leaf ⟨((-9043, 1460, -4024), (3980,
    -595, -9160), (-1576,
    -9880, -43)), 1, 2, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0036 : BasePool := (.node gPool8p99_pool99_part_0034
    gPool8p99_pool99_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0037 : BasePool := (.node gPool8p99_pool99_part_0033
    gPool8p99_pool99_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0038 : BasePool := (.leaf ⟨((6125, 7784, 1412), (-7880,
    5845, 1960),
    (700, -2312, 9709)), 1, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0039 : BasePool := (.leaf ⟨((5755, 7300, 3700), (-2540,
    5893, -7676), (-7780,
    3476, 5243)), 1, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0040 : BasePool := (.node gPool8p99_pool99_part_0038
    gPool8p99_pool99_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0041 : BasePool := (.leaf ⟨((-5485, 2204, 8072), (2020,
    9715, -1280), (-8120,
    928, -5771)), 1, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0042 : BasePool := (.leaf ⟨((-6125, 700, 7880), (-1412,
    9709, -1960), (-7784, -2312,
    -5845)), 2, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0043 : BasePool := (.node gPool8p99_pool99_part_0041
    gPool8p99_pool99_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0044 : BasePool := (.node gPool8p99_pool99_part_0040
    gPool8p99_pool99_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0045 : BasePool := (.node gPool8p99_pool99_part_0037
    gPool8p99_pool99_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0046 : BasePool := (.leaf ⟨((-1595, -9860, -580), (-8492,
    1669,
    -5020), (5044, -308, -8635)), 2, 1, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0047 : BasePool := (.leaf ⟨((8309, 1760, -5288), (-4288,
    -4045,
    -8084), (-3560, 8980, -2605)), 2, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0048 : BasePool := (.node gPool8p99_pool99_part_0046
    gPool8p99_pool99_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0049 : BasePool := (.leaf ⟨((-4787, -3440, 8084), (-3440,
    9205, 1880), (-8084, -1880, -5587)), 2, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0050 : BasePool := (.leaf ⟨((7699, -6140, -1768), (-6268,
    -7795, -224), (-1240, 1280, -9845)), 2, 2, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0051 : BasePool := (.node gPool8p99_pool99_part_0049
    gPool8p99_pool99_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0052 : BasePool := (.node gPool8p99_pool99_part_0048
    gPool8p99_pool99_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0053 : BasePool := (.leaf ⟨((8845, 1120,
    -4540), (1856, 8075, 5608), (4292, -5800, 6931)), 2, 2, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0054 : BasePool := (.leaf ⟨((-3259, -8788,
    -3500), (-8380, 965, 5380), (-4388, 4684, -7675)), 2, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0055 : BasePool := (.node gPool8p99_pool99_part_0053
    gPool8p99_pool99_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0056 : BasePool := (.leaf ⟨((-3091,
    -9412, -1400), (260, -1555, 9880), (-9512, 3016, 725)), 2, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0057 : BasePool := (.leaf ⟨((2549, -4432,
    -8600), (5680, 7885, -2380), (7832, -4276, 4525)), 2, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0058 : BasePool := (.node gPool8p99_pool99_part_0056
    gPool8p99_pool99_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0059 : BasePool := (.node gPool8p99_pool99_part_0055
    gPool8p99_pool99_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0060 : BasePool := (.node gPool8p99_pool99_part_0052
    gPool8p99_pool99_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0061 : BasePool := (.node gPool8p99_pool99_part_0045
    gPool8p99_pool99_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0062 : BasePool := (.node gPool8p99_pool99_part_0030
    gPool8p99_pool99_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0063 : BasePool := (.leaf ⟨((-3205, -9460, 580), (7172,
    -2821, -6380), (6196, -1628, 7685)), 2, 4,
    22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0064 : BasePool := (.leaf ⟨((-8891, 4588, 20), (1340,
    2555,
    9580), (4388, 8516, -2885)), 2, 4, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0065 : BasePool := (.node gPool8p99_pool99_part_0063
    gPool8p99_pool99_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0066 : BasePool := (.leaf ⟨((9965, 872, 196), (-680,
    8821,
    -4672), (-580, 4640, 8845)), 2, 5, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0067 : BasePool := (.leaf ⟨((-5075, -4664, -7252), (8120,
    245, -5840), (2900, -8848, 3661)), 2, 5, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0068 : BasePool := (.node gPool8p99_pool99_part_0066
    gPool8p99_pool99_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0069 : BasePool := (.node gPool8p99_pool99_part_0065
    gPool8p99_pool99_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0070 : BasePool := (.leaf ⟨((-9485, -3164, -352), (2980,
    -8435, -4480), (1120, -4352, 8939)), 2, 5,
    11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0071 : BasePool := (.leaf ⟨((2995, 3700, -8800), (-1420,
    9293, 3424), (9440, 224, 3307)), 2, 5, 11,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0072 : BasePool := (.node gPool8p99_pool99_part_0070
    gPool8p99_pool99_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0073 : BasePool := (.leaf ⟨((5755, -1508, -8044), (-2540,
    9019, -3508), (7780, 4060, 4805)), 2, 5,
    19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0074 : BasePool := (.leaf ⟨((3947, 8896, -2320), (-8704,
    2803, -4060), (-2960, 3620, 8845)), 3, 1, 4,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0075 : BasePool := (.node gPool8p99_pool99_part_0073
    gPool8p99_pool99_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0076 : BasePool := (.node gPool8p99_pool99_part_0072
    gPool8p99_pool99_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0077 : BasePool := (.node gPool8p99_pool99_part_0069
    gPool8p99_pool99_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0078 : BasePool := (.leaf ⟨((7571, 1828, -6280), (4060,
    -8845, 2320), (-5128, -4304,
    -7435)), 3, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0079 : BasePool := (.leaf ⟨((9461, -1352, 2960), (-200,
    -9325, -3620), (3248, 3364,
    -8845)), 3, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0080 : BasePool := (.node gPool8p99_pool99_part_0078
    gPool8p99_pool99_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0081 : BasePool := (.leaf ⟨((-6733, -944, 7340), (3056,
    8683, 3920), (-6740, 4880,
    -5555)), 3, 1, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0082 : BasePool := (.leaf ⟨((6971, -5972, 3980), (260,
    5755,
    8180), (-7172, -5596,
    4165)), 3, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0083 : BasePool := (.node gPool8p99_pool99_part_0081
    gPool8p99_pool99_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0084 : BasePool := (.node gPool8p99_pool99_part_0080
    gPool8p99_pool99_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0085 : BasePool := (.leaf ⟨((1939, 9800, -548), (-9352,
    1675, -3136),
    (-2980, 1120, 9485)), 3, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0086 : BasePool := (.leaf ⟨((-8525, 5228, 304), (1900,
    3629,
    -9128), (-4880,
    -7720, -4085)), 3, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0087 : BasePool := (.node gPool8p99_pool99_part_0085
    gPool8p99_pool99_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0088 : BasePool := (.leaf ⟨((7885, -4276, 4432), (2380,
    -4525, -8600),
    (5680, 7832, -2549)), 3, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0089 : BasePool := (.leaf ⟨((-7405, 2584, 6212), (1880,
    -8075, 5600), (6460,
    5312, 5491)), 3, 5, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0090 : BasePool := (.node gPool8p99_pool99_part_0088
    gPool8p99_pool99_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0091 : BasePool := (.node gPool8p99_pool99_part_0087
    gPool8p99_pool99_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0092 : BasePool := (.node gPool8p99_pool99_part_0084
    gPool8p99_pool99_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0093 : BasePool := (.node gPool8p99_pool99_part_0077
    gPool8p99_pool99_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0094 : BasePool := (.leaf ⟨((4309, -2488, -8680),
    (6040, -6355, 4820), (-6712, -7316, -1235)), 4, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0095 : BasePool := (.leaf ⟨((-493, -6824, 7300),
    (-1624, -7157, -6800), (9860, -1520, -755)), 4, 1, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0096 : BasePool := (.node gPool8p99_pool99_part_0094
    gPool8p99_pool99_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0097 : BasePool := (.leaf ⟨((-5771, 1280,
    8072), (928, -9715, 2204), (8120, 2020, 5485)), 4, 2, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0098 : BasePool := (.leaf ⟨((-9997, -260, 304),
    (-260, -1555, -9880), (304, -9880, 1547)), 4, 2, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0099 : BasePool := (.node gPool8p99_pool99_part_0097
    gPool8p99_pool99_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0100 : BasePool := (.node gPool8p99_pool99_part_0096
    gPool8p99_pool99_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0101 : BasePool := (.leaf ⟨((5069,
    8308, 2320), (3700, -4525, 8120), (7792, -3256, -5365)), 4, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0102 : BasePool := (.leaf ⟨((8891, -4388,
    -1340), (-20, 2885, -9580), (4588, 8516, 2555)), 4, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0103 : BasePool := (.node gPool8p99_pool99_part_0101
    gPool8p99_pool99_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0104 : BasePool := (.leaf ⟨((2363, 9316,
    -2780), (-9716, 2363, -340), (340, 2780, 9605)), 4, 4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0105 : BasePool := (.leaf ⟨((5125, 4292, -7444),
    (1900, -9019, -3892), (-8380, 580, -5435)), 4, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0106 : BasePool := (.node gPool8p99_pool99_part_0104
    gPool8p99_pool99_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0107 : BasePool := (.node gPool8p99_pool99_part_0103
    gPool8p99_pool99_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0108 : BasePool := (.node gPool8p99_pool99_part_0100
    gPool8p99_pool99_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0109 : BasePool := (.leaf ⟨((-7955, -3004, -5272),
    (-5180,
    -1165, 8480), (-3160, 9472, -629)), 4, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0110 : BasePool := (.leaf ⟨((1805, 3364, -9248), (2780,
    8845, 3760), (9440, -3248, 661)), 4, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0111 : BasePool := (.node gPool8p99_pool99_part_0109
    gPool8p99_pool99_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0112 : BasePool := (.leaf ⟨((-9395, 3440, 20), (-2320,
    -6293, -7424), (-2540, -6976, 6707)), 4, 5, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0113 : BasePool := (.leaf ⟨((-8747, 3304, 3560), (-2696,
    2797, -9220), (-4040, -9020, -1555)), 2, 1, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0114 : BasePool := (.node gPool8p99_pool99_part_0112
    gPool8p99_pool99_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0115 : BasePool := (.node gPool8p99_pool99_part_0111
    gPool8p99_pool99_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0116 : BasePool := (.leaf ⟨((-1459, 6560, -7412), (-2912,
    -7445, -6016), (-9460, 1280, 2995)), 2, 2, 9,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0117 : BasePool := (.leaf ⟨((-7685, -6380, -580), (6404,
    -7675, -428), (-172, -700, 9979)), 2, 2, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0118 : BasePool := (.node gPool8p99_pool99_part_0116
    gPool8p99_pool99_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0119 : BasePool := (.leaf ⟨((9101, -3632, -2020), (1520,
    7435, -6520), (3868, 5624, 7315)), 3, 1, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0120 : BasePool := (.leaf ⟨((1555, -9220, -3560), (6404,
    -1805, 7472), (-7528, -3440, 5621)), 3, 2, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0121 : BasePool := (.node gPool8p99_pool99_part_0119
    gPool8p99_pool99_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0122 : BasePool := (.node gPool8p99_pool99_part_0118
    gPool8p99_pool99_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0123 : BasePool := (.node gPool8p99_pool99_part_0115
    gPool8p99_pool99_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0124 : BasePool := (.node gPool8p99_pool99_part_0108
    gPool8p99_pool99_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0125 : BasePool := (.node gPool8p99_pool99_part_0093
    gPool8p99_pool99_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0126 : BasePool := (.node gPool8p99_pool99_part_0062
    gPool8p99_pool99_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0127 : BasePool := (.leaf ⟨((-4205, -8932, 1624), (2660,
    499, 9632),
    (-8680, 4480, 2165)), 3, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0128 : BasePool := (.leaf ⟨((5755, 1508, 8044), (2540,
    9019,
    -3508), (-7780,
    4060, 4805)), 3, 5, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0129 : BasePool := (.node gPool8p99_pool99_part_0127
    gPool8p99_pool99_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0130 : BasePool := (.leaf ⟨((-6989, 3248, 6380), (-7120,
    -4085, -5720), (748,
    -8536, 5165)), 4, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0131 : BasePool := (.leaf ⟨((-3445, -9272, 1504), (7160,
    -3629, -5972), (6080, -980,
    7885)), 4, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0132 : BasePool := (.node gPool8p99_pool99_part_0130
    gPool8p99_pool99_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0133 : BasePool := (.node gPool8p99_pool99_part_0129
    gPool8p99_pool99_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0134 : BasePool := (.leaf ⟨((3277, 9040, -2764), (-2320,
    3605, 9040),
    (9164, -2320, 3277)), 2, 2, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0135 : BasePool := (.leaf ⟨((7445, 4960, 4480), (6560,
    -6707, -3476), (1280,
    5524, -8243)), 4, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0136 : BasePool := (.node gPool8p99_pool99_part_0134
    gPool8p99_pool99_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0137 : BasePool := (.leaf ⟨((-7237, 1684, -6700), (5884,
    6587, -4700),
    (3620, -7340, -5755)), 3, 1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0138 : BasePool := (.leaf ⟨((2059, 8240, -5288), (-7888,
    -1805, -5884),
    (-5800, 5380, 6125)), 3, 2, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0139 : BasePool := (.node gPool8p99_pool99_part_0137
    gPool8p99_pool99_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0140 : BasePool := (.node gPool8p99_pool99_part_0136
    gPool8p99_pool99_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0141 : BasePool := (.node gPool8p99_pool99_part_0133
    gPool8p99_pool99_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0142 : BasePool := (.leaf ⟨((4887, -7734, -4050),
    (5790, 6345, -5130), (6534, 162, 7575)), 0, 1, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0143 : BasePool := (.leaf ⟨((-4787, 8084, 3440), (-8084,
    -5587, 1880), (3440, -1880, 9205)), 4, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0144 : BasePool := (.node gPool8p99_pool99_part_0142
    gPool8p99_pool99_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0145 : BasePool := (.leaf ⟨((-6131, 7792, -1340),
    (-6640, -5995, -4480), (-4292, -1856, 8845)), 1, 1, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0146 : BasePool := (.leaf ⟨((8275, -3212, -4616),
    (5300, 1709, 8312), (-1880, -9320, 3115)), 1, 5, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0147 : BasePool := (.node gPool8p99_pool99_part_0145
    gPool8p99_pool99_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0148 : BasePool := (.node gPool8p99_pool99_part_0144
    gPool8p99_pool99_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0149 : BasePool := (.leaf ⟨((-2197,
    -8320, 5104), (3520, -5555, -7540), (9104, 140, 4147)), 2, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0150 : BasePool := (.leaf ⟨((1235, -6712,
    -7316), (-8680, -4309, 2488), (-4820, 6040, -6355)), 2, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0151 : BasePool := (.node gPool8p99_pool99_part_0149
    gPool8p99_pool99_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0152 : BasePool := (.leaf ⟨((-4595,
    -8480, 2660), (-4640, 4843, 7424), (-7580, 2176, -6157)), 2, 5, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0153 : BasePool := (.leaf ⟨((-3851,
    -1168, 9160), (8240, 4045, 3980), (-4168, 9076, -595)), 3, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0154 : BasePool := (.node gPool8p99_pool99_part_0152
    gPool8p99_pool99_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0155 : BasePool := (.node gPool8p99_pool99_part_0151
    gPool8p99_pool99_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0156 : BasePool := (.node gPool8p99_pool99_part_0148
    gPool8p99_pool99_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0157 : BasePool := (.node gPool8p99_pool99_part_0141
    gPool8p99_pool99_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0158 : BasePool := (.leaf ⟨((3347, -680, -9404), (-6920,
    -6955, -1960), (-6404, 7160, -2797)), 4,
    2, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0159 : BasePool := (.leaf ⟨((-4205, -4060, 8120), (-8540,
    -1267, -5056), (3080, -9056, -2933)), 4, 5,
    17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0160 : BasePool := (.node gPool8p99_pool99_part_0158
    gPool8p99_pool99_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0161 : BasePool := (.leaf ⟨((-7955, 5272, -3004), (3160,
    -629, -9472), (-5180, -8480, -1165)),
    2, 5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0162 : BasePool := (.leaf ⟨((365, 3620, 9320), (-9692,
    2419,
    -560), (-2456, -9008, 3595)), 1, 1,
    17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0163 : BasePool := (.node gPool8p99_pool99_part_0161
    gPool8p99_pool99_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0164 : BasePool := (.node gPool8p99_pool99_part_0160
    gPool8p99_pool99_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0165 : BasePool := (.leaf ⟨((-4909, 4088, 7700), (8680,
    3115, 3880), (-812, 8584,
    -5075)), 1, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0166 : BasePool := (.leaf ⟨((-5683, -1760, -8044),
    (-3520,
    9355, 440), (7444, 3080,
    -5933)), 3, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0167 : BasePool := (.node gPool8p99_pool99_part_0165
    gPool8p99_pool99_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0168 : BasePool := (.leaf ⟨((5125, -5620, -6500), (-8324,
    -5125, -2132), (-2132,
    6500, -7301)), 3, 2, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0169 : BasePool := (.leaf ⟨((-1229, 4928, -8620), (9920,
    235, -1280), (-428, -8704,
    -4915)), 4, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0170 : BasePool := (.node gPool8p99_pool99_part_0168
    gPool8p99_pool99_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0171 : BasePool := (.node gPool8p99_pool99_part_0167
    gPool8p99_pool99_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0172 : BasePool := (.node gPool8p99_pool99_part_0164
    gPool8p99_pool99_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0173 : BasePool := (.leaf ⟨((-1235, -8680, 4820), (5144,
    3595,
    7792), (-8492, 3440, 4019)), 4, 2, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0174 : BasePool := (.leaf ⟨((-4499, 8540, -2632), (8932,
    4205,
    -1624), (-280, -3080, -9515)), 4, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0175 : BasePool := (.node gPool8p99_pool99_part_0173
    gPool8p99_pool99_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0176 : BasePool := (.leaf ⟨((4393, 6670, 6026), (-5474,
    -3335, 7682), (7130, -6670, 2185)), 2, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0177 : BasePool := (.leaf ⟨((3177, -3510, -8814), (6786,
    -5655,
    4698), (-6630, -7470, 585)), 0, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0178 : BasePool := (.node gPool8p99_pool99_part_0176
    gPool8p99_pool99_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0179 : BasePool := (.node gPool8p99_pool99_part_0175
    gPool8p99_pool99_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0180 : BasePool := (.leaf ⟨((2827, 9160, -2864),
    (9400, -3245, -1100), (-1936, -2380, -9523)), 1, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0181 : BasePool := (.leaf ⟨((-4717, 7160, 5156),
    (-4040, 3445, -8480), (-7844, -6080, 1267)), 1, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0182 : BasePool := (.node gPool8p99_pool99_part_0180
    gPool8p99_pool99_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0183 : BasePool := (.leaf ⟨((-1397, 7480,
    6496), (-4360, -6355, 6380), (8896, -1940, 4147)), 1, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0184 : BasePool := (.leaf ⟨((6131, -7780, -1408),
    (-7708, -5485, -3256), (1760, 3080, -9355)), 1, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0185 : BasePool := (.node gPool8p99_pool99_part_0183
    gPool8p99_pool99_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0186 : BasePool := (.node gPool8p99_pool99_part_0182
    gPool8p99_pool99_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0187 : BasePool := (.node gPool8p99_pool99_part_0179
    gPool8p99_pool99_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0188 : BasePool := (.node gPool8p99_pool99_part_0172
    gPool8p99_pool99_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0189 : BasePool := (.node gPool8p99_pool99_part_0157
    gPool8p99_pool99_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0190 : BasePool := (.leaf ⟨((235, -9920, -1280), (-6976,
    755, -7132), (7168, 1060, -6899)), 1, 3, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0191 : BasePool := (.leaf ⟨((-1595, 5452, 8236), (9860,
    389,
    1652), (580, 8380, -5435)), 1, 5, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0192 : BasePool := (.node gPool8p99_pool99_part_0190
    gPool8p99_pool99_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0193 : BasePool := (.leaf ⟨((1555, 4792, 8644), (-5240,
    7819, -3392), (-8380, -4000, 3725)), 1, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0194 : BasePool := (.leaf ⟨((1915, -7868, -5876), (-3380,
    -6149, 7132), (-9220, 620, -3835)), 1, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0195 : BasePool := (.node gPool8p99_pool99_part_0193
    gPool8p99_pool99_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0196 : BasePool := (.node gPool8p99_pool99_part_0192
    gPool8p99_pool99_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0197 : BasePool := (.leaf ⟨((-1285, 9716, 2012), (9820,
    955,
    1660), (1420, 2188, -9659)), 1, 6, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0198 : BasePool := (.leaf ⟨((-395, 1240, 9920), (-7192,
    -6931, 580), (6944, -7108, 1165)), 2, 1, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0199 : BasePool := (.node gPool8p99_pool99_part_0197
    gPool8p99_pool99_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0200 : BasePool := (.leaf ⟨((-6061, -7960, 52), (2552,
    -2005, -9464), (7540, -5720, 3245)), 2, 2, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0201 : BasePool := (.leaf ⟨((8627, 3980, 3136), (1420,
    4045,
    -9040), (-4864, 8240, 2923)), 2, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0202 : BasePool := (.node gPool8p99_pool99_part_0200
    gPool8p99_pool99_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0203 : BasePool := (.node gPool8p99_pool99_part_0199
    gPool8p99_pool99_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0204 : BasePool := (.node gPool8p99_pool99_part_0196
    gPool8p99_pool99_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0205 : BasePool := (.leaf ⟨((661, 3760, 9248), (3248,
    -8845,
    3364), (9440, 2780, -1805)), 2, 2, 19,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0206 : BasePool := (.leaf ⟨((-2803, -400, -9596), (-80,
    -9995, 440), (-9604, 200, 2797)), 2, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0207 : BasePool := (.node gPool8p99_pool99_part_0205
    gPool8p99_pool99_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0208 : BasePool := (.leaf ⟨((3451, -8468, -4060), (-4060,
    2555, -8780), (8468, 4676, -2555)), 2, 4, 16,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0209 : BasePool := (.leaf ⟨((-8845, -580, -4640), (-1340,
    -9197, 3704), (-4480, 3896, 8053)), 2, 5, 9,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0210 : BasePool := (.node gPool8p99_pool99_part_0208
    gPool8p99_pool99_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0211 : BasePool := (.node gPool8p99_pool99_part_0207
    gPool8p99_pool99_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0212 : BasePool := (.leaf ⟨((-245, 9544, -2992), (-4280,
    2605, 8660), (9040, 1492, 4019)),
    2, 6, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0213 : BasePool := (.leaf ⟨((5365, 5104, 6728), (-3920,
    -5555, 7340), (7480, -6572, -979)), 2, 6,
    8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0214 : BasePool := (.node gPool8p99_pool99_part_0212
    gPool8p99_pool99_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0215 : BasePool := (.leaf ⟨((5755, -7340, 3620), (4700,
    6587, 5884), (-6700, -1684, 7237)), 2, 6,
    11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0216 : BasePool := (.leaf ⟨((365, -2152, -9764), (1880,
    9611, -2048), (9820, -1760, 755)), 2, 6, 12,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0217 : BasePool := (.node gPool8p99_pool99_part_0215
    gPool8p99_pool99_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0218 : BasePool := (.node gPool8p99_pool99_part_0214
    gPool8p99_pool99_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0219 : BasePool := (.node gPool8p99_pool99_part_0211
    gPool8p99_pool99_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0220 : BasePool := (.node gPool8p99_pool99_part_0204
    gPool8p99_pool99_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0221 : BasePool := (.leaf ⟨((4805, -5620, -6740), (7780,
    -827, 6236), (-4060,
    -8236, 3973)), 2, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0222 : BasePool := (.leaf ⟨((-2765, 9376, 2132), (-8320,
    -3445, 4360), (4820, -568,
    8749)), 2, 6, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0223 : BasePool := (.node gPool8p99_pool99_part_0221
    gPool8p99_pool99_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0224 : BasePool := (.leaf ⟨((-6349, -2432, -7340), (4960,
    6005, -6280), (5932,
    -7624, -2605)), 4, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0225 : BasePool := (.leaf ⟨((3245, -8840, -3380), (-8008,
    -4469, 4000), (-5044,
    1408, -8525)), 4, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0226 : BasePool := (.node gPool8p99_pool99_part_0224
    gPool8p99_pool99_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0227 : BasePool := (.node gPool8p99_pool99_part_0223
    gPool8p99_pool99_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0228 : BasePool := (.leaf ⟨((1723, 9764, 1340), (-2764,
    -827, 9580),
    (9460, -2020, 2555)), 4, 1, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0229 : BasePool := (.leaf ⟨((3539, 6040, -7148), (-9352,
    2005, -2936),
    (-340, 7720, 6355)), 4, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0230 : BasePool := (.node gPool8p99_pool99_part_0228
    gPool8p99_pool99_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0231 : BasePool := (.leaf ⟨((6131, 7780, 1408), (7708,
    -5485, -3256),
    (-1760, 3080, -9355)), 4, 2, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0232 : BasePool := (.leaf ⟨((-43, 4024, 9160), (1576,
    -9043,
    3980), (9880,
    1460, -595)), 4, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0233 : BasePool := (.node gPool8p99_pool99_part_0231
    gPool8p99_pool99_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0234 : BasePool := (.node gPool8p99_pool99_part_0230
    gPool8p99_pool99_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0235 : BasePool := (.node gPool8p99_pool99_part_0227
    gPool8p99_pool99_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0236 : BasePool := (.leaf ⟨((3443, 7876, -5120), (4924,
    -6157,
    -6160), (-8000, -400, -5995)), 4, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0237 : BasePool := (.leaf ⟨((9811, 1352, -1420), (-1960,
    6955,
    -6920), (52, 7064, 7085)), 4, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0238 : BasePool := (.node gPool8p99_pool99_part_0236
    gPool8p99_pool99_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0239 : BasePool := (.leaf ⟨((2803, -8704, -4060), (8896,
    3947,
    -2320), (3620, -2960, 8845)), 4, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0240 : BasePool := (.leaf ⟨((-2059, 9712, 1240), (-2320,
    -1715,
    9580), (9512, 1684, 2605)), 4, 4, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0241 : BasePool := (.node gPool8p99_pool99_part_0239
    gPool8p99_pool99_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0242 : BasePool := (.node gPool8p99_pool99_part_0238
    gPool8p99_pool99_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0243 : BasePool := (.leaf ⟨((-493, -7976, -6020),
    (9976, -43, -760), (580, -6040, 7955)), 4, 4, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0244 : BasePool := (.leaf ⟨((325, 7700, 6380), (-2332,
    -6149, 7540), (9724, -1732, 1595)), 4, 4, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0245 : BasePool := (.node gPool8p99_pool99_part_0243
    gPool8p99_pool99_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0246 : BasePool := (.leaf ⟨((5755, 7340, 3620), (-4700,
    6587, -5884), (-6700, 1684, 7237)), 4, 5, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0247 : BasePool := (.leaf ⟨((1915, -8236, 5348), (-9820,
    -1595, 1060), (-20, -5452, -8389)), 4, 6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0248 : BasePool := (.node gPool8p99_pool99_part_0246
    gPool8p99_pool99_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0249 : BasePool := (.node gPool8p99_pool99_part_0245
    gPool8p99_pool99_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0250 : BasePool := (.node gPool8p99_pool99_part_0242
    gPool8p99_pool99_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0251 : BasePool := (.node gPool8p99_pool99_part_0235
    gPool8p99_pool99_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0252 : BasePool := (.node gPool8p99_pool99_part_0220
    gPool8p99_pool99_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0253 : BasePool := (.node gPool8p99_pool99_part_0189
    gPool8p99_pool99_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0254 : BasePool := (.node gPool8p99_pool99_part_0126
    gPool8p99_pool99_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0255 : BasePool := (.leaf ⟨((1805, -9248, 3364), (9440,
    661,
    -3248), (2780, 3760, 8845)), 4, 6, 11,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0256 : BasePool := (.leaf ⟨((-8845, -4388, -1616),
    (-4060,
    5491, 7312), (-2320, 7120, -6635)), 4, 6, 12,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0257 : BasePool := (.node gPool8p99_pool99_part_0255
    gPool8p99_pool99_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0258 : BasePool := (.leaf ⟨((245, 8848, -4664), (5840,
    3661,
    7252), (8120, -2900, -5075)), 4, 6, 22,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0259 : BasePool := (.leaf ⟨((-6395, 6460, 4180), (6460,
    1555, 7480), (4180, 7480, -5165)), 1, 0, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0260 : BasePool := (.node gPool8p99_pool99_part_0258
    gPool8p99_pool99_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0261 : BasePool := (.node gPool8p99_pool99_part_0257
    gPool8p99_pool99_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0262 : BasePool := (.leaf ⟨((-9975, 630, 450), (-18,
    5625,
    -8274), (-774, -8250, -5607)), 0, 2, 4,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0263 : BasePool := (.leaf ⟨((3177, 3510, 8814), (-6786,
    -5655, 4698), (6630, -7470, 585)), 0, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0264 : BasePool := (.node gPool8p99_pool99_part_0262
    gPool8p99_pool99_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0265 : BasePool := (.leaf ⟨((-3277, -8236, 4640), (-5036,
    5677, 6520), (-8000, -200, -6005)), 1, 1, 16,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0266 : BasePool := (.leaf ⟨((-685, 5720, 8180), (7064,
    -5515, 4448), (7052, 6080, -3661)), 1, 3, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0267 : BasePool := (.node gPool8p99_pool99_part_0265
    gPool8p99_pool99_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0268 : BasePool := (.node gPool8p99_pool99_part_0264
    gPool8p99_pool99_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0269 : BasePool := (.node gPool8p99_pool99_part_0261
    gPool8p99_pool99_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0270 : BasePool := (.leaf ⟨((4309, 8488, -3080), (6280,
    -365, 7780), (6488, -5284, -5485)),
    1, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0271 : BasePool := (.leaf ⟨((1229, -9772, 1760), (6700,
    2125, 7120), (-7328, 304, 6805)), 1, 4, 4,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0272 : BasePool := (.node gPool8p99_pool99_part_0270
    gPool8p99_pool99_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0273 : BasePool := (.leaf ⟨((3205, -6140, -7220), (9260,
    3653, 1004), (2020, -7004, 6853)), 1, 5, 2,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0274 : BasePool := (.leaf ⟨((-8555, -1520, -4960),
    (-5104,
    755, 8572), (-928, 9860, -1421)), 2, 3, 22,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0275 : BasePool := (.node gPool8p99_pool99_part_0273
    gPool8p99_pool99_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0276 : BasePool := (.node gPool8p99_pool99_part_0272
    gPool8p99_pool99_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0277 : BasePool := (.leaf ⟨((6637, 6184, 4220), (-3784,
    7637, -5240), (-6460, 1880, 7405)),
    2, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0278 : BasePool := (.leaf ⟨((-6349, 5932, 4960), (-7340,
    -2605, -6280), (-2432, -7624, 6005)), 4,
    4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0279 : BasePool := (.node gPool8p99_pool99_part_0277
    gPool8p99_pool99_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0280 : BasePool := (.leaf ⟨((-4909, -4088, -7700),
    (-8680,
    3115, 3880), (812, 8584, -5075)), 4,
    4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0281 : BasePool := (.leaf ⟨((6469, -892, 7580), (-5300,
    -7675, 3620), (5492, -6356, -5435)), 4, 4,
    17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0282 : BasePool := (.node gPool8p99_pool99_part_0280
    gPool8p99_pool99_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0283 : BasePool := (.node gPool8p99_pool99_part_0279
    gPool8p99_pool99_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0284 : BasePool := (.node gPool8p99_pool99_part_0276
    gPool8p99_pool99_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0285 : BasePool := (.node gPool8p99_pool99_part_0269
    gPool8p99_pool99_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0286 : BasePool := (.leaf ⟨((-5075, -8404, 1928), (6380,
    -5165, -5720),
    (5800, -1672, 7979)), 4, 5, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0287 : BasePool := (.leaf ⟨((-3879, 8250, 4122), (3630,
    -2745, 8910), (8478,
    4950, -1929)), 0, 3, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0288 : BasePool := (.node gPool8p99_pool99_part_0286
    gPool8p99_pool99_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0289 : BasePool := (.leaf ⟨((-5965, 4880, 6380), (3664,
    8725, -3248),
    (-7148, 400, -6989)), 1, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0290 : BasePool := (.leaf ⟨((8821, 4672, -680), (-4640,
    8845, 580), (872,
    -196, 9965)), 1, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0291 : BasePool := (.node gPool8p99_pool99_part_0289
    gPool8p99_pool99_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0292 : BasePool := (.node gPool8p99_pool99_part_0288
    gPool8p99_pool99_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0293 : BasePool := (.leaf ⟨((8627, -3136, -3980), (4864,
    2923, 8240),
    (-1420, -9040, 4045)), 2, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0294 : BasePool := (.leaf ⟨((-4045, -9040, -1420), (1760,
    755, -9820),
    (8980, -4220, 1285)), 1, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0295 : BasePool := (.node gPool8p99_pool99_part_0293
    gPool8p99_pool99_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0296 : BasePool := (.leaf ⟨((9715, 2236, 848), (580,
    -5645,
    8240),
    (2320, -7952, -5611)), 2, 5, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0297 : BasePool := (.leaf ⟨((5675, -8120, -1400), (7336,
    4205, 5348),
    (-3752, -4060, 8339)), 4, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0298 : BasePool := (.node gPool8p99_pool99_part_0296
    gPool8p99_pool99_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0299 : BasePool := (.node gPool8p99_pool99_part_0295
    gPool8p99_pool99_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0300 : BasePool := (.node gPool8p99_pool99_part_0292
    gPool8p99_pool99_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0301 : BasePool := (.leaf ⟨((3539, -6040, -7148),
    (9352, 2005, 2936), (-340, -7720, 6355)), 2, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0302 : BasePool := (.leaf ⟨((-8635, 580, 5020), (1708,
    -9019, 3980), (4756, 4292, 7685)), 4, 4, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0303 : BasePool := (.node gPool8p99_pool99_part_0301
    gPool8p99_pool99_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0304 : BasePool := (.leaf ⟨((-4165, 8180, 3980), (-8452,
    -1861, -5020), (-3364, -5452, 7685)), 1, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0305 : BasePool := (.leaf ⟨((7315, -6428, 2296), (-6820,
    -7021, 2072), (280, -3080, -9515)), 1, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0306 : BasePool := (.node gPool8p99_pool99_part_0304
    gPool8p99_pool99_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0307 : BasePool := (.node gPool8p99_pool99_part_0303
    gPool8p99_pool99_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0308 : BasePool := (.leaf ⟨((-7435, 6280,
    2320), (2696, -365, 9628), (6128, 7780, -1421)), 4, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0309 : BasePool := (.leaf ⟨((6157, 7424, 2660),
    (2176, -4843, 8480), (7580, -4640, -4595)), 4, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0310 : BasePool := (.node gPool8p99_pool99_part_0308
    gPool8p99_pool99_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0311 : BasePool := (.leaf ⟨((725, -9512, 3016),
    (-5800, 2059, 7888), (-8120, -2320, -5365)), 4, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0312 : BasePool := (.leaf ⟨((5491, -5312, 6460),
    (5600, 8075, 1880), (-6212, 2584, 7405)), 1, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0313 : BasePool := (.node gPool8p99_pool99_part_0311
    gPool8p99_pool99_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0314 : BasePool := (.node gPool8p99_pool99_part_0310
    gPool8p99_pool99_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0315 : BasePool := (.node gPool8p99_pool99_part_0307
    gPool8p99_pool99_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0316 : BasePool := (.node gPool8p99_pool99_part_0300
    gPool8p99_pool99_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0317 : BasePool := (.node gPool8p99_pool99_part_0285
    gPool8p99_pool99_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0318 : BasePool := (.leaf ⟨((3475, 3676, 8632), (-9380,
    1165, 3280), (200, -9232, 3851)), 1, 6, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0319 : BasePool := (.leaf ⟨((-4045, 8240, 3980), (9040,
    2923, 3136), (1420, 4864, -8627)), 1, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0320 : BasePool := (.node gPool8p99_pool99_part_0318
    gPool8p99_pool99_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0321 : BasePool := (.leaf ⟨((-4907, -3176, 8120), (824,
    9107, 4060), (-8680, 2660, -4205)), 2, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0322 : BasePool := (.leaf ⟨((-4085, -5720, -7120), (8536,
    -5165, -748), (-3248, -6380, 6989)), 2, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0323 : BasePool := (.node gPool8p99_pool99_part_0321
    gPool8p99_pool99_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0324 : BasePool := (.node gPool8p99_pool99_part_0320
    gPool8p99_pool99_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0325 : BasePool := (.leaf ⟨((2605, -620, -9640), (8236,
    -5075, 2552), (-5048, -8600, -811)), 2, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0326 : BasePool := (.leaf ⟨((3643, -8060, 4676), (6700,
    5755, 4700), (-6476, 1420, 7493)), 2, 3, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0327 : BasePool := (.node gPool8p99_pool99_part_0325
    gPool8p99_pool99_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0328 : BasePool := (.leaf ⟨((-8635, -1708, 4756), (580,
    9019, 4292), (-5020, 3980, -7685)), 2, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0329 : BasePool := (.leaf ⟨((7085, -6388, 3016), (-5620,
    -2509, 7888), (-4280, -7280, -5365)), 2, 5, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0330 : BasePool := (.node gPool8p99_pool99_part_0328
    gPool8p99_pool99_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0331 : BasePool := (.node gPool8p99_pool99_part_0327
    gPool8p99_pool99_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0332 : BasePool := (.node gPool8p99_pool99_part_0324
    gPool8p99_pool99_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0333 : BasePool := (.leaf ⟨((2059, 9512, -2320), (9640,
    -1555, 2180), (1712, -2684, -9485)), 4, 1,
    2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0334 : BasePool := (.leaf ⟨((3115, 6920, -6520), (-3112,
    -5741, -7580), (-8984, 4388, 365)), 4, 1, 19,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0335 : BasePool := (.node gPool8p99_pool99_part_0333
    gPool8p99_pool99_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0336 : BasePool := (.leaf ⟨((365, 6520, -7580), (-8984,
    -3115, -3112), (-4388, 6920, 5741)), 4, 2,
    13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0337 : BasePool := (.leaf ⟨((-1525, 3952, 9064), (-400,
    9139, -4052), (-9880, -980, -1235)), 4, 6, 3,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0338 : BasePool := (.node gPool8p99_pool99_part_0336
    gPool8p99_pool99_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0339 : BasePool := (.node gPool8p99_pool99_part_0335
    gPool8p99_pool99_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0340 : BasePool := (.leaf ⟨((8845, 4540, -1120), (-4292,
    6931, -5800), (-1856, 5608, 8075)),
    2, 4, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0341 : BasePool := (.leaf ⟨((-2317, -6820, 6944), (-6820,
    -3955, -6160), (6944, -6160, -3733)), 1,
    2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0342 : BasePool := (.node gPool8p99_pool99_part_0340
    gPool8p99_pool99_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0343 : BasePool := (.leaf ⟨((2005, 7720, 6040), (-2936,
    6355, -7148), (-9352, -340, 3539)), 1,
    2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0344 : BasePool := (.leaf ⟨((3245, -280, 9460), (1576,
    -9845, -832), (9332, 1760, -3149)), 2, 2, 4,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0345 : BasePool := (.node gPool8p99_pool99_part_0343
    gPool8p99_pool99_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0346 : BasePool := (.node gPool8p99_pool99_part_0342
    gPool8p99_pool99_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0347 : BasePool := (.node gPool8p99_pool99_part_0339
    gPool8p99_pool99_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0348 : BasePool := (.node gPool8p99_pool99_part_0332
    gPool8p99_pool99_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0349 : BasePool := (.leaf ⟨((-3221, 8320, -4528), (-4672,
    2765, 8404),
    (8240, 4820, 2995)), 2, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0350 : BasePool := (.leaf ⟨((2885, 8516, -4388), (-9580,
    2555, -1340), (-20,
    4588, 8891)), 2, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0351 : BasePool := (.node gPool8p99_pool99_part_0349
    gPool8p99_pool99_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0352 : BasePool := (.leaf ⟨((-3595, 7792, -5144), (-3440,
    4019, 8492),
    (8680, 4820, 1235)), 4, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0353 : BasePool := (.leaf ⟨((-7955, 760, 6020), (-6040,
    -43,
    -7976), (-580,
    -9976, 493)), 2, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0354 : BasePool := (.node gPool8p99_pool99_part_0352
    gPool8p99_pool99_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0355 : BasePool := (.node gPool8p99_pool99_part_0351
    gPool8p99_pool99_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0356 : BasePool := (.leaf ⟨((5755, 2540, -7780), (1508,
    9019, 4060),
    (8044, -3508, 4805)), 4, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0357 : BasePool := (.leaf ⟨((-2005, 9800, -200), (-200,
    -245, -10000), (-9800,
    -2000, 245)), 2, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0358 : BasePool := (.node gPool8p99_pool99_part_0356
    gPool8p99_pool99_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0359 : BasePool := (.leaf ⟨((-729, -9978, 90), (-9678,
    729,
    2430), (-2430,
    90, -9705)), 0, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0360 : BasePool := (.leaf ⟨((-7027, 164, -7120), (6236,
    4973, -6040), (3440, -8680,
    -3595)), 1, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0361 : BasePool := (.node gPool8p99_pool99_part_0359
    gPool8p99_pool99_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0362 : BasePool := (.node gPool8p99_pool99_part_0358
    gPool8p99_pool99_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0363 : BasePool := (.node gPool8p99_pool99_part_0355
    gPool8p99_pool99_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0364 : BasePool := (.leaf ⟨((-4781, 3892, -7880), (8780,
    1715,
    -4480), (-392, -9056, -4235)), 1, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0365 : BasePool := (.leaf ⟨((3917, 4556, 8000), (-7756,
    6317, 200),
    (-4960, -6280, 6005)), 1, 1, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0366 : BasePool := (.node gPool8p99_pool99_part_0364
    gPool8p99_pool99_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0367 : BasePool := (.leaf ⟨((1925, 9380, 2900), (9716,
    -2245, 812),
    (1412, 2660, -9541)), 1, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0368 : BasePool := (.leaf ⟨((-955, -1660, -9820), (2188,
    -9659, 1420), (-9716,
    -2012, 1285)), 1, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0369 : BasePool := (.node gPool8p99_pool99_part_0367
    gPool8p99_pool99_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0370 : BasePool := (.node gPool8p99_pool99_part_0366
    gPool8p99_pool99_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0371 : BasePool := (.leaf ⟨((3605, -9328, -304), (9040,
    3571,
    -2372), (2320, 580, 9715)), 1, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0372 : BasePool := (.leaf ⟨((2885, 8516, 4388), (-9580,
    2555, 1340),
    (20, -4588, 8891)), 1, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0373 : BasePool := (.node gPool8p99_pool99_part_0371
    gPool8p99_pool99_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0374 : BasePool := (.leaf ⟨((1901, -9820, 232), (668,
    365,
    9976),
    (-9800, -1880, 725)), 2, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0375 : BasePool := (.leaf ⟨((2885, 7652, 5764), (-4180,
    -4411, 7948), (8620,
    -4700, 1925)), 2, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0376 : BasePool := (.node gPool8p99_pool99_part_0374
    gPool8p99_pool99_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0377 : BasePool := (.node gPool8p99_pool99_part_0373
    gPool8p99_pool99_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0378 : BasePool := (.node gPool8p99_pool99_part_0370
    gPool8p99_pool99_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0379 : BasePool := (.node gPool8p99_pool99_part_0363
    gPool8p99_pool99_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0380 : BasePool := (.node gPool8p99_pool99_part_0348
    gPool8p99_pool99_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0381 : BasePool := (.node gPool8p99_pool99_part_0317
    gPool8p99_pool99_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0382 : BasePool := (.leaf ⟨((2939,
    7052, 6460), (-3620, -5435, 7580), (8852, -4564, 955)), 2, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0383 : BasePool := (.leaf ⟨((-1715, 8780,
    4480), (-9580, -2555, 1340), (2320, -4060, 8845)), 3, 0, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0384 : BasePool := (.node gPool8p99_pool99_part_0382
    gPool8p99_pool99_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0385 : BasePool := (.leaf ⟨((-2439,
    3090, -9198), (-150, -9495, -3150), (-9702, -630, 2361)), 0, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0386 : BasePool := (.leaf ⟨((-4085,
    7120, -5720), (-3248, -6989, -6380), (-8536, -748, 5165)), 1, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0387 : BasePool := (.node gPool8p99_pool99_part_0385
    gPool8p99_pool99_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0388 : BasePool := (.node gPool8p99_pool99_part_0384
    gPool8p99_pool99_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0389 : BasePool := (.leaf ⟨((1555, -9860, -680), (-5372,
    -1421, 8320), (-8296, -928, -5515)), 1, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0390 : BasePool := (.leaf ⟨((-9491, 580, 3112), (-188,
    9715,
    -2384), (-3160, -2320, -9205)), 1, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0391 : BasePool := (.node gPool8p99_pool99_part_0389
    gPool8p99_pool99_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0392 : BasePool := (.leaf ⟨((-1235, 9880, -980), (-9064,
    -1525, -3952), (-4052, 400, 9139)), 1, 2, 18,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0393 : BasePool := (.leaf ⟨((3245, -6520, 6860), (7736,
    6005, 2048), (-5452, 4640, 6989)), 1, 2, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0394 : BasePool := (.node gPool8p99_pool99_part_0392
    gPool8p99_pool99_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0395 : BasePool := (.node gPool8p99_pool99_part_0391
    gPool8p99_pool99_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0396 : BasePool := (.node gPool8p99_pool99_part_0388
    gPool8p99_pool99_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0397 : BasePool := (.leaf ⟨((-5965, -3520, 7220), (-2176,
    9365, 2768), (-7732, 80, -6349)),
    1, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0398 : BasePool := (.leaf ⟨((2387, 7880, 5684), (-40,
    -5845,
    8120), (9716, -1960, -1363)), 1, 3,
    15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0399 : BasePool := (.node gPool8p99_pool99_part_0397
    gPool8p99_pool99_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0400 : BasePool := (.leaf ⟨((-4165, -2380, 8780), (-8092,
    5381, -2380), (-4156, -8092, -4165)),
    1, 4, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0401 : BasePool := (.leaf ⟨((365, 7580, -6520), (4388,
    5741,
    6920), (8984, -3112, -3115)), 1, 4, 9,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0402 : BasePool := (.node gPool8p99_pool99_part_0400
    gPool8p99_pool99_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0403 : BasePool := (.node gPool8p99_pool99_part_0399
    gPool8p99_pool99_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0404 : BasePool := (.leaf ⟨((4165, 6508, -6356), (-6020,
    -3269, -7292), (-6820, 6860,
    2555)), 1, 5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0405 : BasePool := (.leaf ⟨((-5995, -6160, 5120), (400,
    6157, 7876), (-8000, 4924, -3443)),
    1, 5, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0406 : BasePool := (.node gPool8p99_pool99_part_0404
    gPool8p99_pool99_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0407 : BasePool := (.leaf ⟨((5165, 8492, -1144), (-4180,
    1331, -8992), (-7480, 5120,
    4235)), 1, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0408 : BasePool := (.leaf ⟨((-685, -9484, -3112), (-1420,
    -2995, 9440), (-9880, 1088,
    -1141)), 1, 5, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0409 : BasePool := (.node gPool8p99_pool99_part_0407
    gPool8p99_pool99_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0410 : BasePool := (.node gPool8p99_pool99_part_0406
    gPool8p99_pool99_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0411 : BasePool := (.node gPool8p99_pool99_part_0403
    gPool8p99_pool99_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0412 : BasePool := (.node gPool8p99_pool99_part_0396
    gPool8p99_pool99_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0413 : BasePool := (.leaf ⟨((-955, 8324, 5468), (-7220,
    3205, -6140), (-6860, -4532, 5701)), 1, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0414 : BasePool := (.leaf ⟨((-3445, -3832, 8576), (-4040,
    8851, 2332), (-8480, -2660, -4595)), 1, 6, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0415 : BasePool := (.node gPool8p99_pool99_part_0413
    gPool8p99_pool99_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0416 : BasePool := (.leaf ⟨((7795, -6140, 1280),
    (6268, 7699, -1240), (-224, 1768, 9845)), 2, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0417 : BasePool := (.leaf ⟨((-1165, -9820, -1520),
    (-7588, -109, 6520), (-6416, 1912, -7435)), 2, 1, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0418 : BasePool := (.node gPool8p99_pool99_part_0416
    gPool8p99_pool99_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0419 : BasePool := (.node gPool8p99_pool99_part_0415
    gPool8p99_pool99_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0420 : BasePool := (.leaf ⟨((3451,
    -3332, 8780), (-2900, -9275, -2380), (8932, -1724, -4165)), 2, 1, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0421 : BasePool := (.leaf ⟨((-109,
    -6520, 7588), (-1912, -7435, -6416), (9820, -1520, -1165)), 2, 2, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0422 : BasePool := (.node gPool8p99_pool99_part_0420
    gPool8p99_pool99_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0423 : BasePool := (.leaf ⟨((-6283, -6520, -4256), (4040,
    -7405, 5380), (-6656, 1660, 7283)), 2, 3, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0424 : BasePool := (.leaf ⟨((-4589, -7748, -4360),
    (-8060,
    1555, 5720), (-3752, 6136, -6955)), 2, 4, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0425 : BasePool := (.node gPool8p99_pool99_part_0423
    gPool8p99_pool99_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0426 : BasePool := (.node gPool8p99_pool99_part_0422
    gPool8p99_pool99_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0427 : BasePool := (.node gPool8p99_pool99_part_0419
    gPool8p99_pool99_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0428 : BasePool := (.leaf ⟨((-8203, -4696, 3280), (-4904,
    2797, -8260), (2960, -8380, -4595)), 2,
    4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0429 : BasePool := (.leaf ⟨((6971, 5972, -3980), (-260,
    5755, 8180), (7172, -5596, 4165)), 2, 4, 16,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0430 : BasePool := (.node gPool8p99_pool99_part_0428
    gPool8p99_pool99_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0431 : BasePool := (.leaf ⟨((-2125, 8000, 5620), (9632,
    2699, -200), (-1676, 5368, -8275)), 2, 4,
    24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0432 : BasePool := (.leaf ⟨((-6035, -4964, 6248), (2780,
    6035, 7480), (-7480, 6248, -2261)), 2, 5, 17,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0433 : BasePool := (.node gPool8p99_pool99_part_0431
    gPool8p99_pool99_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0434 : BasePool := (.node gPool8p99_pool99_part_0430
    gPool8p99_pool99_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0435 : BasePool := (.leaf ⟨((-2555, -8516, -4588), (9580,
    -2885, 20), (-1340, -4388, 8891)),
    2, 5, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0436 : BasePool := (.leaf ⟨((-3595, 6040, -7120), (-872,
    7379, 6700), (9296, 3028, -2125)), 3, 1,
    4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0437 : BasePool := (.node gPool8p99_pool99_part_0435
    gPool8p99_pool99_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0438 : BasePool := (.leaf ⟨((3323, 8764, 3500), (-1036,
    4027, -9100), (-9380, 2660, 2245)), 3, 1,
    4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0439 : BasePool := (.leaf ⟨((7885, 6080, -980), (-5312,
    5909, -6080), (-3116, 5312, 7885)), 3, 1, 4,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0440 : BasePool := (.node gPool8p99_pool99_part_0438
    gPool8p99_pool99_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0441 : BasePool := (.node gPool8p99_pool99_part_0437
    gPool8p99_pool99_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0442 : BasePool := (.node gPool8p99_pool99_part_0434
    gPool8p99_pool99_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0443 : BasePool := (.node gPool8p99_pool99_part_0427
    gPool8p99_pool99_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0444 : BasePool := (.node gPool8p99_pool99_part_0412
    gPool8p99_pool99_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0445 : BasePool := (.leaf ⟨((461, 2848, -9580), (-4640,
    8555, 2320),
    (8852, 4336, 1715)), 3, 1, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0446 : BasePool := (.leaf ⟨((-9101, -3868, -1520),
    (-2020,
    7315, -6520),
    (3632, -5624, -7435)), 3, 1, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0447 : BasePool := (.node gPool8p99_pool99_part_0445
    gPool8p99_pool99_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0448 : BasePool := (.leaf ⟨((-3323, 9380, 1036), (3500,
    2245,
    -9100), (-8764, -2660, -4027)), 3, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0449 : BasePool := (.leaf ⟨((8683, 3920, -3056), (-4880,
    5555,
    -6740), (-944, 7340, 6733)), 3, 2, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0450 : BasePool := (.node gPool8p99_pool99_part_0448
    gPool8p99_pool99_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0451 : BasePool := (.node gPool8p99_pool99_part_0447
    gPool8p99_pool99_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0452 : BasePool := (.leaf ⟨((3277, 9164, 2320),
    (-9164, 2477, 3160), (2320, -3160, 9205)), 3, 4, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0453 : BasePool := (.leaf ⟨((-3269, -6508, -6860),
    (6020, 4165, -6820), (7292, -6356, 2555)), 3, 4, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0454 : BasePool := (.node gPool8p99_pool99_part_0452
    gPool8p99_pool99_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0455 : BasePool := (.leaf ⟨((9541, 812, -2900),
    (2660, 2245, 9380), (1412, -9716, 1925)), 3, 4, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0456 : BasePool := (.leaf ⟨((1939, 548, -9800), (-2980,
    -9485, -1120), (-9352, 3136, -1675)), 3, 4, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0457 : BasePool := (.node gPool8p99_pool99_part_0455
    gPool8p99_pool99_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0458 : BasePool := (.node gPool8p99_pool99_part_0454
    gPool8p99_pool99_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0459 : BasePool := (.node gPool8p99_pool99_part_0451
    gPool8p99_pool99_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0460 : BasePool := (.leaf ⟨((-6005,
    -6280, 4960), (200, -6317, -7756), (8000, -4556, 3917)), 3, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0461 : BasePool := (.leaf ⟨((2605, -9640,
    -620), (-9320, -2677, 2464), (-2540, -64, -9677)), 3, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0462 : BasePool := (.node gPool8p99_pool99_part_0460
    gPool8p99_pool99_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0463 : BasePool := (.leaf ⟨((9205, 1136,
    -3752), (-3920, 2765, -8780), (40, 9548, 2989)), 3, 5, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0464 : BasePool := (.leaf ⟨((5621, -7472, -3560),
    (-3440, 1805, -9220), (7528, 6404, -1555)), 4, 1, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0465 : BasePool := (.node gPool8p99_pool99_part_0463
    gPool8p99_pool99_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0466 : BasePool := (.node gPool8p99_pool99_part_0462
    gPool8p99_pool99_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0467 : BasePool := (.leaf ⟨((-5701,
    -5468, -6140), (6860, 955, -7220), (4532, -8324, 3205)), 4, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0468 : BasePool := (.leaf ⟨((629, 9472,
    3160), (-8480, -1165, 5180), (5272, -3004, 7955)), 4, 1, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0469 : BasePool := (.node gPool8p99_pool99_part_0467
    gPool8p99_pool99_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0470 : BasePool := (.leaf ⟨((7301,
    6268, 2740), (6380, -7685, 580), (2468, 1324, -9605)), 4, 1, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0471 : BasePool := (.leaf ⟨((2059, -2320,
    9512), (-9712, -1715, 1684), (1240, -9580, -2605)), 4, 2, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0472 : BasePool := (.node gPool8p99_pool99_part_0470
    gPool8p99_pool99_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0473 : BasePool := (.node gPool8p99_pool99_part_0469
    gPool8p99_pool99_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0474 : BasePool := (.node gPool8p99_pool99_part_0466
    gPool8p99_pool99_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0475 : BasePool := (.node gPool8p99_pool99_part_0459
    gPool8p99_pool99_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0476 : BasePool := (.leaf ⟨((389, -9860, -1652), (-5452,
    -1595, 8236), (-8380, 580, -5435)), 4, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0477 : BasePool := (.leaf ⟨((-2317, 6820, -6944), (6820,
    -3955, -6160), (-6944, -6160, -3733)), 4, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0478 : BasePool := (.node gPool8p99_pool99_part_0476
    gPool8p99_pool99_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0479 : BasePool := (.leaf ⟨((43, -6040, 7976), (760,
    7955,
    6020), (-9976, 580, 493)), 4, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0480 : BasePool := (.leaf ⟨((-6587, 7340, -1684), (4700,
    5755, 6700), (5884, 3620, -7237)), 4, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0481 : BasePool := (.node gPool8p99_pool99_part_0479
    gPool8p99_pool99_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0482 : BasePool := (.node gPool8p99_pool99_part_0478
    gPool8p99_pool99_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0483 : BasePool := (.leaf ⟨((1267, 7844, 6080), (-5156,
    -4717, 7160), (8480, -4040, 3445)), 4, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0484 : BasePool := (.leaf ⟨((2939, -7052, 6460), (3620,
    -5435, -7580), (8852, 4564, 955)), 4, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0485 : BasePool := (.node gPool8p99_pool99_part_0483
    gPool8p99_pool99_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0486 : BasePool := (.leaf ⟨((1555, 6404, -7528), (9220,
    1805, 3440), (3560, -7472, -5621)), 4, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0487 : BasePool := (.leaf ⟨((-6131, -1340, 7792), (4292,
    -8845, 1856), (6640, 4480, 5995)), 1, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0488 : BasePool := (.node gPool8p99_pool99_part_0486
    gPool8p99_pool99_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0489 : BasePool := (.node gPool8p99_pool99_part_0485
    gPool8p99_pool99_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0490 : BasePool := (.node gPool8p99_pool99_part_0482
    gPool8p99_pool99_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0491 : BasePool := (.leaf ⟨((139, -4040, -9152), (-9848,
    1555, -836), (1760, 9020, -3955)), 1, 3,
    23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0492 : BasePool := (.leaf ⟨((-3445, 8576, -3832), (-8480,
    -4595, -2660), (-4040, 2332, 8851)), 1, 5, 11,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0493 : BasePool := (.node gPool8p99_pool99_part_0491
    gPool8p99_pool99_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0494 : BasePool := (.leaf ⟨((2603, 9304, -2600), (-3896,
    -1453, -9100), (-8840, 3380, 3245)), 4, 1,
    24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0495 : BasePool := (.leaf ⟨((-7445, 6560, 1280), (-2912,
    -1459, -9460), (-6016, -7412, 2995)), 4, 4, 13,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0496 : BasePool := (.node gPool8p99_pool99_part_0494
    gPool8p99_pool99_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0497 : BasePool := (.node gPool8p99_pool99_part_0493
    gPool8p99_pool99_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0498 : BasePool := (.leaf ⟨((-59, -7700, -6388), (9988,
    325,
    -484), (580, -6380, 7685)), 2,
    3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0499 : BasePool := (.leaf ⟨((3115, 8680, -3880), (-7096,
    -595, -7028), (-6328, 4940, 5971)), 2, 2, 3,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0500 : BasePool := (.node gPool8p99_pool99_part_0498
    gPool8p99_pool99_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0501 : BasePool := (.leaf ⟨((-9659, -1420, 2188), (-2012,
    -1285, -9716), (1660, -9820, 955)), 3, 2,
    20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0502 : BasePool := (.leaf ⟨((3475, 200, 9380), (1112,
    -9941,
    -200), (9316, 1112, -3475)), 4, 4, 1,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0503 : BasePool := (.node gPool8p99_pool99_part_0501
    gPool8p99_pool99_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0504 : BasePool := (.node gPool8p99_pool99_part_0500
    gPool8p99_pool99_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0505 : BasePool := (.node gPool8p99_pool99_part_0497
    gPool8p99_pool99_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0506 : BasePool := (.node gPool8p99_pool99_part_0490
    gPool8p99_pool99_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0507 : BasePool := (.node gPool8p99_pool99_part_0475
    gPool8p99_pool99_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0508 : BasePool := (.node gPool8p99_pool99_part_0444
    gPool8p99_pool99_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0509 : BasePool := (.node gPool8p99_pool99_part_0381
    gPool8p99_pool99_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p99_pool99_part_0510 : BasePool := (.node gPool8p99_pool99_part_0254
    gPool8p99_pool99_part_0509)

/-- Generated certificate root. -/
noncomputable def pool99 : BasePool := gPool8p99_pool99_part_0510

theorem pool99_ok : poolValid 23 29 dirs23 dirs29 pool99 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
