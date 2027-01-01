/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p8 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool8` for the quad geo pool8p8 case. -/
noncomputable abbrev gPool8p8_pool8Part0000 : BasePool := (.leaf ⟨((1595, 6380, 7540), (-2204,
    7675, -6028), (-9628, -700, 2629)), 2, 3, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0001 : BasePool := (.leaf ⟨((-8525, -4880, -1900), (-304,
    4085, -9128), (5228, -7720, -3629)), 2, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0002 : BasePool := (.node gPool8p8_pool8Part0000
    gPool8p8_pool8Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0003 : BasePool := (.leaf ⟨((6643, -5840, 4676),
    (7280, 3605, -5840), (1724, 7280, 6643)), 2, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0004 : BasePool := (.leaf ⟨((6637, -200, 7484), (7480,
    -245, -6640), (316, 10000, -13)), 2, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0005 : BasePool := (.node gPool8p8_pool8Part0003
    gPool8p8_pool8Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0006 : BasePool := (.node gPool8p8_pool8Part0002
    gPool8p8_pool8Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0007 : BasePool := (.leaf ⟨((9979, 580, 428),
    (172, -7685, 6404), (700, -6380, -7675)), 2, 3, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0008 : BasePool := (.leaf ⟨((-3653, -6140, 7004), (9260,
    -3205, 2020), (1004, 7220, 6853)), 2, 3, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0009 : BasePool := (.node gPool8p8_pool8Part0007
    gPool8p8_pool8Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0010 : BasePool := (.leaf ⟨((8045, -5320, -2660), (1064,
    -3115, 9448), (-5852, -7880, -1939)), 2, 3, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0011 : BasePool := (.leaf ⟨((-3341, 4060, -8512), (-7588,
    4205, 4984), (5600, 8120, 1675)), 2, 3, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0012 : BasePool := (.node gPool8p8_pool8Part0010
    gPool8p8_pool8Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0013 : BasePool := (.node gPool8p8_pool8Part0009
    gPool8p8_pool8Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0014 : BasePool := (.node gPool8p8_pool8Part0006
    gPool8p8_pool8Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0015 : BasePool := (.leaf ⟨((6523, 7540,
    836), (-580, 1595, -9860), (-7564, 6380, 1477)), 2, 3, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0016 : BasePool := (.leaf ⟨((4973, 2660, -8264),
    (-3940, -7795, -4880), (-7736, 5680, -2827)), 2, 3, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0017 : BasePool := (.node gPool8p8_pool8Part0015
    gPool8p8_pool8Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0018 : BasePool := (.leaf ⟨((-9395, -2540,
    -2320), (-3308, 4819, 8120), (-944, 8392, -5365)), 2, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0019 : BasePool := (.leaf ⟨((8315, -4420, -3380),
    (52, 6139, -7900), (5564, 6548, 5125)), 2, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0020 : BasePool := (.node gPool8p8_pool8Part0018
    gPool8p8_pool8Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0021 : BasePool := (.node gPool8p8_pool8Part0017
    gPool8p8_pool8Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0022 : BasePool := (.leaf ⟨((-6443, 7624,
    680), (1624, 493, 9860), (7480, 6460, -1555)), 2, 4, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0023 : BasePool := (.leaf ⟨((-4787, -8084, 3440),
    (8084, -5587, -1880), (3440, 1880, 9205)), 2, 4, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0024 : BasePool := (.node gPool8p8_pool8Part0022
    gPool8p8_pool8Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0025 : BasePool := (.leaf ⟨((6227, -7336,
    2740), (-7064, -6773, -2080), (3380, -640, -9395)), 2, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0026 : BasePool := (.leaf ⟨((3781, -2108,
    9020), (2540, 9605, 1180), (-8908, 1844, 4165)), 2, 4, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0027 : BasePool := (.node gPool8p8_pool8Part0025
    gPool8p8_pool8Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0028 : BasePool := (.node gPool8p8_pool8Part0024
    gPool8p8_pool8Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0029 : BasePool := (.node gPool8p8_pool8Part0021
    gPool8p8_pool8Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0030 : BasePool := (.node gPool8p8_pool8Part0014
    gPool8p8_pool8Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0031 : BasePool := (.leaf ⟨((6989, 7148, 400), (6380,
    -5965,
    -4880), (-3248, 3664, -8725)), 2, 4, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0032 : BasePool := (.leaf ⟨((-7435, -6520, -1520), (1912,
    109,
    -9820), (6416, -7588, 1165)), 2, 4, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0033 : BasePool := (.node gPool8p8_pool8Part0031
    gPool8p8_pool8Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0034 : BasePool := (.leaf ⟨((4147, 5104, -7540), (-9104,
    2197,
    -3520), (-140, 8320, 5555)), 2, 4, 24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0035 : BasePool := (.leaf ⟨((9227, 2864, -2600), (-3664,
    8627,
    -3500), (1240, 4180, 9005)), 2, 4, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0036 : BasePool := (.node gPool8p8_pool8Part0034
    gPool8p8_pool8Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0037 : BasePool := (.node gPool8p8_pool8Part0033
    gPool8p8_pool8Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0038 : BasePool := (.leaf ⟨((9715, 928, 2204), (2080,
    -7829,
    -5872), (1180, 6160, -7795)), 2, 5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0039 : BasePool := (.leaf ⟨((965, -724, -9932), (-9020,
    4165,
    -1180), (4220, 9068, -251)), 2, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0040 : BasePool := (.node gPool8p8_pool8Part0038
    gPool8p8_pool8Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0041 : BasePool := (.leaf ⟨((7795, -2660, -5680), (-3940,
    4973, -7736), (4880, 8264, 2827)), 2, 5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0042 : BasePool := (.leaf ⟨((5075, -8584, -812), (7880,
    4235,
    4480), (-3500, -2912, 8909)), 2, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0043 : BasePool := (.node gPool8p8_pool8Part0041
    gPool8p8_pool8Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0044 : BasePool := (.node gPool8p8_pool8Part0040
    gPool8p8_pool8Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0045 : BasePool := (.node gPool8p8_pool8Part0037
    gPool8p8_pool8Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0046 : BasePool := (.leaf ⟨((8045, -5320, -2660), (-5320,
    -8437, 784), (-2660, 784, -9613)),
    2, 5, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0047 : BasePool := (.leaf ⟨((-8645, -2180, -4540), (-1460,
    -7547, 6404), (-4820, 6196, 6203)), 2,
    5, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0048 : BasePool := (.node gPool8p8_pool8Part0046
    gPool8p8_pool8Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0049 : BasePool := (.leaf ⟨((-4795, 4820, -7340), (5380,
    -4997, -6796), (-6940, -7204,
    -197)), 2, 5, 24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0050 : BasePool := (.leaf ⟨((-7955, 580, -6040), (6020,
    -493,
    -7976), (-760, -9976, 43)),
    2, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0051 : BasePool := (.node gPool8p8_pool8Part0049
    gPool8p8_pool8Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0052 : BasePool := (.node gPool8p8_pool8Part0048
    gPool8p8_pool8Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0053 : BasePool := (.leaf ⟨((-9325, -2332, 2776), (3100,
    -9101, 2768), (1880, 3440,
    9205)), 2, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0054 : BasePool := (.leaf ⟨((-7685, 4756, 4292), (-4220,
    1285,
    -8980), (-4820, -8708,
    1019)), 2, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0055 : BasePool := (.node gPool8p8_pool8Part0053
    gPool8p8_pool8Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0056 : BasePool := (.leaf ⟨((9005, 3476, 2632), (-4180,
    5165,
    7480), (1240, -7832,
    6101)), 2, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0057 : BasePool := (.leaf ⟨((-4595, -2660, 8480), (7580,
    -6157, 2176), (4640, 7424, 4843)),
    2, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0058 : BasePool := (.node gPool8p8_pool8Part0056
    gPool8p8_pool8Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0059 : BasePool := (.node gPool8p8_pool8Part0055
    gPool8p8_pool8Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0060 : BasePool := (.node gPool8p8_pool8Part0052
    gPool8p8_pool8Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0061 : BasePool := (.node gPool8p8_pool8Part0045
    gPool8p8_pool8Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0062 : BasePool := (.node gPool8p8_pool8Part0030
    gPool8p8_pool8Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0063 : BasePool := (.leaf ⟨((365, 668, 9976), (-9820, 1901,
    232), (-1880, -9800, 725)), 2, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0064 : BasePool := (.leaf ⟨((-3245, 9400, 1100), (9160,
    2827,
    2864),
    (2380, 1936, -9523)), 2, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0065 : BasePool := (.node gPool8p8_pool8Part0063
    gPool8p8_pool8Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0066 : BasePool := (.leaf ⟨((-8845, 4640, 580), (-4480,
    -8053,
    -3896), (-1340, -3704, 9197)), 2, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0067 : BasePool := (.leaf ⟨((1235, 1352, -9836), (9880,
    811,
    1352),
    (980, -9880, -1235)), 2, 6, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0068 : BasePool := (.node gPool8p8_pool8Part0066
    gPool8p8_pool8Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0069 : BasePool := (.node gPool8p8_pool8Part0065
    gPool8p8_pool8Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0070 : BasePool := (.leaf ⟨((-7955, 4360, 4220), (3160,
    8917, -3256), (-5180, -1256, -8467)), 2, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0071 : BasePool := (.leaf ⟨((-7405, -4, -6728), (4220,
    -7795,
    -4640), (-5240, -6272, 5771)), 2, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0072 : BasePool := (.node gPool8p8_pool8Part0070
    gPool8p8_pool8Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0073 : BasePool := (.leaf ⟨((6355, 232, 7724), (-4360,
    -8149, 3832), (6380, -5800, -5075)), 2, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0074 : BasePool := (.leaf ⟨((9005, 2600, -3500), (-1240,
    9227,
    3664), (4180, -2864, 8627)), 2, 6, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0075 : BasePool := (.node gPool8p8_pool8Part0073
    gPool8p8_pool8Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0076 : BasePool := (.node gPool8p8_pool8Part0072
    gPool8p8_pool8Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0077 : BasePool := (.node gPool8p8_pool8Part0069
    gPool8p8_pool8Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0078 : BasePool := (.leaf ⟨((-595, 3980,
    9160), (1460, -9043, 4024), (9880, 1576, -43)), 2, 6, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0079 : BasePool := (.leaf ⟨((-301, -3500, 9368),
    (8468, -5075, -1624), (5320, 7880, 3115)), 3, 3, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0080 : BasePool := (.node gPool8p8_pool8Part0078
    gPool8p8_pool8Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0081 : BasePool := (.leaf ⟨((-955, 9820, -1660),
    (9716, 1285, 2012), (2188, -1420, -9659)), 3, 3, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0082 : BasePool := (.leaf ⟨((-5387, 6920, 4816), (-4360,
    2605, -8620), (-7216, -6740, 1613)), 3, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0083 : BasePool := (.node gPool8p8_pool8Part0081
    gPool8p8_pool8Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0084 : BasePool := (.node gPool8p8_pool8Part0080
    gPool8p8_pool8Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0085 : BasePool := (.leaf ⟨((-8725, -4880,
    -400), (4144, -7795, 4708), (-2608, 3940, 8819)), 3, 3, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0086 : BasePool := (.leaf ⟨((-6349, -5840,
    -5068), (-3568, -3605, 8624), (-6860, 7280, 205)), 3, 3, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0087 : BasePool := (.node gPool8p8_pool8Part0085
    gPool8p8_pool8Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0088 : BasePool := (.leaf ⟨((8525,
    5200, 620), (3952, -5611, -7280), (-3436, 6448, -6835)), 3, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0089 : BasePool := (.leaf ⟨((3307, 224,
    -9440), (-3424, -9293, -1420), (-8800, 3700, -2995)), 3, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0090 : BasePool := (.node gPool8p8_pool8Part0088
    gPool8p8_pool8Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0091 : BasePool := (.node gPool8p8_pool8Part0087
    gPool8p8_pool8Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0092 : BasePool := (.node gPool8p8_pool8Part0084
    gPool8p8_pool8Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0093 : BasePool := (.node gPool8p8_pool8Part0077
    gPool8p8_pool8Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0094 : BasePool := (.leaf ⟨((2803, -8704, 4060), (8896,
    3947,
    2320), (-3620, 2960, 8845)), 3, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0095 : BasePool := (.leaf ⟨((-9787, 1516, -1420), (-484,
    4987,
    8660), (2020, 8540, -4805)), 3, 4, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0096 : BasePool := (.node gPool8p8_pool8Part0094
    gPool8p8_pool8Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0097 : BasePool := (.leaf ⟨((9779, -1172, 1760), (-1900,
    -8525, 4880), (928, -5104, -8555)), 3, 4, 20,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0098 : BasePool := (.leaf ⟨((8075, -3968, 4376), (5600,
    7501,
    -3532), (-1880, 5300, 8275)), 3, 5, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0099 : BasePool := (.node gPool8p8_pool8Part0097
    gPool8p8_pool8Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0100 : BasePool := (.node gPool8p8_pool8Part0096
    gPool8p8_pool8Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0101 : BasePool := (.leaf ⟨((9395, -2048, -2764), (-640,
    -8939, 4448), (-3380, -4000, -8525)), 3,
    5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0102 : BasePool := (.leaf ⟨((-2995, -8336, 4652), (-2320,
    5365, 8120), (-9260, 1352, -3539)), 3, 5, 5,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0103 : BasePool := (.node gPool8p8_pool8Part0101
    gPool8p8_pool8Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0104 : BasePool := (.leaf ⟨((8845, -4480, -1340), (-4640,
    -8053, -3704), (580, 3896, -9197)), 3, 5,
    9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0105 : BasePool := (.leaf ⟨((-5125, -5564, 6548), (3380,
    -8315, -4420), (7900, -52, 6139)), 3, 5, 12,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0106 : BasePool := (.node gPool8p8_pool8Part0104
    gPool8p8_pool8Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0107 : BasePool := (.node gPool8p8_pool8Part0103
    gPool8p8_pool8Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0108 : BasePool := (.node gPool8p8_pool8Part0100
    gPool8p8_pool8Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0109 : BasePool := (.leaf ⟨((6955, -7192, -56), (-7160,
    -6931,
    892), (-680, -580,
    -9965)), 3, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0110 : BasePool := (.leaf ⟨((-4435, 8968, -76), (5320,
    2699,
    8032), (7220, 3520, -5965)),
    3, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0111 : BasePool := (.node gPool8p8_pool8Part0109
    gPool8p8_pool8Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0112 : BasePool := (.leaf ⟨((7435, -1912, -6416), (-6520,
    109,
    -7588), (1520, 9820,
    -1165)), 3, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0113 : BasePool := (.leaf ⟨((-3205, 8620, -3940), (-580,
    3973,
    9164), (9460, 3164,
    -773)), 3, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0114 : BasePool := (.node gPool8p8_pool8Part0112
    gPool8p8_pool8Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0115 : BasePool := (.node gPool8p8_pool8Part0111
    gPool8p8_pool8Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0116 : BasePool := (.leaf ⟨((-5675, -5656, 5992), (8120,
    -5075, 2900),
    (1400, 6508, 7469)), 3, 5, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0117 : BasePool := (.leaf ⟨((-9365, 2048, -2864), (-3520,
    -5261, 7748), (80,
    8260, 5645)), 3, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0118 : BasePool := (.node gPool8p8_pool8Part0116
    gPool8p8_pool8Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0119 : BasePool := (.leaf ⟨((5125, 2036, -8348), (-8380,
    -965,
    -5380),
    (-1900, 9748, 1211)), 3, 6, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0120 : BasePool := (.leaf ⟨((-2995, 3700, -8800), (-9460,
    -2387, 2216),
    (-1280, 8984, 4213)), 3, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0121 : BasePool := (.node gPool8p8_pool8Part0119
    gPool8p8_pool8Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0122 : BasePool := (.node gPool8p8_pool8Part0118
    gPool8p8_pool8Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0123 : BasePool := (.node gPool8p8_pool8Part0115
    gPool8p8_pool8Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0124 : BasePool := (.node gPool8p8_pool8Part0108
    gPool8p8_pool8Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0125 : BasePool := (.node gPool8p8_pool8Part0093
    gPool8p8_pool8Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0126 : BasePool := (.node gPool8p8_pool8Part0062
    gPool8p8_pool8Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0127 : BasePool := (.leaf ⟨((-2555, 7292, -6356), (6860,
    -3269, -6508), (-6820, -6020, -4165)), 3, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0128 : BasePool := (.leaf ⟨((8429, 4840, -2372), (5128,
    -5845,
    6296), (1660, -6520, -7405)), 4, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0129 : BasePool := (.node gPool8p8_pool8Part0127
    gPool8p8_pool8Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0130 : BasePool := (.leaf ⟨((-8053, 4480, -3896), (-4640,
    -8845, -580), (-3704, 1340, 9197)), 4, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0131 : BasePool := (.leaf ⟨((2245, 5180, -8260), (7756,
    -6085,
    -1708), (-5908, -6020, -5381)), 4, 3, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0132 : BasePool := (.node gPool8p8_pool8Part0130
    gPool8p8_pool8Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0133 : BasePool := (.node gPool8p8_pool8Part0129
    gPool8p8_pool8Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0134 : BasePool := (.leaf ⟨((-5165, -7480, -4180), (-1144,
    -4235, 8992), (-8492, 5120, 1331)), 4, 3, 9,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0135 : BasePool := (.leaf ⟨((9019, -4060, 1508), (3508,
    4805,
    -8044), (2540, 7780, 5755)), 4, 3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0136 : BasePool := (.node gPool8p8_pool8Part0134
    gPool8p8_pool8Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0137 : BasePool := (.leaf ⟨((1285, 4220, -8980), (-4756,
    -7685, -4292), (-8708, 4820, 1019)), 4, 3, 11,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0138 : BasePool := (.leaf ⟨((-5771, 4640, 6728), (-6272,
    -7795, -4), (5240, -4220, 7405)), 4, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0139 : BasePool := (.node gPool8p8_pool8Part0137
    gPool8p8_pool8Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0140 : BasePool := (.node gPool8p8_pool8Part0136
    gPool8p8_pool8Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0141 : BasePool := (.node gPool8p8_pool8Part0133
    gPool8p8_pool8Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0142 : BasePool := (.leaf ⟨((-8275, 5620, -200), (4684,
    7085,
    5288), (3112, 4280, -8491)),
    4, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0143 : BasePool := (.leaf ⟨((8555, 2320, -4640), (4336,
    1715,
    8852), (2848, -9580, 461)), 4, 3,
    24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0144 : BasePool := (.node gPool8p8_pool8Part0142
    gPool8p8_pool8Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0145 : BasePool := (.leaf ⟨((-6293, 7424, -2320), (3776,
    307,
    -9260), (-6800, -6700, -2995)), 4,
    4, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0146 : BasePool := (.leaf ⟨((-9043, 4024, -1460), (-1576,
    43,
    9880), (3980, 9160, 595)), 4, 4, 6,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0147 : BasePool := (.node gPool8p8_pool8Part0145
    gPool8p8_pool8Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0148 : BasePool := (.node gPool8p8_pool8Part0144
    gPool8p8_pool8Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0149 : BasePool := (.leaf ⟨((-4915, -1280, 8620), (2848,
    -9589, 200), (8236, 2552, 5075)),
    4, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0150 : BasePool := (.leaf ⟨((-6931, 5608, 4540), (-5800,
    -8075, 1120), (4292, -1856, 8845)), 4, 4,
    14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0151 : BasePool := (.node gPool8p8_pool8Part0149
    gPool8p8_pool8Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0152 : BasePool := (.leaf ⟨((133, 9956, 980), (-9644, -133,
    2660), (2660, -980, 9595)), 4, 4,
    16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0153 : BasePool := (.leaf ⟨((-4205, 8540, 3080), (-8932,
    -4499, 280), (1624, -2632, 9515)), 4, 4, 16,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0154 : BasePool := (.node gPool8p8_pool8Part0152
    gPool8p8_pool8Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0155 : BasePool := (.node gPool8p8_pool8Part0151
    gPool8p8_pool8Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0156 : BasePool := (.node gPool8p8_pool8Part0148
    gPool8p8_pool8Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0157 : BasePool := (.node gPool8p8_pool8Part0141
    gPool8p8_pool8Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0158 : BasePool := (.leaf ⟨((3307, 224, 9440), (-3424,
    -9293,
    1420), (8800,
    -3700, -2995)), 4, 4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0159 : BasePool := (.leaf ⟨((-6779, -6028, 4220), (2180,
    3835,
    8980), (-7028,
    7004, -1285)), 4, 4, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0160 : BasePool := (.node gPool8p8_pool8Part0158
    gPool8p8_pool8Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0161 : BasePool := (.leaf ⟨((7163, -5684, 4060), (1316,
    -4613,
    -8780),
    (6860, 6820, -2555)), 4, 4, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0162 : BasePool := (.leaf ⟨((-8723, 764, -4840), (2236,
    -8173,
    -5320),
    (-4360, -5720, 6955)), 4, 4, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0163 : BasePool := (.node gPool8p8_pool8Part0161
    gPool8p8_pool8Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0164 : BasePool := (.node gPool8p8_pool8Part0160
    gPool8p8_pool8Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0165 : BasePool := (.leaf ⟨((-7685, 1628, -6196), (-6380,
    -2821, 7172), (-580, 9460, 3205)), 4, 5, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0166 : BasePool := (.leaf ⟨((-7955, -2248, 5636), (-760,
    9589,
    2752), (-6020, 1760, -7795)), 4, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0167 : BasePool := (.node gPool8p8_pool8Part0165
    gPool8p8_pool8Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0168 : BasePool := (.leaf ⟨((-8845, -4304, 1828), (-2320,
    7435, 6280), (-4060, 5128, -7571)), 4, 5, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0169 : BasePool := (.leaf ⟨((-5075, -1516, -8488), (6380,
    5965,
    -4880), (5800, -7888, -2059)), 4, 5, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0170 : BasePool := (.node gPool8p8_pool8Part0168
    gPool8p8_pool8Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0171 : BasePool := (.node gPool8p8_pool8Part0167
    gPool8p8_pool8Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0172 : BasePool := (.node gPool8p8_pool8Part0164
    gPool8p8_pool8Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0173 : BasePool := (.leaf ⟨((-7085, 1928,
    -6796), (-6920, -3829, 6128), (-1420, 9040, 4045)), 4, 5, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0174 : BasePool := (.leaf ⟨((5645, 2236,
    -7952), (-580, 9715, 2320), (8240, -848, 5611)), 4, 5, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0175 : BasePool := (.node gPool8p8_pool8Part0173
    gPool8p8_pool8Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0176 : BasePool := (.leaf ⟨((9715, 188,
    2384), (-580, -9491, 3112), (2320, -3160, -9205)), 4, 5, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0177 : BasePool := (.leaf ⟨((-8525, 4532,
    2624), (1100, 6451, -7568), (-5120, -6160, -5995)), 4, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0178 : BasePool := (.node gPool8p8_pool8Part0176
    gPool8p8_pool8Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0179 : BasePool := (.node gPool8p8_pool8Part0175
    gPool8p8_pool8Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0180 : BasePool := (.leaf ⟨((5845, -40, 8120), (7880,
    -2387,
    -5684), (1960, 9716, -1363)), 4, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0181 : BasePool := (.leaf ⟨((5515,
    -928, -8296), (8320, 1421, 5372), (680, -9860, 1555)), 4, 6, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0182 : BasePool := (.node gPool8p8_pool8Part0180
    gPool8p8_pool8Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0183 : BasePool := (.leaf ⟨((-7955,
    -3160, 5180), (-4360, 8917, -1256), (-4220, -3256, -8467)), 4, 6, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0184 : BasePool := (.leaf ⟨((5755,
    -6388, -5116), (8060, 5509, 2188), (1420, -5380, 8315)), 4, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0185 : BasePool := (.node gPool8p8_pool8Part0183
    gPool8p8_pool8Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0186 : BasePool := (.node gPool8p8_pool8Part0182
    gPool8p8_pool8Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0187 : BasePool := (.node gPool8p8_pool8Part0179
    gPool8p8_pool8Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0188 : BasePool := (.node gPool8p8_pool8Part0172
    gPool8p8_pool8Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0189 : BasePool := (.node gPool8p8_pool8Part0157
    gPool8p8_pool8Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0190 : BasePool := (.leaf ⟨((3335, 9338, 1334), (-6670,
    3335,
    -6670), (-6670, 1334, 7337)),
    1, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0191 : BasePool := (.leaf ⟨((-5655, 2610, 7830), (7830,
    -1305,
    6090), (2610, 9570, -1305)), 0, 0,
    16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0192 : BasePool := (.node gPool8p8_pool8Part0190
    gPool8p8_pool8Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0193 : BasePool := (.leaf ⟨((-1305, -7830, 6090), (-2610,
    -5655, -7830), (9570, -2610, -1305)),
    0, 0, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0194 : BasePool := (.leaf ⟨((-5655, -2610, 7830), (-7830,
    -1305, -6090), (2610, -9570, -1305)), 0,
    0, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0195 : BasePool := (.node gPool8p8_pool8Part0193
    gPool8p8_pool8Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0196 : BasePool := (.node gPool8p8_pool8Part0192
    gPool8p8_pool8Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0197 : BasePool := (.leaf ⟨((1035, 8280, 5520), (8280,
    -3795,
    4140), (5520, 4140,
    -7245)), 0, 0, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0198 : BasePool := (.leaf ⟨((-1305, -6090, -7830), (-9570,
    -1305, 2610), (-2610, 7830,
    -5655)), 0, 0, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0199 : BasePool := (.node gPool8p8_pool8Part0197
    gPool8p8_pool8Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0200 : BasePool := (.leaf ⟨((1035, -5520, 8280), (-5520,
    -7245, -4140), (8280,
    -4140, -3795)), 0, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0201 : BasePool := (.leaf ⟨((1305, -9918, 174), (9570,
    1305,
    2610), (-2610, -174,
    9657)), 0, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0202 : BasePool := (.node gPool8p8_pool8Part0200
    gPool8p8_pool8Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0203 : BasePool := (.node gPool8p8_pool8Part0199
    gPool8p8_pool8Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0204 : BasePool := (.node gPool8p8_pool8Part0196
    gPool8p8_pool8Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0205 : BasePool := (.leaf ⟨((-5655, -2610, -7830), (6786,
    -6873,
    -2610), (-4698, -6786, 5655)), 0, 4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0206 : BasePool := (.leaf ⟨((-7047, -3654, 6090), (6090,
    1305,
    7830), (-3654, 9222, 1305)), 0, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0207 : BasePool := (.node gPool8p8_pool8Part0205
    gPool8p8_pool8Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0208 : BasePool := (.leaf ⟨((-9657, -174, 2610), (2610,
    -1305,
    9570), (174, 9918, 1305)), 0, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0209 : BasePool := (.leaf ⟨((1595, -7540, -6380), (-9860,
    -1595, -580),
    (-580, 6380, -7685)), 2, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0210 : BasePool := (.node gPool8p8_pool8Part0208
    gPool8p8_pool8Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0211 : BasePool := (.node gPool8p8_pool8Part0207
    gPool8p8_pool8Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0212 : BasePool := (.leaf ⟨((-10005, 0, 0), (0, 7245,
    6900),
    (0, 6900, -7245)), 0, 0, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0213 : BasePool := (.leaf ⟨((9715, 580, -2320), (580, 8845,
    4640), (2320, -4640,
    8555)), 2, 0, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0214 : BasePool := (.node gPool8p8_pool8Part0212
    gPool8p8_pool8Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0215 : BasePool := (.leaf ⟨((1305, -7830, 6090), (6090,
    5481,
    5742), (-7830, 2958,
    5481)), 0, 6, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0216 : BasePool := (.leaf ⟨((1305, -7830, -6090), (6090,
    5481,
    -5742), (7830, -2958,
    5481)), 0, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0217 : BasePool := (.node gPool8p8_pool8Part0215
    gPool8p8_pool8Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0218 : BasePool := (.node gPool8p8_pool8Part0214
    gPool8p8_pool8Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0219 : BasePool := (.node gPool8p8_pool8Part0211
    gPool8p8_pool8Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0220 : BasePool := (.node gPool8p8_pool8Part0204
    gPool8p8_pool8Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0221 : BasePool := (.leaf ⟨((-1035, 8280, 5520), (552,
    5589,
    -8280), (-9936, -552, -1035)), 0, 4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0222 : BasePool := (.leaf ⟨((4347, -5796, -6900), (8004,
    6003,
    0),
    (4140, -5520, 7245)), 0, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0223 : BasePool := (.node gPool8p8_pool8Part0221
    gPool8p8_pool8Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0224 : BasePool := (.leaf ⟨((-1035, 9384, 3312), (-8280,
    1035,
    -5520), (-5520, -3312, 7659)), 0, 5, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0225 : BasePool := (.leaf ⟨((10005, 0, 0), (0, -1173,
    -9936),
    (0,
    9936, -1173)), 0, 6, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0226 : BasePool := (.node gPool8p8_pool8Part0224
    gPool8p8_pool8Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0227 : BasePool := (.node gPool8p8_pool8Part0223
    gPool8p8_pool8Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0228 : BasePool := (.leaf ⟨((-5075, 2900, -8120), (-6380,
    5075,
    5800), (5800, 8120, -725)), 3, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0229 : BasePool := (.leaf ⟨((2185, 2530, 9430), (-7130,
    7015,
    -230),
    (-6670, -6670, 3335)), 1, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0230 : BasePool := (.node gPool8p8_pool8Part0228
    gPool8p8_pool8Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0231 : BasePool := (.leaf ⟨((-1305, 7830, 6090), (-9222,
    1305,
    -3654), (-3654, -6090, 7047)), 0, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0232 : BasePool := (.leaf ⟨((4089, -7830, 4698), (7830,
    5655,
    2610),
    (-4698, 2610, 8439)), 0, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0233 : BasePool := (.node gPool8p8_pool8Part0231
    gPool8p8_pool8Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0234 : BasePool := (.node gPool8p8_pool8Part0230
    gPool8p8_pool8Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0235 : BasePool := (.node gPool8p8_pool8Part0227
    gPool8p8_pool8Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0236 : BasePool := (.leaf ⟨((69, 9108, 4140), (-4140,
    3795, -8280), (-9108, -1656, 3795)), 0, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0237 : BasePool := (.leaf ⟨((1595, 7540, -6380), (9860,
    -1595,
    580), (-580, -6380, -7685)), 4, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0238 : BasePool := (.node gPool8p8_pool8Part0236
    gPool8p8_pool8Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0239 : BasePool := (.leaf ⟨((1595, -9860, 580), (9628,
    1421,
    -2320), (2204, 928, 9715)), 4, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0240 : BasePool := (.leaf ⟨((3335, 230, -9430), (-6670,
    -7015,
    -2530),
    (-6670, 7130, -2185)), 1, 0, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0241 : BasePool := (.node gPool8p8_pool8Part0239
    gPool8p8_pool8Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0242 : BasePool := (.node gPool8p8_pool8Part0238
    gPool8p8_pool8Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0243 : BasePool := (.leaf ⟨((-8901, 1932, 4140), (-4140,
    -7245, -5520), (1932, -6624, 7245)), 0, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0244 : BasePool := (.leaf ⟨((-7245, -5520, 4140), (0,
    -6003,
    -8004), (6900, -5796, 4347)), 0, 5, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0245 : BasePool := (.node gPool8p8_pool8Part0243
    gPool8p8_pool8Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0246 : BasePool := (.leaf ⟨((4025, -8050, 4370), (-5750,
    1495, 8050), (-7130, -5750, -4025)), 1, 0, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0247 : BasePool := (.leaf ⟨((3973, -9164, -580), (8236,
    3277,
    4640), (-4060, -2320, 8845)), 2, 4, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0248 : BasePool := (.node gPool8p8_pool8Part0246
    gPool8p8_pool8Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0249 : BasePool := (.node gPool8p8_pool8Part0245
    gPool8p8_pool8Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0250 : BasePool := (.node gPool8p8_pool8Part0242
    gPool8p8_pool8Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0251 : BasePool := (.node gPool8p8_pool8Part0235
    gPool8p8_pool8Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0252 : BasePool := (.node gPool8p8_pool8Part0220
    gPool8p8_pool8Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0253 : BasePool := (.node gPool8p8_pool8Part0189
    gPool8p8_pool8Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0254 : BasePool := (.node gPool8p8_pool8Part0126
    gPool8p8_pool8Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0255 : BasePool := (.leaf ⟨((-1595, 9628, 2204), (9860,
    1421,
    928), (580, 2320, -9715)), 2, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0256 : BasePool := (.leaf ⟨((-8555, 928, -5104), (4640,
    5771,
    -6728), (2320, -8120, -5365)), 2, 6, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0257 : BasePool := (.node gPool8p8_pool8Part0255
    gPool8p8_pool8Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0258 : BasePool := (.leaf ⟨((-7785, 3630, 5130), (-6030,
    -6615, -4470), (1770, -6570, 7335)), 0, 0, 8,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0259 : BasePool := (.leaf ⟨((7685, -580, -6380), (4292,
    -6931,
    5800), (-4756, -7192, -5075)), 2, 4, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0260 : BasePool := (.node gPool8p8_pool8Part0258
    gPool8p8_pool8Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0261 : BasePool := (.node gPool8p8_pool8Part0257
    gPool8p8_pool8Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0262 : BasePool := (.leaf ⟨((7545, -6030, -2610), (-5310,
    -3255, -7830), (3870, 7290, -5655)), 0,
    0, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0263 : BasePool := (.leaf ⟨((7015, -4094, -5842), (2530,
    -6233, 7406), (-6670, -6670, -3335)), 2, 5,
    0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0264 : BasePool := (.node gPool8p8_pool8Part0262
    gPool8p8_pool8Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0265 : BasePool := (.leaf ⟨((7245, 0, -6900), (5520, -6003,
    5796), (-4140, -8004, -4347)), 0, 5,
    0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0266 : BasePool := (.leaf ⟨((3795, -9108, 1656), (4140, 69,
    -9108), (8280, 4140, 3795)), 0, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0267 : BasePool := (.node gPool8p8_pool8Part0265
    gPool8p8_pool8Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0268 : BasePool := (.node gPool8p8_pool8Part0264
    gPool8p8_pool8Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0269 : BasePool := (.node gPool8p8_pool8Part0261
    gPool8p8_pool8Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0270 : BasePool := (.leaf ⟨((-1035, -9384, -3312), (8280,
    1035, -5520), (5520, -3312,
    7659)), 0, 5, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0271 : BasePool := (.leaf ⟨((-5543, 8326, -230), (5750,
    4025,
    7130), (6026, 3818, -7015)),
    1, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0272 : BasePool := (.node gPool8p8_pool8Part0270
    gPool8p8_pool8Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0273 : BasePool := (.leaf ⟨((8855, 1610, -4370), (4646,
    -3703,
    8050), (-322, -9154,
    -4025)), 2, 4, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0274 : BasePool := (.leaf ⟨((4205, -8120, 4060), (-8120,
    -1363, 5684), (-4060, -5684,
    -7163)), 4, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0275 : BasePool := (.node gPool8p8_pool8Part0273
    gPool8p8_pool8Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0276 : BasePool := (.node gPool8p8_pool8Part0272
    gPool8p8_pool8Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0277 : BasePool := (.leaf ⟨((6345, -4770, -6090), (-5790,
    2295, -7830),
    (5130, 8490, -1305)), 0, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0278 : BasePool := (.leaf ⟨((1305, -7830, -6090), (8490,
    -2295, 4770), (-5130,
    -5790, 6345)), 0, 0, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0279 : BasePool := (.node gPool8p8_pool8Part0277
    gPool8p8_pool8Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0280 : BasePool := (.leaf ⟨((-5895, -2010, 7830), (6570,
    4455,
    6090),
    (-4710, 8730, -1305)), 0, 0, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0281 : BasePool := (.leaf ⟨((1305, -2610, 9570), (1470,
    -9495,
    -2790), (9810,
    1770, -855)), 0, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0282 : BasePool := (.node gPool8p8_pool8Part0280
    gPool8p8_pool8Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0283 : BasePool := (.node gPool8p8_pool8Part0279
    gPool8p8_pool8Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0284 : BasePool := (.node gPool8p8_pool8Part0276
    gPool8p8_pool8Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0285 : BasePool := (.node gPool8p8_pool8Part0269
    gPool8p8_pool8Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0286 : BasePool := (.leaf ⟨((-855, -3510, 9330),
    (4470, -8505, -2790), (8910, 3930, 2295)), 0, 0, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0287 : BasePool := (.leaf ⟨((7335, -6570, 1770), (-4470,
    -6615, -6030), (5130, 3630, -7785)), 0, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0288 : BasePool := (.node gPool8p8_pool8Part0286
    gPool8p8_pool8Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0289 : BasePool := (.leaf ⟨((5895, 2430, -7710),
    (3090, -9495, -630), (-7470, -2010, -6345)), 0, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0290 : BasePool := (.leaf ⟨((2295, 8910, 3930),
    (9330, -855, -3510), (-2790, 4470, -8505)), 0, 0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0291 : BasePool := (.node gPool8p8_pool8Part0289
    gPool8p8_pool8Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0292 : BasePool := (.node gPool8p8_pool8Part0288
    gPool8p8_pool8Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0293 : BasePool := (.leaf ⟨((-3703,
    -8050, -4646), (-9154, 4025, 322), (1610, 4370, -8855)), 2, 3, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0294 : BasePool := (.leaf ⟨((4025, -2254,
    8878), (-8050, -5497, 2254), (4370, -8050, -4025)), 2, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0295 : BasePool := (.node gPool8p8_pool8Part0293
    gPool8p8_pool8Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0296 : BasePool := (.leaf ⟨((3335,
    6670, -6670), (-230, -7015, -7130), (-9430, 2530, -2185)), 3, 0, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0297 : BasePool := (.leaf ⟨((-3255,
    -9450, -450), (-9450, 3225, 630), (-450, 630, -9975)), 0, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0298 : BasePool := (.node gPool8p8_pool8Part0296
    gPool8p8_pool8Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0299 : BasePool := (.node gPool8p8_pool8Part0295
    gPool8p8_pool8Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0300 : BasePool := (.node gPool8p8_pool8Part0292
    gPool8p8_pool8Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0301 : BasePool := (.leaf ⟨((-5625, -4950, 6630), (-8250,
    2745, -4950), (630, -8250, -5625)), 0, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0302 : BasePool := (.leaf ⟨((8775, 2850, 3870), (-3150,
    9495,
    150), (-3630, -1350, 9225)), 0, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0303 : BasePool := (.node gPool8p8_pool8Part0301
    gPool8p8_pool8Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0304 : BasePool := (.leaf ⟨((1065, 7470, 6570), (-4770,
    -5415,
    6930), (8730, -3870, 2985)), 0, 0, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0305 : BasePool := (.leaf ⟨((7335, 5130, -4470), (-1770,
    7785,
    6030), (6570, -3630, 6615)), 0, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0306 : BasePool := (.node gPool8p8_pool8Part0304
    gPool8p8_pool8Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0307 : BasePool := (.node gPool8p8_pool8Part0303
    gPool8p8_pool8Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0308 : BasePool := (.leaf ⟨((9495, -2010, 2430), (-630,
    6345,
    7710), (-3090, -7470, 5895)), 0, 0, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0309 : BasePool := (.leaf ⟨((-9545, -2990, -230), (2530,
    -8441, 4738), (-1610, 4462, 8809)), 1, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0310 : BasePool := (.node gPool8p8_pool8Part0308
    gPool8p8_pool8Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0311 : BasePool := (.leaf ⟨((7015, 4462, -5566), (2530,
    -8855,
    -3910), (-6670, 1334, -7337)), 2, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0312 : BasePool := (.leaf ⟨((9205, -560, -3880), (-3440,
    3595,
    -8680), (1880, 9320, 3115)), 2, 0, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0313 : BasePool := (.node gPool8p8_pool8Part0311
    gPool8p8_pool8Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0314 : BasePool := (.node gPool8p8_pool8Part0310
    gPool8p8_pool8Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0315 : BasePool := (.node gPool8p8_pool8Part0307
    gPool8p8_pool8Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0316 : BasePool := (.node gPool8p8_pool8Part0300
    gPool8p8_pool8Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0317 : BasePool := (.node gPool8p8_pool8Part0285
    gPool8p8_pool8Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0318 : BasePool := (.leaf ⟨((205, 1120, -9940), (7280,
    -6835,
    -620), (-6860,
    -7220, -955)), 2, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0319 : BasePool := (.leaf ⟨((755, -9920, -1060), (1520,
    1165,
    -9820), (9860, 580,
    1595)), 3, 0, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0320 : BasePool := (.node gPool8p8_pool8Part0318
    gPool8p8_pool8Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0321 : BasePool := (.leaf ⟨((-5515, -680, 8320), (-5720,
    -6955, -4360), (6080,
    -7160, 3445)), 4, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0322 : BasePool := (.leaf ⟨((-5555, 3920, 7340), (8320,
    2765,
    4820), (-140, 8780,
    -4795)), 4, 0, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0323 : BasePool := (.node gPool8p8_pool8Part0321
    gPool8p8_pool8Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0324 : BasePool := (.node gPool8p8_pool8Part0320
    gPool8p8_pool8Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0325 : BasePool := (.leaf ⟨((-3255, -450, 9450), (-450,
    -9975,
    -630),
    (9450, -630, 3225)), 0, 0, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0326 : BasePool := (.leaf ⟨((3465, -1470, -9270), (-6930,
    -7065, -1470),
    (-6330, 6930, -3465)), 0, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0327 : BasePool := (.node gPool8p8_pool8Part0325
    gPool8p8_pool8Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0328 : BasePool := (.leaf ⟨((-3335, -1334, -9338), (-230,
    9913,
    -1334), (9430, -230, -3335)), 1, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0329 : BasePool := (.leaf ⟨((1495, 3266, -9338), (-9890,
    713,
    -1334),
    (230, 9430, 3335)), 3, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0330 : BasePool := (.node gPool8p8_pool8Part0328
    gPool8p8_pool8Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0331 : BasePool := (.node gPool8p8_pool8Part0327
    gPool8p8_pool8Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0332 : BasePool := (.node gPool8p8_pool8Part0324
    gPool8p8_pool8Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0333 : BasePool := (.leaf ⟨((-4795, 4820, 7340), (8780,
    2765, 3920), (-140, 8320, -5555)), 1, 0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0334 : BasePool := (.leaf ⟨((-1555, 8060, 5720), (260,
    -5755,
    8180), (9880, 1420, 685)), 1, 0, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0335 : BasePool := (.node gPool8p8_pool8Part0333
    gPool8p8_pool8Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0336 : BasePool := (.leaf ⟨((245, -6160, -7880), (-6640,
    -5995,
    4480), (-7480, 5120, -4235)), 2, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0337 : BasePool := (.leaf ⟨((-1555, 5720, -8060), (9880,
    685,
    -1420),
    (-260, -8180, -5755)), 2, 0, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0338 : BasePool := (.node gPool8p8_pool8Part0336
    gPool8p8_pool8Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0339 : BasePool := (.node gPool8p8_pool8Part0335
    gPool8p8_pool8Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0340 : BasePool := (.leaf ⟨((-8645, -1460, 4820), (-4940,
    595, -8680), (980, -9880, -1235)), 2, 0, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0341 : BasePool := (.leaf ⟨((8845, 4060, -2320), (1340,
    2555,
    9580), (4480, -8780, 1715)), 2, 0, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0342 : BasePool := (.node gPool8p8_pool8Part0340
    gPool8p8_pool8Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0343 : BasePool := (.leaf ⟨((7685, 6380, 580), (-3980,
    4045,
    8240), (5020, -6560, 5645)), 2, 0, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0344 : BasePool := (.leaf ⟨((245, 6640, -7480), (-6160,
    5995,
    5120),
    (7880, 4480, 4235)), 3, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0345 : BasePool := (.node gPool8p8_pool8Part0343
    gPool8p8_pool8Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0346 : BasePool := (.node gPool8p8_pool8Part0342
    gPool8p8_pool8Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0347 : BasePool := (.node gPool8p8_pool8Part0339
    gPool8p8_pool8Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0348 : BasePool := (.node gPool8p8_pool8Part0332
    gPool8p8_pool8Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0349 : BasePool := (.leaf ⟨((-8315, -1420,
    5380), (-4820, -2995, -8240), (2780, -9440, 1805)), 3, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0350 : BasePool := (.leaf ⟨((3595, 3440,
    8680), (560, 9205, -3880), (-9320, 1880, 3115)), 3, 0, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0351 : BasePool := (.node gPool8p8_pool8Part0349
    gPool8p8_pool8Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0352 : BasePool := (.leaf ⟨((-2885, 20,
    9580), (-4180, -9005, -1240), (8620, -4360, 2605)), 3, 0, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0353 : BasePool := (.leaf ⟨((-235, -1280,
    -9920), (-1280, 9845, -1240), (9920, 1240, -395)), 4, 0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0354 : BasePool := (.node gPool8p8_pool8Part0352
    gPool8p8_pool8Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0355 : BasePool := (.node gPool8p8_pool8Part0351
    gPool8p8_pool8Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0356 : BasePool := (.leaf ⟨((-595, -8780, -4760), (-3980,
    -4165, 8180), (-9160, 2380, -3245)), 4, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0357 : BasePool := (.leaf ⟨((755, 7300, -6800), (-4700,
    -5755,
    -6700), (-8800, 3700, 2995)), 4, 0, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0358 : BasePool := (.node gPool8p8_pool8Part0356
    gPool8p8_pool8Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0359 : BasePool := (.leaf ⟨((5365, -7480, 3920), (-8120,
    -5845, -40), (2320, -3160, -9205)), 4, 0, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0360 : BasePool := (.leaf ⟨((6009, -7938, 990), (-1638, -9,
    9870), (-7830, -6090, -1305)), 0, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0361 : BasePool := (.node gPool8p8_pool8Part0359
    gPool8p8_pool8Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0362 : BasePool := (.node gPool8p8_pool8Part0358
    gPool8p8_pool8Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0363 : BasePool := (.node gPool8p8_pool8Part0355
    gPool8p8_pool8Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0364 : BasePool := (.leaf ⟨((2727, -9414, -2010), (-3870,
    -2985, 8730), (-8814, -1602,
    -4455)), 0, 1, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0365 : BasePool := (.leaf ⟨((8361, 1770, 5202), (2850,
    -9495,
    -1350), (4698, 2610,
    -8439)), 0, 3, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0366 : BasePool := (.node gPool8p8_pool8Part0364
    gPool8p8_pool8Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0367 : BasePool := (.leaf ⟨((-4743, 7074, -5250), (-4410,
    3255, 8370), (7626,
    6282, 1575)), 0, 4, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0368 : BasePool := (.leaf ⟨((9495, 1350, 2850), (-2430,
    -2631,
    9342), (2010, -9558,
    -2169)), 0, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0369 : BasePool := (.node gPool8p8_pool8Part0367
    gPool8p8_pool8Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0370 : BasePool := (.node gPool8p8_pool8Part0366
    gPool8p8_pool8Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0371 : BasePool := (.leaf ⟨((-3465, -6534, 6738), (-6930,
    -3063, -6534),
    (6330, -6930, -3465)), 0, 5, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0372 : BasePool := (.leaf ⟨((855, -4446, -8922), (3510,
    -8247,
    4446),
    (-9330, -3510, 855)), 0, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0373 : BasePool := (.node gPool8p8_pool8Part0371
    gPool8p8_pool8Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0374 : BasePool := (.leaf ⟨((725, -9976, -232), (8120, 725,
    -5800),
    (5800, 232, 8149)), 1, 6, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0375 : BasePool := (.leaf ⟨((-7545, 3870, 5310), (-2610,
    5655,
    -7830), (-6030,
    -7290, -3255)), 0, 0, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0376 : BasePool := (.node gPool8p8_pool8Part0374
    gPool8p8_pool8Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0377 : BasePool := (.node gPool8p8_pool8Part0373
    gPool8p8_pool8Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0378 : BasePool := (.node gPool8p8_pool8Part0370
    gPool8p8_pool8Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0379 : BasePool := (.node gPool8p8_pool8Part0363
    gPool8p8_pool8Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0380 : BasePool := (.node gPool8p8_pool8Part0348
    gPool8p8_pool8Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0381 : BasePool := (.node gPool8p8_pool8Part0317
    gPool8p8_pool8Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0382 : BasePool := (.leaf ⟨((-4455,
    -3630, -8190), (8910, -2745, -3630), (-930, -8910, 4455)), 0, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0383 : BasePool := (.leaf ⟨((-855, 4470,
    8910), (-3510, -8505, 3930), (9330, -2790, 2295)), 0, 0, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0384 : BasePool := (.node gPool8p8_pool8Part0382
    gPool8p8_pool8Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0385 : BasePool := (.leaf ⟨((2985, -8730,
    -3870), (-6570, 1065, -7470), (6930, 4770, -5415)), 0, 0, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0386 : BasePool := (.leaf ⟨((-9975, 630, 450),
    (630, 3225, 9450), (450, 9450, -3255)), 0, 0, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0387 : BasePool := (.node gPool8p8_pool8Part0385
    gPool8p8_pool8Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0388 : BasePool := (.node gPool8p8_pool8Part0384
    gPool8p8_pool8Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0389 : BasePool := (.leaf ⟨((-9975, -630,
    -450), (-630, 3225, 9450), (-450, 9450, -3255)), 0, 0, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0390 : BasePool := (.leaf ⟨((1065, -4770, -8730),
    (7470, -5415, 3870), (-6570, -6930, 2985)), 0, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0391 : BasePool := (.node gPool8p8_pool8Part0389
    gPool8p8_pool8Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0392 : BasePool := (.leaf ⟨((1305, 7830, 6090),
    (4710, -5895, 6570), (8730, 2010, -4455)), 0, 0, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0393 : BasePool := (.leaf ⟨((3225, 630, -9450), (630,
    -9975, -450), (-9450, -450, -3255)), 0, 0, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0394 : BasePool := (.node gPool8p8_pool8Part0392
    gPool8p8_pool8Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0395 : BasePool := (.node gPool8p8_pool8Part0391
    gPool8p8_pool8Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0396 : BasePool := (.node gPool8p8_pool8Part0388
    gPool8p8_pool8Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0397 : BasePool := (.leaf ⟨((1575,
    -8370, -5250), (-9870, -1575, -450), (-450, 5250, -8505)), 0, 0, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0398 : BasePool := (.leaf ⟨((-3255,
    8550, -4050), (8550, 825, -5130), (-4050, -5130, -7575)), 0, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0399 : BasePool := (.node gPool8p8_pool8Part0397
    gPool8p8_pool8Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0400 : BasePool := (.leaf ⟨((-2745, 3630, 8910), (8910,
    4455,
    930), (-3630, 8190, -4455)), 0, 0, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0401 : BasePool := (.leaf ⟨((585,
    -9870, 1530), (7470, -585, -6630), (6630, 1530, 7335)), 0, 0, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0402 : BasePool := (.node gPool8p8_pool8Part0400
    gPool8p8_pool8Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0403 : BasePool := (.node gPool8p8_pool8Part0399
    gPool8p8_pool8Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0404 : BasePool := (.leaf ⟨((6345, -7710, 630), (7470,
    5895,
    -3090), (2010, 2430, 9495)), 0, 0, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0405 : BasePool := (.leaf ⟨((2245,
    -3500, 9100), (3500, 9005, 2600), (-9100, 2600, 3245)), 1, 0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0406 : BasePool := (.node gPool8p8_pool8Part0404
    gPool8p8_pool8Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0407 : BasePool := (.leaf ⟨((-7675,
    6380, -700), (3500, 5075, 7880), (5380, 5800, -6125)), 1, 0, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0408 : BasePool := (.leaf ⟨((-9715, -580,
    -2320), (2020, 3205, -9260), (1280, -9460, -2995)), 1, 0, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0409 : BasePool := (.node gPool8p8_pool8Part0407
    gPool8p8_pool8Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0410 : BasePool := (.node gPool8p8_pool8Part0406
    gPool8p8_pool8Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0411 : BasePool := (.node gPool8p8_pool8Part0403
    gPool8p8_pool8Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0412 : BasePool := (.node gPool8p8_pool8Part0396
    gPool8p8_pool8Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0413 : BasePool := (.leaf ⟨((-965, -9020, -4220), (8380,
    1555,
    -5240), (5380, -4040, 7405)), 1, 0, 10,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0414 : BasePool := (.leaf ⟨((4525, -8120, 3700), (8600,
    5075,
    620), (-2380, 2900, 9275)), 1, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0415 : BasePool := (.node gPool8p8_pool8Part0413
    gPool8p8_pool8Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0416 : BasePool := (.leaf ⟨((2555, -4060, 8780), (-1340,
    8845,
    4480), (-9580, -2320, 1715)), 1, 0, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0417 : BasePool := (.leaf ⟨((-9005, -20, 4360), (4180,
    -2885,
    8620), (1240, 9580, 2605)), 1, 0, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0418 : BasePool := (.node gPool8p8_pool8Part0416
    gPool8p8_pool8Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0419 : BasePool := (.node gPool8p8_pool8Part0415
    gPool8p8_pool8Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0420 : BasePool := (.leaf ⟨((-955, -6460, 7580), (1660,
    7405,
    6520), (-9820, 1880, 365)), 1, 0, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0421 : BasePool := (.leaf ⟨((9595, -980, -2660), (2380,
    7885,
    5680), (1540, -6080, 7795)), 1, 0, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0422 : BasePool := (.node gPool8p8_pool8Part0420
    gPool8p8_pool8Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0423 : BasePool := (.leaf ⟨((8645, 980, -4940), (-4820,
    -1235,
    -8680), (-1460, 9880, -595)), 2, 0, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0424 : BasePool := (.leaf ⟨((3245, -280, 9460), (-6520,
    -7315,
    2020), (6860, -6820, -2555)), 2, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0425 : BasePool := (.node gPool8p8_pool8Part0423
    gPool8p8_pool8Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0426 : BasePool := (.node gPool8p8_pool8Part0422
    gPool8p8_pool8Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0427 : BasePool := (.node gPool8p8_pool8Part0419
    gPool8p8_pool8Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0428 : BasePool := (.leaf ⟨((-6395, 4180, -6460), (4180,
    -5165, -7480), (-6460, -7480, 1555)), 2,
    0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0429 : BasePool := (.leaf ⟨((-9355, 3080, -1760), (3080,
    9515,
    280), (1760, -280, -9845)), 2, 0, 18,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0430 : BasePool := (.node gPool8p8_pool8Part0428
    gPool8p8_pool8Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0431 : BasePool := (.leaf ⟨((755, 4220, 9040), (-9820,
    -1285,
    1420), (1760, -8980, 4045)), 2, 0, 24,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0432 : BasePool := (.leaf ⟨((-9205, -3920, -40), (2320,
    -5365,
    -8120), (3160, -7480, 5845)), 3, 0, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0433 : BasePool := (.node gPool8p8_pool8Part0431
    gPool8p8_pool8Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0434 : BasePool := (.node gPool8p8_pool8Part0430
    gPool8p8_pool8Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0435 : BasePool := (.leaf ⟨((2005, -7960, -5720), (6040,
    -3595, 7120), (-7720, -4880, 4085)), 3, 0,
    9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0436 : BasePool := (.leaf ⟨((-4205, 3080, -8540), (-8120,
    -5485, 2020), (-4060, 7780, 4805)), 3, 0, 15,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0437 : BasePool := (.node gPool8p8_pool8Part0435
    gPool8p8_pool8Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0438 : BasePool := (.leaf ⟨((6955, -4840, -5320), (-1960,
    5845, -7880), (6920, 6520, 3115)), 4, 0,
    13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0439 : BasePool := (.leaf ⟨((-595, -1460, 9880), (-4940,
    8645,
    980), (-8680, -4820, -1235)), 4, 0, 13,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0440 : BasePool := (.node gPool8p8_pool8Part0438
    gPool8p8_pool8Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0441 : BasePool := (.node gPool8p8_pool8Part0437
    gPool8p8_pool8Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0442 : BasePool := (.node gPool8p8_pool8Part0434
    gPool8p8_pool8Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0443 : BasePool := (.node gPool8p8_pool8Part0427
    gPool8p8_pool8Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0444 : BasePool := (.node gPool8p8_pool8Part0412
    gPool8p8_pool8Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0445 : BasePool := (.leaf ⟨((3955, -6820, -6160), (-9020,
    -4165,
    -1180), (-1760, 6020, -7795)), 4, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0446 : BasePool := (.leaf ⟨((9395, -3380, 640), (-20,
    -1915,
    -9820), (3440, 9220, -1805)), 4, 0, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0447 : BasePool := (.node gPool8p8_pool8Part0445
    gPool8p8_pool8Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0448 : BasePool := (.leaf ⟨((245, -8120, -5840), (-4280,
    -5365, 7280), (-9040, 2320, -3605)), 4, 0, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0449 : BasePool := (.leaf ⟨((-7085, 6920, -1420), (4280,
    2605,
    -8660), (-5620, -6740, -4805)), 4, 0, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0450 : BasePool := (.node gPool8p8_pool8Part0448
    gPool8p8_pool8Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0451 : BasePool := (.node gPool8p8_pool8Part0447
    gPool8p8_pool8Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0452 : BasePool := (.leaf ⟨((-9351, 582, 3510),
    (-2418, 6201, -7470), (-2610, -7830, -5655)), 0, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0453 : BasePool := (.leaf ⟨((2295, -2790, 9330),
    (-9486, 1527, 2790), (-2202, -9486, -2295)), 0, 1, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0454 : BasePool := (.node gPool8p8_pool8Part0452
    gPool8p8_pool8Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0455 : BasePool := (.leaf ⟨((-297, -6846,
    -7290), (4470, -6615, 6030), (-8946, -3078, 3255)), 0, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0456 : BasePool := (.leaf ⟨((-8439, -1602,
    5130), (4698, 2439, 8490), (-2610, 9570, -1305)), 0, 1, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0457 : BasePool := (.node gPool8p8_pool8Part0455
    gPool8p8_pool8Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0458 : BasePool := (.node gPool8p8_pool8Part0454
    gPool8p8_pool8Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0459 : BasePool := (.node gPool8p8_pool8Part0451
    gPool8p8_pool8Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0460 : BasePool := (.leaf ⟨((-6327, -6630, -4014), (4386,
    -7335, 5202), (-6390, 1530, 7545)), 0, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0461 : BasePool := (.leaf ⟨((9639, -1890, -1902), (-1530,
    -9705, 1890), (-2202, -1530, -9639)), 0, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0462 : BasePool := (.node gPool8p8_pool8Part0460
    gPool8p8_pool8Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0463 : BasePool := (.leaf ⟨((4599, 8550, 2418), (-8370,
    3255,
    4410), (2982, -4050, 8649)), 0, 3, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0464 : BasePool := (.leaf ⟨((-9225, 3870, 150), (-3258,
    -7545,
    -5706), (-2094, -5310, 8217)), 0, 3, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0465 : BasePool := (.node gPool8p8_pool8Part0463
    gPool8p8_pool8Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0466 : BasePool := (.node gPool8p8_pool8Part0462
    gPool8p8_pool8Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0467 : BasePool := (.leaf ⟨((2295, 9330, 2790), (-2202,
    -2295,
    9486), (9486, -2790, 1527)), 0, 3,
    7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0468 : BasePool := (.leaf ⟨((-2439, 9570, 1602), (8490,
    1305,
    5130), (4698, 2610, -8439)), 0, 3, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0469 : BasePool := (.node gPool8p8_pool8Part0467
    gPool8p8_pool8Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0470 : BasePool := (.leaf ⟨((-1305, 9570, -2610), (7062,
    2745,
    6534), (6966, -990, -7113)), 0, 3, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0471 : BasePool := (.leaf ⟨((9657, -2010, 1674), (174,
    -5895,
    -8082), (2610, 7830, -5655)), 0, 3, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0472 : BasePool := (.node gPool8p8_pool8Part0470
    gPool8p8_pool8Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0473 : BasePool := (.node gPool8p8_pool8Part0469
    gPool8p8_pool8Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0474 : BasePool := (.node gPool8p8_pool8Part0466
    gPool8p8_pool8Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0475 : BasePool := (.node gPool8p8_pool8Part0459
    gPool8p8_pool8Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0476 : BasePool := (.leaf ⟨((2871, 522, -9570), (8478,
    4521,
    2790), (4470, -8910,
    855)), 0, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0477 : BasePool := (.leaf ⟨((-7065, 1470, -6930), (-5334,
    5337, 6570), (4662, 8334,
    -2985)), 0, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0478 : BasePool := (.node gPool8p8_pool8Part0476
    gPool8p8_pool8Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0479 : BasePool := (.leaf ⟨((-2361, -9702, -630), (-9198,
    2439, -3090), (3150,
    -150, -9495)), 0, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0480 : BasePool := (.leaf ⟨((1575, -5250, -8370), (7626,
    -4743, 4410), (-6282,
    -7074, 3255)), 0, 4, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0481 : BasePool := (.node gPool8p8_pool8Part0479
    gPool8p8_pool8Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0482 : BasePool := (.node gPool8p8_pool8Part0478
    gPool8p8_pool8Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0483 : BasePool := (.leaf ⟨((8247, 5454, -1530), (4950,
    -5625,
    6630), (2754, -6222, -7335)), 0, 4, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0484 : BasePool := (.leaf ⟨((-5337, -8334, 1470), (6570,
    -2985,
    6930), (-5334, 4662, 7065)), 0, 4, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0485 : BasePool := (.node gPool8p8_pool8Part0483
    gPool8p8_pool8Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0486 : BasePool := (.leaf ⟨((-4089, -4698, 7830), (-8802,
    4311, -2010), (-2430, -7710, -5895)), 0, 4, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0487 : BasePool := (.leaf ⟨((1929, 8478, -4950), (4122,
    3879, 8250), (8910, -3630, -2745)), 0, 4, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0488 : BasePool := (.node gPool8p8_pool8Part0486
    gPool8p8_pool8Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0489 : BasePool := (.node gPool8p8_pool8Part0485
    gPool8p8_pool8Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0490 : BasePool := (.node gPool8p8_pool8Part0482
    gPool8p8_pool8Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0491 : BasePool := (.leaf ⟨((855,
    -8406, -5358), (8910, -1767, 4194), (-4470, -5130, 7335)), 0, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0492 : BasePool := (.leaf ⟨((9495,
    -2358, -2094), (2430, 9705, 90), (2010, -594, 9783)), 0, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0493 : BasePool := (.node gPool8p8_pool8Part0491
    gPool8p8_pool8Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0494 : BasePool := (.leaf ⟨((3465,
    9342, 906), (-9270, 3255, 1890), (1470, -1494, 9783)), 0, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0495 : BasePool := (.leaf ⟨((5655, -1278,
    -8154), (-7830, 2295, -5790), (2610, 9654, 297)), 0, 5, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0496 : BasePool := (.node gPool8p8_pool8Part0494
    gPool8p8_pool8Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0497 : BasePool := (.node gPool8p8_pool8Part0493
    gPool8p8_pool8Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0498 : BasePool := (.leaf ⟨((-7305, -6390, 2430), (-2430,
    5751, 7818), (-6390, 5118, -5751)), 0, 5, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0499 : BasePool := (.leaf ⟨((-9225, 3186, 2202), (1350,
    7977,
    -5886), (-3630, -5130, -7785)), 0, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0500 : BasePool := (.node gPool8p8_pool8Part0498
    gPool8p8_pool8Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0501 : BasePool := (.leaf ⟨((-2295, 66, -9738), (8490,
    -4887,
    -2034), (-4770, -8730, 1065)), 0, 6, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0502 : BasePool := (.leaf ⟨((1575, -8166, -5562), (-5250,
    -5463, 6534), (-8370, 1890, -5145)), 0, 6, 19,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0503 : BasePool := (.node gPool8p8_pool8Part0501
    gPool8p8_pool8Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0504 : BasePool := (.node gPool8p8_pool8Part0500
    gPool8p8_pool8Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0505 : BasePool := (.node gPool8p8_pool8Part0497
    gPool8p8_pool8Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0506 : BasePool := (.node gPool8p8_pool8Part0490
    gPool8p8_pool8Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0507 : BasePool := (.node gPool8p8_pool8Part0475
    gPool8p8_pool8Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0508 : BasePool := (.node gPool8p8_pool8Part0444
    gPool8p8_pool8Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0509 : BasePool := (.node gPool8p8_pool8Part0381
    gPool8p8_pool8Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p8_pool8Part0510 : BasePool := (.node gPool8p8_pool8Part0254
    gPool8p8_pool8Part0509)

/-- Generated certificate root. -/
noncomputable def pool8 : BasePool := gPool8p8_pool8Part0510

theorem pool8_ok : poolValid 23 29 dirs23 dirs29 pool8 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
