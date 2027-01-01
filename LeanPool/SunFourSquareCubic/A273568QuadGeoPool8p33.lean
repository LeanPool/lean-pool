/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p33 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool33` for the quad geo pool8p33 case. -/
noncomputable abbrev gPool8p33_pool33_part_0000 : BasePool := (.leaf ⟨((-2933, 9440, 1544), (640,
    1805, -9820), (-9544, -2780, -1133)), 4, 3, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0001 : BasePool := (.leaf ⟨((6283, 6656, 4040), (4256,
    -7283, 5380), (6520, -1660, -7405)), 4, 4, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0002 : BasePool := (.node gPool8p33_pool33_part_0000
    gPool8p33_pool33_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0003 : BasePool := (.leaf ⟨((-8149, 232, 5800),
    (-4360, 6355, -6380), (-3832, -7724, -5075)), 4, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0004 : BasePool := (.leaf ⟨((5741, 6712, -4700),
    (5800, 725, 8120), (5788, -7384, -3475)), 4, 4, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0005 : BasePool := (.node gPool8p33_pool33_part_0003
    gPool8p33_pool33_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0006 : BasePool := (.node gPool8p33_pool33_part_0002
    gPool8p33_pool33_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0007 : BasePool := (.leaf ⟨((-4469,
    -8008, -4000), (-8840, 3245, 3380), (-1408, 5044, -8525)), 4, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0008 : BasePool := (.leaf ⟨((-5555,
    7340, 3920), (6572, 979, 7480), (5104, 6728, -5365)), 4, 4, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0009 : BasePool := (.node gPool8p33_pool33_part_0007
    gPool8p33_pool33_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0010 : BasePool := (.leaf ⟨((3763,
    -4684, 8000), (8116, 5837, -400), (-4480, 6640, 5995)), 4, 4, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0011 : BasePool := (.leaf ⟨((6805, 6560,
    -3280), (1312, -5491, -8260), (-7216, 5188, -4595)), 4, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0012 : BasePool := (.node gPool8p33_pool33_part_0010
    gPool8p33_pool33_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0013 : BasePool := (.node gPool8p33_pool33_part_0009
    gPool8p33_pool33_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0014 : BasePool := (.node gPool8p33_pool33_part_0006
    gPool8p33_pool33_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0015 : BasePool := (.leaf ⟨((-1331, 9908, -400), (-1460,
    -595, -9880), (-9808, -1256, 1525)), 4, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0016 : BasePool := (.leaf ⟨((-7157, -1624, 6800), (-6824,
    -493, -7300), (1520, -9860, -755)), 4, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0017 : BasePool := (.node gPool8p33_pool33_part_0015
    gPool8p33_pool33_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0018 : BasePool := (.leaf ⟨((-571, 9628, -2660), (6740,
    -1595, -7220), (-7372, -2204, -6395)), 4, 4, 8,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0019 : BasePool := (.leaf ⟨((-773, 9164, -3940), (-3164,
    -3973, -8620), (-9460, 580, 3205)), 4, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0020 : BasePool := (.node gPool8p33_pool33_part_0018
    gPool8p33_pool33_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0021 : BasePool := (.node gPool8p33_pool33_part_0017
    gPool8p33_pool33_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0022 : BasePool := (.leaf ⟨((3629, -9272, -980), (7160,
    3445, -6080), (5972, 1504, 7885)), 4, 4,
    10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0023 : BasePool := (.leaf ⟨((5075, 5800, -6380), (-8488,
    2059, -4880), (-1516, 7888, 5965)), 4, 4, 15,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0024 : BasePool := (.node gPool8p33_pool33_part_0022
    gPool8p33_pool33_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0025 : BasePool := (.leaf ⟨((-3563, 2384, -9040), (6416,
    -6413, -4220), (-6800, -7300, 755)), 4, 4,
    16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0026 : BasePool := (.leaf ⟨((1211, -8348, 5380), (-1900,
    5125, 8380), (-9748, -2036, -965)), 4, 4, 17,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0027 : BasePool := (.node gPool8p33_pool33_part_0025
    gPool8p33_pool33_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0028 : BasePool := (.node gPool8p33_pool33_part_0024
    gPool8p33_pool33_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0029 : BasePool := (.node gPool8p33_pool33_part_0021
    gPool8p33_pool33_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0030 : BasePool := (.node gPool8p33_pool33_part_0014
    gPool8p33_pool33_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0031 : BasePool := (.leaf ⟨((4147, -6496, 6380), (8896,
    1397, -4360), (1940,
    7480, 6355)), 4, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0032 : BasePool := (.leaf ⟨((-9355, -1760, -3080), (1408,
    6131, -7780), (3256,
    -7708, -5485)), 4, 4, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0033 : BasePool := (.node gPool8p33_pool33_part_0031
    gPool8p33_pool33_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0034 : BasePool := (.leaf ⟨((-685, 9880, 1420), (3112,
    -1141, 9440), (9484,
    1088, -2995)), 4, 4, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0035 : BasePool := (.leaf ⟨((-3341, -8512, -4060),
    (-5600,
    -1675, 8120), (-7588,
    4984, -4205)), 4, 4, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0036 : BasePool := (.node gPool8p33_pool33_part_0034
    gPool8p33_pool33_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0037 : BasePool := (.node gPool8p33_pool33_part_0033
    gPool8p33_pool33_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0038 : BasePool := (.leaf ⟨((-2989, -6248, -7220),
    (-8600,
    -1525,
    4880), (-4148, 7664, -4915)), 4, 4, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0039 : BasePool := (.leaf ⟨((7867, 3044, -5380), (-1844,
    9467,
    2660), (5900, -1100, 8005)), 4, 4, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0040 : BasePool := (.node gPool8p33_pool33_part_0038
    gPool8p33_pool33_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0041 : BasePool := (.leaf ⟨((-6005, 4640, -6520), (2048,
    -6989, -6860), (-7736, -5452, 3245)), 4, 4, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0042 : BasePool := (.leaf ⟨((4915, -8704, 428), (1280,
    235,
    -9920), (8620, 4928, 1229)), 4, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0043 : BasePool := (.node gPool8p33_pool33_part_0041
    gPool8p33_pool33_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0044 : BasePool := (.node gPool8p33_pool33_part_0040
    gPool8p33_pool33_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0045 : BasePool := (.node gPool8p33_pool33_part_0037
    gPool8p33_pool33_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0046 : BasePool := (.leaf ⟨((-7795, -4640,
    -4220), (-1760, -4843, 8576), (-6020, 7424, 2957)), 4, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0047 : BasePool := (.leaf ⟨((2885, -7652, 5764),
    (4180, -4411, -7948), (8620, 4700, 1925)), 4, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0048 : BasePool := (.node gPool8p33_pool33_part_0046
    gPool8p33_pool33_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0049 : BasePool := (.leaf ⟨((2995, -9484, 1088),
    (1420, -685, -9880), (9440, 3112, 1141)), 4, 5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0050 : BasePool := (.leaf ⟨((-9365, 944, 3392), (-3280,
    1165, -9380), (-1280, -9892, -781)), 4, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0051 : BasePool := (.node gPool8p33_pool33_part_0049
    gPool8p33_pool33_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0052 : BasePool := (.node gPool8p33_pool33_part_0048
    gPool8p33_pool33_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0053 : BasePool := (.leaf ⟨((-955, -8852,
    4564), (6460, 2939, 7052), (-7580, 3620, 5435)), 4, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0054 : BasePool := (.leaf ⟨((-3475, 7624, -5468),
    (8120, 5365, 2320), (4700, -3632, -8051)), 4, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0055 : BasePool := (.node gPool8p33_pool33_part_0053
    gPool8p33_pool33_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0056 : BasePool := (.leaf ⟨((5555, 7540, 3520),
    (140, 4147, -9104), (-8320, 5104, 2197)), 4, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0057 : BasePool := (.leaf ⟨((-9005, -4180, -1240),
    (-3500,
    8627, -3664), (2600, -2864, -9227)), 4, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0058 : BasePool := (.node gPool8p33_pool33_part_0056
    gPool8p33_pool33_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0059 : BasePool := (.node gPool8p33_pool33_part_0055
    gPool8p33_pool33_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0060 : BasePool := (.node gPool8p33_pool33_part_0052
    gPool8p33_pool33_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0061 : BasePool := (.node gPool8p33_pool33_part_0045
    gPool8p33_pool33_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0062 : BasePool := (.node gPool8p33_pool33_part_0030
    gPool8p33_pool33_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0063 : BasePool := (.leaf ⟨((5555, 8320, -140), (3520,
    -2197, 9104), (7540, -5104, -4147)), 4, 5, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0064 : BasePool := (.leaf ⟨((9715, 1856, 1508), (-2080,
    3445, 9160), (1180, -9208, 3731)), 4, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0065 : BasePool := (.node gPool8p33_pool33_part_0063
    gPool8p33_pool33_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0066 : BasePool := (.leaf ⟨((595, -9880, 1460), (9160,
    -43,
    -4024), (3980, 1576, 9043)), 4, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0067 : BasePool := (.leaf ⟨((7445,
    -6560, -1280), (4960, 6707, -5524), (4480, 3476, 8243)), 4, 5, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0068 : BasePool := (.node gPool8p33_pool33_part_0066
    gPool8p33_pool33_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0069 : BasePool := (.node gPool8p33_pool33_part_0065
    gPool8p33_pool33_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0070 : BasePool := (.leaf ⟨((-2605, 9544, 1492), (4280,
    -245, 9040), (8660, 2992, -4019)), 4, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0071 : BasePool := (.leaf ⟨((-7405, -5240, -4220), (1880,
    -7637, 6184), (-6460, 3784, 6637)), 4, 5, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0072 : BasePool := (.node gPool8p33_pool33_part_0070
    gPool8p33_pool33_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0073 : BasePool := (.leaf ⟨((5555, -6572, 5104), (7340,
    979,
    -6728), (3920, 7480, 5365)), 4, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0074 : BasePool := (.leaf ⟨((-2605, -7340, 6280), (-8980,
    -557, -4376), (3560, -6776, -6443)), 4, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0075 : BasePool := (.node gPool8p33_pool33_part_0073
    gPool8p33_pool33_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0076 : BasePool := (.node gPool8p33_pool33_part_0072
    gPool8p33_pool33_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0077 : BasePool := (.node gPool8p33_pool33_part_0069
    gPool8p33_pool33_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0078 : BasePool := (.leaf ⟨((-8005, -5900, -1100),
    (-5380,
    7867, -3044), (2660, -1844, -9467)), 4,
    5, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0079 : BasePool := (.leaf ⟨((5755, -8044, 1508), (7780,
    4805, -4060), (2540, 3508, 9019)), 4, 5, 18,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0080 : BasePool := (.node gPool8p33_pool33_part_0078
    gPool8p33_pool33_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0081 : BasePool := (.leaf ⟨((955, -9820, -1660), (620,
    1723,
    -9836), (9940, 836, 773)), 4, 5, 19,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0082 : BasePool := (.leaf ⟨((3245, 8008, 5044), (-8840,
    4469, -1408), (-3380, -4000, 8525)), 4, 5, 19,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0083 : BasePool := (.node gPool8p33_pool33_part_0081
    gPool8p33_pool33_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0084 : BasePool := (.node gPool8p33_pool33_part_0080
    gPool8p33_pool33_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0085 : BasePool := (.leaf ⟨((1165, -5536, 8252), (-8480,
    -4885, -2080), (5180, -6752,
    -5261)), 4, 5, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0086 : BasePool := (.leaf ⟨((-245, 200, -10000), (7480,
    -6637, -316), (-6640, -7484,
    13)), 4, 5, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0087 : BasePool := (.node gPool8p33_pool33_part_0085
    gPool8p33_pool33_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0088 : BasePool := (.leaf ⟨((6955, -6136, 3752), (5720,
    1555, -8060), (4360, 7748,
    4589)), 4, 5, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0089 : BasePool := (.leaf ⟨((9355, 3080, 1760), (-440,
    5933,
    -8044), (-3520, 7444, 5683)),
    4, 6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0090 : BasePool := (.node gPool8p33_pool33_part_0088
    gPool8p33_pool33_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0091 : BasePool := (.node gPool8p33_pool33_part_0087
    gPool8p33_pool33_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0092 : BasePool := (.node gPool8p33_pool33_part_0084
    gPool8p33_pool33_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0093 : BasePool := (.node gPool8p33_pool33_part_0077
    gPool8p33_pool33_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0094 : BasePool := (.leaf ⟨((6955, 3752, -6136), (4360,
    4589, 7748),
    (5720, -8060, 1555)), 4, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0095 : BasePool := (.leaf ⟨((5075, 8584, -812), (-7880,
    4235, -4480), (-3500,
    2912, 8909)), 4, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0096 : BasePool := (.node gPool8p33_pool33_part_0094
    gPool8p33_pool33_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0097 : BasePool := (.leaf ⟨((5435, 4564, -7052), (7580,
    955,
    6460), (3620,
    -8852, -2939)), 4, 6, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0098 : BasePool := (.leaf ⟨((-4805, -1420, 8660), (-2020,
    9787, 484), (-8540,
    -1516, -4987)), 4, 6, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0099 : BasePool := (.node gPool8p33_pool33_part_0097
    gPool8p33_pool33_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0100 : BasePool := (.node gPool8p33_pool33_part_0096
    gPool8p33_pool33_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0101 : BasePool := (.leaf ⟨((8045, 5320, -2660), (5320,
    -8437,
    -784), (-2660, -784, -9613)), 4, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0102 : BasePool := (.leaf ⟨((8845, 3248, -3364), (3760,
    -661, 9248),
    (2780, -9440, -1805)), 4, 6, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0103 : BasePool := (.node gPool8p33_pool33_part_0101
    gPool8p33_pool33_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0104 : BasePool := (.leaf ⟨((-1555, -5372, 8296), (9860,
    -1421,
    928), (680, 8320, 5515)), 4, 6, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0105 : BasePool := (.leaf ⟨((5365, -7888, -3016), (-7280,
    -2509, -6388),
    (4280, 5620, -7085)), 4, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0106 : BasePool := (.node gPool8p33_pool33_part_0104
    gPool8p33_pool33_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0107 : BasePool := (.node gPool8p33_pool33_part_0103
    gPool8p33_pool33_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0108 : BasePool := (.node gPool8p33_pool33_part_0100
    gPool8p33_pool33_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0109 : BasePool := (.leaf ⟨((-2005, -9800, -200),
    (-7720, 1453, 6196), (-6040, 1396, -7853)), 4, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0110 : BasePool := (.leaf ⟨((-3245, 8180, 4760),
    (5900, 5683, -5744), (-7400, 944, -6667)), 4, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0111 : BasePool := (.node gPool8p33_pool33_part_0109
    gPool8p33_pool33_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0112 : BasePool := (.leaf ⟨((-2605, -6920,
    -6740), (4360, 5387, -7216), (8620, -4816, 1613)), 4, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0113 : BasePool := (.leaf ⟨((-725, -9976, -232),
    (-1880, 365, -9820), (9800, -668, -1901)), 4, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0114 : BasePool := (.node gPool8p33_pool33_part_0112
    gPool8p33_pool33_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0115 : BasePool := (.node gPool8p33_pool33_part_0111
    gPool8p33_pool33_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0116 : BasePool := (.leaf ⟨((6035, 6712,
    -4316), (-7720, 3541, -5288), (-2020, 6520, 7315)), 4, 6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0117 : BasePool := (.leaf ⟨((-3475, -5468,
    7624), (4700, -8051, -3632), (8120, 2320, 5365)), 4, 6, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0118 : BasePool := (.node gPool8p33_pool33_part_0116
    gPool8p33_pool33_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0119 : BasePool := (.leaf ⟨((-4165,
    -7172, 5596), (3980, -6971, -5972), (8180, -260, 5755)), 4, 6, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0120 : BasePool := (.leaf ⟨((3115, -9496,
    -472), (-6920, -2605, 6740), (-6520, -1772, -7379)), 4, 6, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0121 : BasePool := (.node gPool8p33_pool33_part_0119
    gPool8p33_pool33_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0122 : BasePool := (.node gPool8p33_pool33_part_0118
    gPool8p33_pool33_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0123 : BasePool := (.node gPool8p33_pool33_part_0115
    gPool8p33_pool33_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0124 : BasePool := (.node gPool8p33_pool33_part_0108
    gPool8p33_pool33_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0125 : BasePool := (.node gPool8p33_pool33_part_0093
    gPool8p33_pool33_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0126 : BasePool := (.node gPool8p33_pool33_part_0062
    gPool8p33_pool33_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0127 : BasePool := (.leaf ⟨((-4165, 8908, -1844), (-9020,
    -3781, 2108), (1180, 2540, 9605)),
    4, 6, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0128 : BasePool := (.leaf ⟨((1495, 9890, 230), (9430,
    -1495,
    2990), (2990, -230, -9545)), 4, 0, 0,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0129 : BasePool := (.node gPool8p33_pool33_part_0127
    gPool8p33_pool33_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0130 : BasePool := (.leaf ⟨((-2871, -9570, 522), (-2610,
    1305, 9570), (-9222, 2610, -2871)), 0, 2,
    15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0131 : BasePool := (.leaf ⟨((9019, -580, 4292), (1508,
    9715,
    -1856), (-4060, 2320, 8845)), 4, 2, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0132 : BasePool := (.node gPool8p33_pool33_part_0130
    gPool8p33_pool33_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0133 : BasePool := (.node gPool8p33_pool33_part_0129
    gPool8p33_pool33_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0134 : BasePool := (.leaf ⟨((-2059, 9512, -2320), (-5800,
    725, 8120), (7888, 3016, 5365)), 1, 4, 7,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0135 : BasePool := (.leaf ⟨((-8845, -3248, 3364), (4640,
    -6989, 5452), (580, 6380, 7685)), 4, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0136 : BasePool := (.node gPool8p33_pool33_part_0134
    gPool8p33_pool33_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0137 : BasePool := (.leaf ⟨((-2185, -6670, 7130), (7682,
    3335, 5474), (-6026, 6670, 4393)), 1, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0138 : BasePool := (.leaf ⟨((-2059, -9512, 2320), (5800,
    725, 8120), (-7888, 3016, 5365)), 4, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0139 : BasePool := (.node gPool8p33_pool33_part_0137
    gPool8p33_pool33_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0140 : BasePool := (.node gPool8p33_pool33_part_0136
    gPool8p33_pool33_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0141 : BasePool := (.node gPool8p33_pool33_part_0133
    gPool8p33_pool33_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0142 : BasePool := (.leaf ⟨((-3465, -6330, 6930), (-9270,
    3465, -1470), (-1470, -6930, -7065)), 0,
    0, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0143 : BasePool := (.leaf ⟨((4025, 4370, -8050), (-322,
    8855, 4646), (9154, -1610, 3703)), 1, 3, 0,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0144 : BasePool := (.node gPool8p33_pool33_part_0142
    gPool8p33_pool33_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0145 : BasePool := (.leaf ⟨((7337, -1334, 6670), (3910,
    8855, -2530), (-5566, 4462, 7015)), 4, 1, 0,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0146 : BasePool := (.leaf ⟨((9019, 580, -4292), (-1508,
    9715, -1856), (4060, 2320, 8845)), 1, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0147 : BasePool := (.node gPool8p33_pool33_part_0145
    gPool8p33_pool33_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0148 : BasePool := (.node gPool8p33_pool33_part_0144
    gPool8p33_pool33_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0149 : BasePool := (.leaf ⟨((-8855, -1334, 4462), (3910,
    -7337, 5566), (2530, 6670, 7015)), 1, 6,
    0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0150 : BasePool := (.leaf ⟨((5655, -2610, 7830), (3870,
    -7545, -5310), (7290, 6030, -3255)), 0, 0, 10,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0151 : BasePool := (.node gPool8p33_pool33_part_0149
    gPool8p33_pool33_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0152 : BasePool := (.leaf ⟨((4025, -4370, 8050), (322,
    8855,
    4646), (-9154, -1610, 3703)), 4, 2, 0,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0153 : BasePool := (.leaf ⟨((5655, -3510, 7470), (7830,
    5145, -3510), (-2610, 7830, 5655)), 0, 0, 7,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0154 : BasePool := (.node gPool8p33_pool33_part_0152
    gPool8p33_pool33_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0155 : BasePool := (.node gPool8p33_pool33_part_0151
    gPool8p33_pool33_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0156 : BasePool := (.node gPool8p33_pool33_part_0148
    gPool8p33_pool33_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0157 : BasePool := (.node gPool8p33_pool33_part_0141
    gPool8p33_pool33_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0158 : BasePool := (.leaf ⟨((-1235, -4820, 8680), (980,
    8645, 4940), (-9880,
    1460, -595)), 1, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0159 : BasePool := (.leaf ⟨((3475, 200, 9380), (-8120,
    5075,
    2900), (-4700, -8620,
    1925)), 4, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0160 : BasePool := (.node gPool8p33_pool33_part_0158
    gPool8p33_pool33_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0161 : BasePool := (.leaf ⟨((8525, 4000, -3380), (-4880,
    3725, -7900), (-1900,
    8380, 5125)), 4, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0162 : BasePool := (.leaf ⟨((7795, -1180, -6160), (6020,
    4165, 6820), (1760, -9020,
    3955)), 4, 0, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0163 : BasePool := (.node gPool8p33_pool33_part_0161
    gPool8p33_pool33_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0164 : BasePool := (.node gPool8p33_pool33_part_0160
    gPool8p33_pool33_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0165 : BasePool := (.leaf ⟨((6635, -2320, -7120), (4880,
    8555, 1760),
    (5680, -4640, 6805)), 1, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0166 : BasePool := (.leaf ⟨((-4085, 7120, -5720), (4880,
    -3595, -7960),
    (-7720, -6040, -2005)), 1, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0167 : BasePool := (.node gPool8p33_pool33_part_0165
    gPool8p33_pool33_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0168 : BasePool := (.leaf ⟨((5485, -3080, 7780), (8120,
    4205,
    -4060), (-2020, 8540, 4805)), 1, 0, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0169 : BasePool := (.leaf ⟨((-4085, -7120, 5720), (-4880,
    -3595,
    -7960), (7720, -6040, -2005)), 4, 0, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0170 : BasePool := (.node gPool8p33_pool33_part_0168
    gPool8p33_pool33_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0171 : BasePool := (.node gPool8p33_pool33_part_0167
    gPool8p33_pool33_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0172 : BasePool := (.node gPool8p33_pool33_part_0164
    gPool8p33_pool33_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0173 : BasePool := (.leaf ⟨((5845, 7880,
    -1960), (-6520, 3115, -6920), (-4840, 5320, 6955)), 4, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0174 : BasePool := (.leaf ⟨((3245, 280, 9460),
    (6520, -7315, -2020), (6860, 6820, -2555)), 4, 0, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0175 : BasePool := (.node gPool8p33_pool33_part_0173
    gPool8p33_pool33_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0176 : BasePool := (.leaf ⟨((5895, -7710,
    -2430), (-7470, -6345, 2010), (-3090, 630, -9495)), 0, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0177 : BasePool := (.leaf ⟨((-4805, -8540,
    2020), (-4060, 4205, 8120), (-7780, 3080, -5485)), 1, 0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0178 : BasePool := (.node gPool8p33_pool33_part_0176
    gPool8p33_pool33_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0179 : BasePool := (.node gPool8p33_pool33_part_0175
    gPool8p33_pool33_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0180 : BasePool := (.leaf ⟨((-1555, -9220, 3560), (2180,
    -3835, -8980), (9640, -620, 2605)), 1, 0, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0181 : BasePool := (.leaf ⟨((7795, 1180, 6160), (-6020,
    4165, 6820), (-1760, -9020, 3955)), 1, 0, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0182 : BasePool := (.node gPool8p33_pool33_part_0180
    gPool8p33_pool33_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0183 : BasePool := (.leaf ⟨((2555, -8780, 4060), (9580,
    1715, -2320), (1340, 4480, 8845)), 4, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0184 : BasePool := (.leaf ⟨((8315, -2780, -4820), (-5380,
    -1805, -8240), (1420, 9440, -2995)), 4, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0185 : BasePool := (.node gPool8p33_pool33_part_0183
    gPool8p33_pool33_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0186 : BasePool := (.node gPool8p33_pool33_part_0182
    gPool8p33_pool33_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0187 : BasePool := (.node gPool8p33_pool33_part_0179
    gPool8p33_pool33_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0188 : BasePool := (.node gPool8p33_pool33_part_0172
    gPool8p33_pool33_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0189 : BasePool := (.node gPool8p33_pool33_part_0157
    gPool8p33_pool33_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0190 : BasePool := (.leaf ⟨((2555, 9580, -1340), (-8780,
    1715, -4480), (-4060, 2320,
    8845)), 4, 0, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0191 : BasePool := (.leaf ⟨((-205, -6860, -7280), (-9940,
    955, -620), (1120, 7220, -6835)),
    4, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0192 : BasePool := (.node gPool8p33_pool33_part_0190
    gPool8p33_pool33_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0193 : BasePool := (.leaf ⟨((4525, -3700, 8120), (2380,
    9275, 2900), (-8600, 620, 5075)), 4,
    0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0194 : BasePool := (.leaf ⟨((-4205, 3080, 8540), (-8120,
    -5485, -2020), (4060, -7780, 4805)), 4, 0, 9,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0195 : BasePool := (.node gPool8p33_pool33_part_0193
    gPool8p33_pool33_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0196 : BasePool := (.node gPool8p33_pool33_part_0192
    gPool8p33_pool33_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0197 : BasePool := (.leaf ⟨((-6087, 7434, -2790), (-6030,
    -6615, -4470), (-5166, -1038,
    8505)), 0, 1, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0198 : BasePool := (.leaf ⟨((-1593, -2874, 9450), (-7710,
    6345, 630), (-6174, -7182,
    -3225)), 0, 1, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0199 : BasePool := (.node gPool8p33_pool33_part_0197
    gPool8p33_pool33_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0200 : BasePool := (.leaf ⟨((-3255, 4410, -8370), (-7074,
    4743, 5250), (6282,
    7626, 1575)), 0, 1, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0201 : BasePool := (.leaf ⟨((5751, 6390, 5118), (2430,
    -7305, 6390), (7818, -2430,
    -5751)), 0, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0202 : BasePool := (.node gPool8p33_pool33_part_0200
    gPool8p33_pool33_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0203 : BasePool := (.node gPool8p33_pool33_part_0199
    gPool8p33_pool33_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0204 : BasePool := (.node gPool8p33_pool33_part_0196
    gPool8p33_pool33_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0205 : BasePool := (.leaf ⟨((-7767, -4710, 4194), (-6306,
    5895,
    -5058), (-90, -6570, -7545)), 0, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0206 : BasePool := (.leaf ⟨((5751, -6390, -5118), (-2430,
    -7305,
    6390), (-7818, -2430, -5751)), 0, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0207 : BasePool := (.node gPool8p33_pool33_part_0205
    gPool8p33_pool33_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0208 : BasePool := (.leaf ⟨((-1593, 2874, -9450), (7710,
    6345, 630), (6174, -7182, -3225)), 0, 4, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0209 : BasePool := (.leaf ⟨((-6345, -2010, 7470), (-5790,
    7641,
    -2862), (-5130, -6138, -6009)), 0, 5, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0210 : BasePool := (.node gPool8p33_pool33_part_0208
    gPool8p33_pool33_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0211 : BasePool := (.node gPool8p33_pool33_part_0207
    gPool8p33_pool33_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0212 : BasePool := (.leaf ⟨((-5655, -6786, -4698),
    (3510, 3177, -8814), (7470, -6630, 585)), 0, 5, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0213 : BasePool := (.leaf ⟨((-2745, -8910, 3630), (4950,
    1929, 8478), (-8250, 4122, 3879)), 0, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0214 : BasePool := (.node gPool8p33_pool33_part_0212
    gPool8p33_pool33_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0215 : BasePool := (.leaf ⟨((-3465, 6330, -6930), (9270,
    3465, -1470), (1470, -6930, -7065)), 0, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0216 : BasePool := (.leaf ⟨((5485, 7780, -3080), (-2020,
    4805,
    8540), (8120, -4060, 4205)), 1, 0, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0217 : BasePool := (.node gPool8p33_pool33_part_0215
    gPool8p33_pool33_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0218 : BasePool := (.node gPool8p33_pool33_part_0214
    gPool8p33_pool33_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0219 : BasePool := (.node gPool8p33_pool33_part_0211
    gPool8p33_pool33_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0220 : BasePool := (.node gPool8p33_pool33_part_0204
    gPool8p33_pool33_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0221 : BasePool := (.leaf ⟨((755,
    9860, 1520), (-1060, 1595, -9820), (-9920, 580, 1165)), 1, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0222 : BasePool := (.leaf ⟨((-8075, 1880,
    5600), (5800, 725, 8120), (1120, 9800, -1675)), 4, 0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0223 : BasePool := (.node gPool8p33_pool33_part_0221
    gPool8p33_pool33_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0224 : BasePool := (.leaf ⟨((-2125, -8000,
    5620), (7120, 2675, 6500), (-6700, 5380, 5125)), 4, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0225 : BasePool := (.leaf ⟨((-1925, -8620, 4700),
    (-2900, 5075, 8120), (-9380, 200, -3475)), 4, 0, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0226 : BasePool := (.node gPool8p33_pool33_part_0224
    gPool8p33_pool33_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0227 : BasePool := (.node gPool8p33_pool33_part_0223
    gPool8p33_pool33_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0228 : BasePool := (.leaf ⟨((-6035,
    -7480, 2780), (7720, -6355, -340), (2020, 1940, 9605)), 4, 0, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0229 : BasePool := (.leaf ⟨((5607, -8274,
    -450), (8250, 5625, -630), (774, -18, 9975)), 0, 1, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0230 : BasePool := (.node gPool8p33_pool33_part_0228
    gPool8p33_pool33_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0231 : BasePool := (.leaf ⟨((7767, 6306, 90),
    (4710, -5895, 6570), (4194, -5058, -7545)), 0, 1, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0232 : BasePool := (.leaf ⟨((-2313, -2334, 9450),
    (-8250, 5625, -630), (-5166, -7938, -3225)), 0, 1, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0233 : BasePool := (.node gPool8p33_pool33_part_0231
    gPool8p33_pool33_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0234 : BasePool := (.node gPool8p33_pool33_part_0230
    gPool8p33_pool33_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0235 : BasePool := (.node gPool8p33_pool33_part_0227
    gPool8p33_pool33_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0236 : BasePool := (.leaf ⟨((5655, -2610, 7830), (-1674,
    -9657, -2010), (8082, -174, -5895)), 0, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0237 : BasePool := (.leaf ⟨((5895, -3090, 7470), (7626,
    5193, -3870), (-2682, 7974, 5415)), 0, 1, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0238 : BasePool := (.node gPool8p33_pool33_part_0236
    gPool8p33_pool33_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0239 : BasePool := (.leaf ⟨((4311, 4698, -7710), (8802,
    -4089, 2430), (-2010, -7830, -5895)), 0, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0240 : BasePool := (.leaf ⟨((-855, 9810, 1770), (-7974,
    393,
    -6030), (-5982, -1926, 7785)), 0, 1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0241 : BasePool := (.node gPool8p33_pool33_part_0239
    gPool8p33_pool33_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0242 : BasePool := (.node gPool8p33_pool33_part_0238
    gPool8p33_pool33_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0243 : BasePool := (.leaf ⟨((-153, -6654, -7470), (-1770,
    -7335, 6570), (-9846, 1422, -1065)), 0,
    1, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0244 : BasePool := (.leaf ⟨((4455, -2010, 8730), (-8814,
    -2727, 3870), (1602, -9414, -2985)), 0, 1,
    22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0245 : BasePool := (.node gPool8p33_pool33_part_0243
    gPool8p33_pool33_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0246 : BasePool := (.leaf ⟨((-855, 3510, 9330), (-4446,
    8247, -3510), (-8922, -4446, 855)), 0,
    1, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0247 : BasePool := (.leaf ⟨((-1305, 4710, -8730), (-174,
    8793, 4770), (9918, 774, -1065)), 0, 1, 24,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0248 : BasePool := (.node gPool8p33_pool33_part_0246
    gPool8p33_pool33_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0249 : BasePool := (.node gPool8p33_pool33_part_0245
    gPool8p33_pool33_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0250 : BasePool := (.node gPool8p33_pool33_part_0242
    gPool8p33_pool33_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0251 : BasePool := (.node gPool8p33_pool33_part_0235
    gPool8p33_pool33_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0252 : BasePool := (.node gPool8p33_pool33_part_0220
    gPool8p33_pool33_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0253 : BasePool := (.node gPool8p33_pool33_part_0189
    gPool8p33_pool33_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0254 : BasePool := (.node gPool8p33_pool33_part_0126
    gPool8p33_pool33_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0255 : BasePool := (.leaf ⟨((-8775, 3630, -3150),
    (42, 6615, 7506), (4806, 6570, -5817)), 0, 2, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0256 : BasePool := (.leaf ⟨((-3255, -8370, 4410), (6282,
    1575, 7626), (-7074, 5250, 4743)), 0, 2, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0257 : BasePool := (.node gPool8p33_pool33_part_0255
    gPool8p33_pool33_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0258 : BasePool := (.leaf ⟨((5895, 7470, -3090), (-2682,
    5415, 7974), (7626, -3870, 5193)), 0, 2, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0259 : BasePool := (.leaf ⟨((5481, 7830, 2958), (-8370,
    5145,
    1890), (-42, -3510, 9369)), 0, 2, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0260 : BasePool := (.node gPool8p33_pool33_part_0258
    gPool8p33_pool33_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0261 : BasePool := (.node gPool8p33_pool33_part_0257
    gPool8p33_pool33_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0262 : BasePool := (.leaf ⟨((4953, 7470, -4446),
    (7146, -585, 6978), (4950, -6630, -5625)), 0, 2, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0263 : BasePool := (.leaf ⟨((-6873, 2610, -6786),
    (6714, -1305, -7302), (-2790, -9570, -855)), 0, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0264 : BasePool := (.node gPool8p33_pool33_part_0262
    gPool8p33_pool33_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0265 : BasePool := (.leaf ⟨((297, -5790, 8154),
    (-9654, -2295, -1278), (2610, -7830, -5655)), 0, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0266 : BasePool := (.leaf ⟨((-5145, -7830, 3510),
    (4158, 1305, 9006), (-7506, 6090, 2583)), 0, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0267 : BasePool := (.node gPool8p33_pool33_part_0265
    gPool8p33_pool33_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0268 : BasePool := (.node gPool8p33_pool33_part_0264
    gPool8p33_pool33_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0269 : BasePool := (.node gPool8p33_pool33_part_0261
    gPool8p33_pool33_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0270 : BasePool := (.leaf ⟨((-8775, -3630, 3150), (-42,
    6615, 7506), (-4806, 6570, -5817)), 0, 3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0271 : BasePool := (.leaf ⟨((-297, 7290, 6846), (8946,
    3255,
    -3078), (-4470, 6030, -6615)), 0, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0272 : BasePool := (.node gPool8p33_pool33_part_0270
    gPool8p33_pool33_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0273 : BasePool := (.leaf ⟨((2745, 3630, -8910), (2442,
    -9225, -3006), (-9306, -1350, -3417)), 0, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0274 : BasePool := (.leaf ⟨((8775, -3870, 2850), (-342,
    5415, 8406), (-4794, -7470, 4617)), 0, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0275 : BasePool := (.node gPool8p33_pool33_part_0273
    gPool8p33_pool33_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0276 : BasePool := (.node gPool8p33_pool33_part_0272
    gPool8p33_pool33_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0277 : BasePool := (.leaf ⟨((-4281, 2610, 8658), (-8730,
    1305, -4710), (-2358, -9570, 1719)), 0, 3, 13,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0278 : BasePool := (.leaf ⟨((3255, 9270, -1890), (-9342,
    3465, 906), (1494, 1470, 9783)), 0, 3, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0279 : BasePool := (.node gPool8p33_pool33_part_0277
    gPool8p33_pool33_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0280 : BasePool := (.leaf ⟨((-2313, 2334, -9450), (8250,
    5625, -630), (5166, -7938, -3225)), 0, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0281 : BasePool := (.leaf ⟨((-441, 3738, 9270), (-9138,
    3609, -1890), (-4050, -8550, 3255)), 0, 4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0282 : BasePool := (.node gPool8p33_pool33_part_0280
    gPool8p33_pool33_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0283 : BasePool := (.node gPool8p33_pool33_part_0279
    gPool8p33_pool33_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0284 : BasePool := (.node gPool8p33_pool33_part_0276
    gPool8p33_pool33_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0285 : BasePool := (.node gPool8p33_pool33_part_0269
    gPool8p33_pool33_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0286 : BasePool := (.leaf ⟨((4311, -4698, 7710), (-8802,
    -4089, 2430), (2010, -7830,
    -5895)), 0, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0287 : BasePool := (.leaf ⟨((-1305, -4710, 8730), (174,
    8793, 4770), (-9918, 774, -1065)),
    0, 4, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0288 : BasePool := (.node gPool8p33_pool33_part_0286
    gPool8p33_pool33_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0289 : BasePool := (.leaf ⟨((-855, -3510, -9330), (4446,
    8247, -3510), (8922, -4446,
    855)), 0, 4, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0290 : BasePool := (.leaf ⟨((-585, 8814, -4698), (-6630,
    3177, 6786), (7470, 3510, 5655)),
    0, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0291 : BasePool := (.node gPool8p33_pool33_part_0289
    gPool8p33_pool33_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0292 : BasePool := (.node gPool8p33_pool33_part_0288
    gPool8p33_pool33_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0293 : BasePool := (.leaf ⟨((6345, 4770, -6090), (630,
    -8169, -5742), (-7710, 3258,
    -5481)), 0, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0294 : BasePool := (.leaf ⟨((-2295, 3366, 9138), (-8910,
    3063, -3366), (-3930, -8910,
    2295)), 0, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0295 : BasePool := (.node gPool8p33_pool33_part_0293
    gPool8p33_pool33_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0296 : BasePool := (.leaf ⟨((-4455, 930, -8910), (-2010,
    -9801, -18), (-8730,
    1782, 4551)), 0, 5, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0297 : BasePool := (.leaf ⟨((-2985, 1602, -9414), (8730,
    4455, -2010), (3870, -8814,
    -2727)), 0, 5, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0298 : BasePool := (.node gPool8p33_pool33_part_0296
    gPool8p33_pool33_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0299 : BasePool := (.node gPool8p33_pool33_part_0295
    gPool8p33_pool33_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0300 : BasePool := (.node gPool8p33_pool33_part_0292
    gPool8p33_pool33_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0301 : BasePool := (.leaf ⟨((-5895, 7626, 2682), (-3090,
    -5193,
    7974), (7470, 3870, 5415)), 0, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0302 : BasePool := (.leaf ⟨((-5655, 6786, -4698), (-3510,
    3177, 8814),
    (7470, 6630, 585)), 0, 6, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0303 : BasePool := (.node gPool8p33_pool33_part_0301
    gPool8p33_pool33_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0304 : BasePool := (.leaf ⟨((-1575, 822, -9846), (-9870,
    -585, 1530),
    (-450, 9954, 903)), 0, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0305 : BasePool := (.leaf ⟨((585, 9954, -822), (1530,
    -903,
    -9846), (-9870, 450,
    -1575)), 0, 6, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0306 : BasePool := (.node gPool8p33_pool33_part_0304
    gPool8p33_pool33_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0307 : BasePool := (.node gPool8p33_pool33_part_0303
    gPool8p33_pool33_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0308 : BasePool := (.leaf ⟨((-1065, -4122, -9054), (7470,
    -6345, 2010),
    (-6570, -6546, 3753)), 0, 6, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0309 : BasePool := (.leaf ⟨((-4455, 4602, -7686), (-3630,
    -8775, -3150),
    (-8190, 1386, 5577)), 0, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0310 : BasePool := (.node gPool8p33_pool33_part_0308
    gPool8p33_pool33_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0311 : BasePool := (.leaf ⟨((-1331, -9908, 400), (1460,
    -595, -9880),
    (9808, -1256, 1525)), 1, 1, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0312 : BasePool := (.leaf ⟨((-8525, 4000, -3380), (4448,
    8939, -640), (2764,
    -2048, -9395)), 1, 1, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0313 : BasePool := (.node gPool8p33_pool33_part_0311
    gPool8p33_pool33_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0314 : BasePool := (.node gPool8p33_pool33_part_0310
    gPool8p33_pool33_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0315 : BasePool := (.node gPool8p33_pool33_part_0307
    gPool8p33_pool33_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0316 : BasePool := (.node gPool8p33_pool33_part_0300
    gPool8p33_pool33_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0317 : BasePool := (.node gPool8p33_pool33_part_0285
    gPool8p33_pool33_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0318 : BasePool := (.leaf ⟨((5741, -6712,
    4700), (-5800, 725, 8120), (-5788, -7384, -3475)), 1, 1, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0319 : BasePool := (.leaf ⟨((-1907, -176, 9820),
    (-8624, -4757, -1760), (4700, -8800, 755)), 1, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0320 : BasePool := (.node gPool8p33_pool33_part_0318
    gPool8p33_pool33_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0321 : BasePool := (.leaf ⟨((-3083, -8744,
    3760), (7256, -4717, -5020), (6160, 1180, 7795)), 1, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0322 : BasePool := (.leaf ⟨((5075, -5800, 6380),
    (8488, 2059, -4880), (1516, 7888, 5965)), 1, 1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0323 : BasePool := (.node gPool8p33_pool33_part_0321
    gPool8p33_pool33_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0324 : BasePool := (.node gPool8p33_pool33_part_0320
    gPool8p33_pool33_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0325 : BasePool := (.leaf ⟨((3973, 8764,
    2740), (9164, -3973, -580), (580, 2740, -9605)), 1, 1, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0326 : BasePool := (.leaf ⟨((-9355, 1760, 3080),
    (-1408, 6131, -7780), (-3256, -7708, -5485)), 1, 1, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0327 : BasePool := (.node gPool8p33_pool33_part_0325
    gPool8p33_pool33_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0328 : BasePool := (.leaf ⟨((1925, 2900,
    9380), (-8932, -3451, 2900), (4076, -8932, 1925)), 1, 1, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0329 : BasePool := (.leaf ⟨((4019, 8492, 3440),
    (-4820, -1235, 8680), (7792, -5144, 3595)), 1, 1, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0330 : BasePool := (.node gPool8p33_pool33_part_0328
    gPool8p33_pool33_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0331 : BasePool := (.node gPool8p33_pool33_part_0327
    gPool8p33_pool33_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0332 : BasePool := (.node gPool8p33_pool33_part_0324
    gPool8p33_pool33_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0333 : BasePool := (.leaf ⟨((-3667, -6520, 6644), (-3160,
    -5845, -7480), (8756, -4840, 83)), 1, 2, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0334 : BasePool := (.leaf ⟨((1211, -5380, 8348), (-9748,
    965, 2036), (-1900, -8380, -5125)), 1, 2, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0335 : BasePool := (.node gPool8p33_pool33_part_0333
    gPool8p33_pool33_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0336 : BasePool := (.leaf ⟨((6355, 7720, 340), (2936,
    -2005,
    -9352), (-7148, 6040, -3539)), 1, 2, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0337 : BasePool := (.leaf ⟨((3629, -7720, 5228), (-9128,
    -4085, 304), (1900, -4880, -8525)), 1, 3, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0338 : BasePool := (.node gPool8p33_pool33_part_0336
    gPool8p33_pool33_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0339 : BasePool := (.node gPool8p33_pool33_part_0335
    gPool8p33_pool33_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0340 : BasePool := (.leaf ⟨((3629, 5228, -7720), (1900,
    -8525, -4880), (-9128, 304, -4085)), 1, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0341 : BasePool := (.leaf ⟨((-3323, 4564, 8260), (9436,
    1477, 2980), (140, 8780, -4795)), 1, 4, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0342 : BasePool := (.node gPool8p33_pool33_part_0340
    gPool8p33_pool33_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0343 : BasePool := (.leaf ⟨((-6931, -7192, -580), (1240,
    -395, -9920), (7108, -6944, 1165)), 1, 4, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0344 : BasePool := (.leaf ⟨((-9019, 4292, -580), (3980,
    7685, -5020), (-1708, -4756, -8635)), 1, 4, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0345 : BasePool := (.node gPool8p33_pool33_part_0343
    gPool8p33_pool33_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0346 : BasePool := (.node gPool8p33_pool33_part_0342
    gPool8p33_pool33_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0347 : BasePool := (.node gPool8p33_pool33_part_0339
    gPool8p33_pool33_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0348 : BasePool := (.node gPool8p33_pool33_part_0332
    gPool8p33_pool33_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0349 : BasePool := (.leaf ⟨((-685, 8180, 5720), (7052,
    -3661, 6080), (7064, 4448, -5515)),
    1, 4, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0350 : BasePool := (.leaf ⟨((5125, 7900, -3380), (6548,
    -6139, -4420), (-5564, 52, -8315)), 1, 4,
    24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0351 : BasePool := (.node gPool8p33_pool33_part_0349
    gPool8p33_pool33_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0352 : BasePool := (.leaf ⟨((7795, 5872, -2204), (-6160,
    7829, -928), (1180, 2080, 9715)), 1, 5,
    1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0353 : BasePool := (.leaf ⟨((4235, 392, 9056), (-7880,
    -4781, 3892), (4480, -8780, -1715)), 1, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0354 : BasePool := (.node gPool8p33_pool33_part_0352
    gPool8p33_pool33_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0355 : BasePool := (.node gPool8p33_pool33_part_0351
    gPool8p33_pool33_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0356 : BasePool := (.leaf ⟨((3595, -3440, 8680), (-7120,
    -7027, 164), (6040, -6236, -4973)), 1, 5,
    1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0357 : BasePool := (.leaf ⟨((-595, 1256, 9908), (-9880,
    -1525, -400), (1460, -9808, 1331)), 1, 5, 17,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0358 : BasePool := (.node gPool8p33_pool33_part_0356
    gPool8p33_pool33_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0359 : BasePool := (.leaf ⟨((365, 668, -9976), (-9820,
    1901,
    -232), (1880, 9800, 725)), 1, 5, 18,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0360 : BasePool := (.leaf ⟨((5075, 812, -8584), (7700,
    -4909, 4088), (-3880, -8680, -3115)), 1, 5, 19,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0361 : BasePool := (.node gPool8p33_pool33_part_0359
    gPool8p33_pool33_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0362 : BasePool := (.node gPool8p33_pool33_part_0358
    gPool8p33_pool33_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0363 : BasePool := (.node gPool8p33_pool33_part_0355
    gPool8p33_pool33_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0364 : BasePool := (.leaf ⟨((-2555, -6860, 6820), (-4060,
    7163, 5684), (-8780,
    -1316, -4613)), 1, 5, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0365 : BasePool := (.leaf ⟨((-2005, 9800, 200), (7720,
    1453,
    6196), (6040, 1396,
    -7853)), 1, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0366 : BasePool := (.node gPool8p33_pool33_part_0364
    gPool8p33_pool33_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0367 : BasePool := (.leaf ⟨((-5485, -7132, 4376), (2020,
    3949, 8968), (-8120, 5800,
    -725)), 1, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0368 : BasePool := (.leaf ⟨((-1555, 8060, 5720), (8060,
    -2317, 5456), (5720, 5456, -6133)),
    1, 6, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0369 : BasePool := (.node gPool8p33_pool33_part_0367
    gPool8p33_pool33_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0370 : BasePool := (.node gPool8p33_pool33_part_0366
    gPool8p33_pool33_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0371 : BasePool := (.leaf ⟨((6355, 7480, -1940), (-4360,
    1397, -8896), (-6380,
    6496, 4147)), 1, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0372 : BasePool := (.leaf ⟨((6035, -6712, 4316), (7720,
    3541, -5288), (2020, 6520,
    7315)), 1, 6, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0373 : BasePool := (.node gPool8p33_pool33_part_0371
    gPool8p33_pool33_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0374 : BasePool := (.leaf ⟨((-8645, 4940, 980), (4732,
    7301,
    4940), (1724, 4732,
    -8645)), 4, 1, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0375 : BasePool := (.leaf ⟨((-8243, 3476, -4480), (5524,
    6707, -4960), (1280, -6560,
    -7445)), 4, 1, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0376 : BasePool := (.node gPool8p33_pool33_part_0374
    gPool8p33_pool33_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0377 : BasePool := (.node gPool8p33_pool33_part_0373
    gPool8p33_pool33_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0378 : BasePool := (.node gPool8p33_pool33_part_0370
    gPool8p33_pool33_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0379 : BasePool := (.node gPool8p33_pool33_part_0363
    gPool8p33_pool33_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0380 : BasePool := (.node gPool8p33_pool33_part_0348
    gPool8p33_pool33_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0381 : BasePool := (.node gPool8p33_pool33_part_0317
    gPool8p33_pool33_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0382 : BasePool := (.leaf ⟨((1939, -9448,
    2660), (-7880, -3115, -5320), (5852, -1064, -8045)), 4, 1, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0383 : BasePool := (.leaf ⟨((-1069, -9800,
    1708), (-392, -1675, -9856), (9940, -1120, -205)), 4, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0384 : BasePool := (.node gPool8p33_pool33_part_0382
    gPool8p33_pool33_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0385 : BasePool := (.leaf ⟨((6355,
    -7480, 1940), (-4904, -5845, -6472), (5972, 3160, -7379)), 4, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0386 : BasePool := (.leaf ⟨((-3115,
    -7880, 5320), (1624, 5075, 8468), (-9368, 3500, -301)), 4, 3, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0387 : BasePool := (.node gPool8p33_pool33_part_0385
    gPool8p33_pool33_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0388 : BasePool := (.node gPool8p33_pool33_part_0384
    gPool8p33_pool33_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0389 : BasePool := (.leaf ⟨((6101, 7480, 2632), (-7832,
    5165, 3476), (1240, -4180, 9005)), 4, 3, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0390 : BasePool := (.leaf ⟨((-3725, 4880, -7900), (9104,
    3595, -2072), (1828, -7960, -5779)), 4, 3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0391 : BasePool := (.node gPool8p33_pool33_part_0389
    gPool8p33_pool33_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0392 : BasePool := (.leaf ⟨((-563, 4880, -8716), (2320,
    8555, 4640), (9716, -1760, -1613)), 4, 3, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0393 : BasePool := (.leaf ⟨((-2797, -9404, 1960), (6404,
    -3347, -6920), (7160, -680, 6955)), 4, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0394 : BasePool := (.node gPool8p33_pool33_part_0392
    gPool8p33_pool33_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0395 : BasePool := (.node gPool8p33_pool33_part_0391
    gPool8p33_pool33_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0396 : BasePool := (.node gPool8p33_pool33_part_0388
    gPool8p33_pool33_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0397 : BasePool := (.leaf ⟨((2605, -1240, -9580), (9512,
    2059, 2320), (1684, -9712, 1715)), 4, 4,
    1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0398 : BasePool := (.leaf ⟨((-3373, -5036, 7960), (-1364,
    8627, 4880), (-9320, 560, -3595)), 4, 4, 2,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0399 : BasePool := (.node gPool8p33_pool33_part_0397
    gPool8p33_pool33_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0400 : BasePool := (.leaf ⟨((-2165, -8680, -4480), (8792,
    -3731, 2980), (-4256, -3292, 8435)), 4, 4,
    2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0401 : BasePool := (.leaf ⟨((-5771, 6728, 4640), (5240,
    7405, -4220), (-6272, -4, -7795)), 4, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0402 : BasePool := (.node gPool8p33_pool33_part_0400
    gPool8p33_pool33_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0403 : BasePool := (.node gPool8p33_pool33_part_0399
    gPool8p33_pool33_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0404 : BasePool := (.leaf ⟨((571, -1828, -9820), (-9580,
    -2885, -20), (-2828, 9404, -1915)), 4, 4,
    7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0405 : BasePool := (.leaf ⟨((-1613, -8716, 4640), (-9716,
    563, -2320), (1760, -4880, -8555)), 4, 4, 8,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0406 : BasePool := (.node gPool8p33_pool33_part_0404
    gPool8p33_pool33_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0407 : BasePool := (.leaf ⟨((-1907, 176, -9820), (8624,
    -4757, -1760), (-4700, -8800, 755)), 4, 4,
    10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0408 : BasePool := (.leaf ⟨((5261, -2048, 8260), (3520,
    9365, 80), (-7748, 2864, 5645)), 4, 4, 11,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0409 : BasePool := (.node gPool8p33_pool33_part_0407
    gPool8p33_pool33_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0410 : BasePool := (.node gPool8p33_pool33_part_0406
    gPool8p33_pool33_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0411 : BasePool := (.node gPool8p33_pool33_part_0403
    gPool8p33_pool33_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0412 : BasePool := (.node gPool8p33_pool33_part_0396
    gPool8p33_pool33_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0413 : BasePool := (.leaf ⟨((1925, -2900, -9380), (8932,
    -3451, 2900),
    (-4076, -8932, 1925)), 4, 4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0414 : BasePool := (.leaf ⟨((2555, -1340, 9580), (-4588,
    -8891, -20), (8516,
    -4388, -2885)), 4, 4, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0415 : BasePool := (.node gPool8p33_pool33_part_0413
    gPool8p33_pool33_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0416 : BasePool := (.leaf ⟨((-3781, -8492, 3700), (9220,
    -3835, 620),
    (892, 3644, 9275)), 4, 4, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0417 : BasePool := (.leaf ⟨((-6395, 2660, 7220), (7372,
    -571, 6740), (2204,
    9628, -1595)), 4, 4, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0418 : BasePool := (.node gPool8p33_pool33_part_0416
    gPool8p33_pool33_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0419 : BasePool := (.node gPool8p33_pool33_part_0415
    gPool8p33_pool33_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0420 : BasePool := (.leaf ⟨((-1595, -9724, -1732), (6380,
    325,
    -7700), (7540, -2332, 6149)), 4, 5, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0421 : BasePool := (.leaf ⟨((-1595, -7540, 6380), (-9820,
    517,
    -1844), (1060, -6556, -7483)), 4, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0422 : BasePool := (.node gPool8p33_pool33_part_0420
    gPool8p33_pool33_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0423 : BasePool := (.leaf ⟨((-9275, 2588, -2716), (2900,
    9541, -812), (2380, -1540, -9595)), 4, 5, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0424 : BasePool := (.leaf ⟨((365, -668, 9976), (9820,
    1901,
    -232), (-1880, 9800, 725)), 4, 5, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0425 : BasePool := (.node gPool8p33_pool33_part_0423
    gPool8p33_pool33_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0426 : BasePool := (.node gPool8p33_pool33_part_0422
    gPool8p33_pool33_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0427 : BasePool := (.node gPool8p33_pool33_part_0419
    gPool8p33_pool33_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0428 : BasePool := (.leaf ⟨((-6955, -7064,
    -1352), (-6920, 7085, -1420), (1960, -52, -9811)), 4, 5, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0429 : BasePool := (.leaf ⟨((-755, -8800, 4700),
    (-9920, 1163, 584), (-1060, -4616, -8813)), 4, 5, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0430 : BasePool := (.node gPool8p33_pool33_part_0428
    gPool8p33_pool33_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0431 : BasePool := (.leaf ⟨((-2285, 9176,
    -3268), (-8680, -395, 4960), (4420, 3968, 8051)), 4, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0432 : BasePool := (.leaf ⟨((6355, -7480, 1940),
    (4360, 1397, -8896), (6380, 6496, 4147)), 4, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0433 : BasePool := (.node gPool8p33_pool33_part_0431
    gPool8p33_pool33_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0434 : BasePool := (.node gPool8p33_pool33_part_0430
    gPool8p33_pool33_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0435 : BasePool := (.leaf ⟨((-2605, 4756,
    -8408), (8620, 5075, 200), (4360, -7192, -5419)), 4, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0436 : BasePool := (.leaf ⟨((-3595, 7960, -4880),
    (-9320, -3373, 1364), (-560, 5036, 8627)), 4, 6, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0437 : BasePool := (.node gPool8p33_pool33_part_0435
    gPool8p33_pool33_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0438 : BasePool := (.leaf ⟨((4205, 8120,
    -4060), (1624, -5075, -8468), (-8932, 2900, -3451)), 1, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0439 : BasePool := (.leaf ⟨((9605, -2740,
    -580), (-2540, -9395, 2320), (-1180, -2080, -9715)), 1, 0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0440 : BasePool := (.node gPool8p33_pool33_part_0438
    gPool8p33_pool33_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0441 : BasePool := (.node gPool8p33_pool33_part_0437
    gPool8p33_pool33_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0442 : BasePool := (.node gPool8p33_pool33_part_0434
    gPool8p33_pool33_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0443 : BasePool := (.node gPool8p33_pool33_part_0427
    gPool8p33_pool33_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0444 : BasePool := (.node gPool8p33_pool33_part_0412
    gPool8p33_pool33_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0445 : BasePool := (.leaf ⟨((7405, -5380, 4040), (4220,
    -965, -9020), (5240, 8380, 1555)), 4, 0,
    22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0446 : BasePool := (.leaf ⟨((-2555, -6860, 6820), (-9460,
    3245, -280), (-2020, -6520, -7315)), 1, 0, 24,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0447 : BasePool := (.node gPool8p33_pool33_part_0445
    gPool8p33_pool33_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0448 : BasePool := (.leaf ⟨((-4455, 930, 8910), (-7818,
    4455, -4374), (-4374, -8910, -1257)), 0, 2,
    1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0449 : BasePool := (.leaf ⟨((-7335, -4470, -5130), (5358,
    855, -8406), (4194, -8910, 1767)), 0, 2, 16,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0450 : BasePool := (.node gPool8p33_pool33_part_0448
    gPool8p33_pool33_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0451 : BasePool := (.node gPool8p33_pool33_part_0447
    gPool8p33_pool33_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0452 : BasePool := (.leaf ⟨((-279, 9222, -3870), (6222,
    -2871, -7290), (-7830, -2610,
    -5655)), 0, 4, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0453 : BasePool := (.leaf ⟨((-2313, 2334, 9450), (8250,
    5625, 630), (-5166, 7938, -3225)),
    0, 4, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0454 : BasePool := (.node gPool8p33_pool33_part_0452
    gPool8p33_pool33_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0455 : BasePool := (.leaf ⟨((855, 9570, 2790), (4470,
    -2871,
    8478), (8910, 522, -4521)),
    0, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0456 : BasePool := (.leaf ⟨((5895, -5058, -6306), (6570,
    7545, 90), (4710, -4194, 7767)), 0, 6, 17,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0457 : BasePool := (.node gPool8p33_pool33_part_0455
    gPool8p33_pool33_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0458 : BasePool := (.node gPool8p33_pool33_part_0454
    gPool8p33_pool33_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0459 : BasePool := (.node gPool8p33_pool33_part_0451
    gPool8p33_pool33_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0460 : BasePool := (.leaf ⟨((-2295, 9330, -2790), (8490,
    3321, 4122), (4770, -1422,
    -8679)), 0, 6, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0461 : BasePool := (.leaf ⟨((1421, 6500, 7472), (9628,
    -2675, 496), (2320, 7120, -6635)),
    1, 3, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0462 : BasePool := (.node gPool8p33_pool33_part_0460
    gPool8p33_pool33_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0463 : BasePool := (.leaf ⟨((-5675, 5656, 5992), (-8120,
    -5075, -2900), (1400, -6508,
    7469)), 1, 6, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0464 : BasePool := (.leaf ⟨((4165, 6020, -6820), (-6508,
    -3269, -6860), (-6356, 7292,
    2555)), 4, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0465 : BasePool := (.node gPool8p33_pool33_part_0463
    gPool8p33_pool33_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0466 : BasePool := (.node gPool8p33_pool33_part_0462
    gPool8p33_pool33_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0467 : BasePool := (.leaf ⟨((-571, -2660, 9628), (7372,
    6395, 2204),
    (-6740, 7220, 1595)), 4, 3, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0468 : BasePool := (.leaf ⟨((811, 2552, -9640), (8600,
    -5075, -620), (-5048,
    -8236, -2605)), 4, 4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0469 : BasePool := (.node gPool8p33_pool33_part_0467
    gPool8p33_pool33_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0470 : BasePool := (.leaf ⟨((-3083, 8744, -3760), (-7256,
    -4717, -5020),
    (-6160, 1180, 7795)), 4, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0471 : BasePool := (.leaf ⟨((-7675, 700, -6380), (-6028,
    2629, 7540), (2204,
    9628, -1595)), 4, 4, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0472 : BasePool := (.node gPool8p33_pool33_part_0470
    gPool8p33_pool33_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0473 : BasePool := (.node gPool8p33_pool33_part_0469
    gPool8p33_pool33_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0474 : BasePool := (.node gPool8p33_pool33_part_0466
    gPool8p33_pool33_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0475 : BasePool := (.node gPool8p33_pool33_part_0459
    gPool8p33_pool33_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0476 : BasePool := (.leaf ⟨((-7405, -4040, 5380),
    (6520, -6283, 4256), (1660, 6656, 7283)), 4, 5, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0477 : BasePool := (.leaf ⟨((-855, -8910, 4470), (-9330,
    2295, 2790), (-3510, -3930, -8505)), 0, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0478 : BasePool := (.node gPool8p33_pool33_part_0476
    gPool8p33_pool33_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0479 : BasePool := (.leaf ⟨((-1235, 4820, -8680),
    (-980, 8645, 4940), (9880, 1460, -595)), 4, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0480 : BasePool := (.leaf ⟨((-9657, 2610, -174), (174,
    1305, 9918), (2610, 9570, -1305)), 0, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0481 : BasePool := (.node gPool8p33_pool33_part_0479
    gPool8p33_pool33_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0482 : BasePool := (.node gPool8p33_pool33_part_0478
    gPool8p33_pool33_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0483 : BasePool := (.leaf ⟨((-4235, -5120,
    7480), (-4480, -5995, -6640), (7880, -6160, 245)), 1, 0, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0484 : BasePool := (.leaf ⟨((1165, -580, 9920),
    (9820, 1595, -1060), (-1520, 9860, 755)), 4, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0485 : BasePool := (.node gPool8p33_pool33_part_0483
    gPool8p33_pool33_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0486 : BasePool := (.leaf ⟨((-7767, 4710, 4194),
    (6306, 5895, 5058), (-90, 6570, -7545)), 0, 2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0487 : BasePool := (.leaf ⟨((-4455, -8910, -930), (4374,
    -1257, -8910), (7818, -4374, 4455)), 0, 4, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0488 : BasePool := (.node gPool8p33_pool33_part_0486
    gPool8p33_pool33_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0489 : BasePool := (.node gPool8p33_pool33_part_0485
    gPool8p33_pool33_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0490 : BasePool := (.node gPool8p33_pool33_part_0482
    gPool8p33_pool33_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0491 : BasePool := (.leaf ⟨((-855,
    -7302, -6786), (-9570, -1305, 2610), (-2790, 6714, -6873)), 0, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0492 : BasePool := (.leaf ⟨((5625,
    -2334, -7938), (-8250, -2313, -5166), (-630, 9450, -3225)), 0, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0493 : BasePool := (.node gPool8p33_pool33_part_0491
    gPool8p33_pool33_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0494 : BasePool := (.leaf ⟨((5625, 2334, 7938), (8250,
    -2313, -5166), (630, 9450, -3225)), 0, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0495 : BasePool := (.leaf ⟨((-1065,
    2034, 9738), (8730, 4887, -66), (-4770, 8490, -2295)), 0, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0496 : BasePool := (.node gPool8p33_pool33_part_0494
    gPool8p33_pool33_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0497 : BasePool := (.node gPool8p33_pool33_part_0493
    gPool8p33_pool33_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0498 : BasePool := (.leaf ⟨((6157, -2660, -7424), (7580,
    4595, 4640), (2176, -8480, 4843)), 1, 2, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0499 : BasePool := (.leaf ⟨((7819, -4792, -4000), (5240,
    1555, 8380), (-3392, -8644, 3725)), 4, 4, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0500 : BasePool := (.node gPool8p33_pool33_part_0498
    gPool8p33_pool33_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0501 : BasePool := (.leaf ⟨((-4205, -4060, 8120), (-5348,
    8339, 1400), (-7336, -3752, -5675)), 4, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0502 : BasePool := (.leaf ⟨((595, 4760, 8780), (8680,
    -4597,
    1904), (4940, 7504, -4403)), 4, 5, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0503 : BasePool := (.node gPool8p33_pool33_part_0501
    gPool8p33_pool33_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0504 : BasePool := (.node gPool8p33_pool33_part_0500
    gPool8p33_pool33_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0505 : BasePool := (.node gPool8p33_pool33_part_0497
    gPool8p33_pool33_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0506 : BasePool := (.node gPool8p33_pool33_part_0490
    gPool8p33_pool33_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0507 : BasePool := (.node gPool8p33_pool33_part_0475
    gPool8p33_pool33_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0508 : BasePool := (.node gPool8p33_pool33_part_0444
    gPool8p33_pool33_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0509 : BasePool := (.node gPool8p33_pool33_part_0381
    gPool8p33_pool33_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p33_pool33_part_0510 : BasePool := (.node gPool8p33_pool33_part_0254
    gPool8p33_pool33_part_0509)

/-- Generated certificate root. -/
noncomputable def pool33 : BasePool := gPool8p33_pool33_part_0510

theorem pool33_ok : poolValid 23 29 dirs23 dirs29 pool33 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
