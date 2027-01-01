/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p104 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool104` for the quad geo pool8p104 case. -/
noncomputable abbrev gPool8p104_pool104_part_0000 : BasePool := (.leaf ⟨((-83, 1100, 9944), (9460,
    3245,
    -280), (-3256, 9400, -1067)), 4, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0001 : BasePool := (.leaf ⟨((3445, -4040, 8480),
    (-3832,
    -8851,
    -2660), (8576, -2332, -4595)), 2, 1, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0002 : BasePool := (.node gPool8p104_pool104_part_0000
    gPool8p104_pool104_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0003 : BasePool := (.leaf ⟨((-6469, -7108, -2780),
    (-7340,
    4795, 4820), (-2092, 5156, -8315)), 2, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0004 : BasePool := (.leaf ⟨((-4843, 8576, 1760),
    (-7424,
    -2957, -6020), (-4640, -4220, 7795)), 1, 1, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0005 : BasePool := (.node gPool8p104_pool104_part_0003
    gPool8p104_pool104_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0006 : BasePool := (.node gPool8p104_pool104_part_0002
    gPool8p104_pool104_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0007 : BasePool := (.leaf ⟨((4781, 392,
    8780), (7880, 4235, -4480), (-3892, 9056, 1715)), 1, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0008 : BasePool := (.leaf ⟨((-493, -7624, 6460),
    (1624, -6443, -7480), (9860, 680, 1555)), 2, 1, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0009 : BasePool := (.node gPool8p104_pool104_part_0007
    gPool8p104_pool104_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0010 : BasePool := (.leaf ⟨((6917, 7220, -356),
    (-6460, 6395, 4180), (3244, -2660, 9083)), 2, 3, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0011 : BasePool := (.leaf ⟨((1907, 8624, -4700), (176,
    4757, 8800), (9820, -1760, 755)), 2, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0012 : BasePool := (.node gPool8p104_pool104_part_0010
    gPool8p104_pool104_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0013 : BasePool := (.node gPool8p104_pool104_part_0009
    gPool8p104_pool104_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0014 : BasePool := (.node gPool8p104_pool104_part_0006
    gPool8p104_pool104_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0015 : BasePool := (.leaf ⟨((-4595,
    -8260, -3280), (8380, -2797, -4696), (2960, -4904, 8203)), 4, 5, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0016 : BasePool := (.leaf ⟨((-7795,
    -1180, 6160), (5020, 4717, 7256), (-3760, 8744, -3083)), 2, 5, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0017 : BasePool := (.node gPool8p104_pool104_part_0015
    gPool8p104_pool104_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0018 : BasePool := (.leaf ⟨((-1291, -9040, 4088),
    (8912,
    755, 4484), (-4360, 4220, 7955)), 1, 3, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0019 : BasePool := (.leaf ⟨((-6635, 2320, -7120),
    (1616,
    -8845, -4388), (-7312, -4060, 5491)), 2, 3, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0020 : BasePool := (.node gPool8p104_pool104_part_0018
    gPool8p104_pool104_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0021 : BasePool := (.node gPool8p104_pool104_part_0017
    gPool8p104_pool104_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0022 : BasePool := (.leaf ⟨((7885, -6080, 980), (5312,
    5909, -6080), (3116, 5312, 7885)), 2, 4, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0023 : BasePool := (.leaf ⟨((5995, -6640, 4480), (7792,
    6131, -1340), (-1856, 4292, 8845)), 3, 1, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0024 : BasePool := (.node gPool8p104_pool104_part_0022
    gPool8p104_pool104_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0025 : BasePool := (.leaf ⟨((-5419, 7192, -4360), (200,
    -5075, -8620), (-8408, -4756, 2605)), 3, 4, 14,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0026 : BasePool := (.leaf ⟨((-3595, -3440, -8680),
    (-7792,
    -4019, 4820), (-5144, 8492, -1235)), 3, 4, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0027 : BasePool := (.node gPool8p104_pool104_part_0025
    gPool8p104_pool104_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0028 : BasePool := (.node gPool8p104_pool104_part_0024
    gPool8p104_pool104_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0029 : BasePool := (.node gPool8p104_pool104_part_0021
    gPool8p104_pool104_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0030 : BasePool := (.node gPool8p104_pool104_part_0014
    gPool8p104_pool104_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0031 : BasePool := (.leaf ⟨((5837, 3916, 7120), (-3916,
    9037, -1760),
    (-7120, -1760, 6805)), 4, 1, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0032 : BasePool := (.leaf ⟨((-2059, 1240, 9712),
    (-9512,
    -2605, -1684),
    (2320, -9580, 1715)), 4, 3, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0033 : BasePool := (.node gPool8p104_pool104_part_0031
    gPool8p104_pool104_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0034 : BasePool := (.leaf ⟨((1715, 4336, -8852), (2320,
    8555, 4640),
    (9580, -2848, 461)), 4, 5, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0035 : BasePool := (.leaf ⟨((-6035, -3016, 7388),
    (-7480,
    5365, -3920),
    (-2780, -7888, -5491)), 4, 6, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0036 : BasePool := (.node gPool8p104_pool104_part_0034
    gPool8p104_pool104_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0037 : BasePool := (.node gPool8p104_pool104_part_0033
    gPool8p104_pool104_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0038 : BasePool := (.leaf ⟨((827, -9764, 2020), (-2764,
    1723, 9460), (-9580, -1340, -2555)), 4, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0039 : BasePool := (.leaf ⟨((-6667, 944, 7400), (5744,
    -5683,
    5900), (4760, 8180, 3245)), 1, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0040 : BasePool := (.node gPool8p104_pool104_part_0038
    gPool8p104_pool104_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0041 : BasePool := (.leaf ⟨((-6005, 200, 8000), (-6280,
    -6317,
    -4556), (4960, -7756, 3917)), 4, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0042 : BasePool := (.leaf ⟨((-4235, -3616, 8312),
    (-5120,
    8525,
    1100), (-7480, -3788, -5459)), 4, 5, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0043 : BasePool := (.node gPool8p104_pool104_part_0041
    gPool8p104_pool104_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0044 : BasePool := (.node gPool8p104_pool104_part_0040
    gPool8p104_pool104_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0045 : BasePool := (.node gPool8p104_pool104_part_0037
    gPool8p104_pool104_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0046 : BasePool := (.leaf ⟨((-8525, -5228,
    304), (-1900, 3629, 9128), (-4880, 7720, -4085)), 1, 6, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0047 : BasePool := (.leaf ⟨((-1421, 8572, 4960),
    (9860, 755, 1520), (928, 5104, -8555)), 1, 1, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0048 : BasePool := (.node gPool8p104_pool104_part_0046
    gPool8p104_pool104_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0049 : BasePool := (.leaf ⟨((-5381, 8260, 1708),
    (-5908, -2245, -7756), (-6020, -5180, 6085)), 1, 3, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0050 : BasePool := (.leaf ⟨((1805, -3364, 9248),
    (-2780, 8845, 3760), (-9440, -3248, 661)), 1, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0051 : BasePool := (.node gPool8p104_pool104_part_0049
    gPool8p104_pool104_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0052 : BasePool := (.node gPool8p104_pool104_part_0048
    gPool8p104_pool104_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0053 : BasePool := (.leaf ⟨((-3653,
    7004, 6140), (-1004, -6853, 7220), (9260, 2020, 3205)), 4, 4, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0054 : BasePool := (.leaf ⟨((-1595, -1732,
    -9724), (7540, 6149, -2332), (6380, -7700, 325)), 4, 6, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0055 : BasePool := (.node gPool8p104_pool104_part_0053
    gPool8p104_pool104_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0056 : BasePool := (.leaf ⟨((8555, 1760,
    -4880), (-4640, -1613, -8716), (-2320, 9716, -563)), 2, 6, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0057 : BasePool := (.leaf ⟨((1925, -2900,
    -9380), (-1412, -9541, 2660), (-9716, 812, -2245)), 4, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0058 : BasePool := (.node gPool8p104_pool104_part_0056
    gPool8p104_pool104_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0059 : BasePool := (.node gPool8p104_pool104_part_0055
    gPool8p104_pool104_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0060 : BasePool := (.node gPool8p104_pool104_part_0052
    gPool8p104_pool104_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0061 : BasePool := (.node gPool8p104_pool104_part_0045
    gPool8p104_pool104_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0062 : BasePool := (.node gPool8p104_pool104_part_0030
    gPool8p104_pool104_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0063 : BasePool := (.leaf ⟨((-7669, 2320, 5992), (2192,
    9715, -956), (-6040, 580, -7955)), 4, 3,
    22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0064 : BasePool := (.leaf ⟨((-43, 9976, 760), (-7976,
    -493, 6020), (6040, -580, 7955)), 4, 1, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0065 : BasePool := (.node gPool8p104_pool104_part_0063
    gPool8p104_pool104_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0066 : BasePool := (.leaf ⟨((7163, 980, -6916), (-4060,
    8645, -2980), (5684, 4940, 6587)), 1, 2, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0067 : BasePool := (.leaf ⟨((5125, 6700, 5380), (-1828,
    6971, -6940), (-8396, 2572, 4795)), 1, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0068 : BasePool := (.node gPool8p104_pool104_part_0066
    gPool8p104_pool104_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0069 : BasePool := (.node gPool8p104_pool104_part_0065
    gPool8p104_pool104_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0070 : BasePool := (.leaf ⟨((4435, 7220, -5320),
    (-8588,
    1709, -4840), (-2584, 6712, 6955)), 4, 4,
    14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0071 : BasePool := (.leaf ⟨((-9605, -1940, 2020),
    (-2428,
    2171, -9460), (1396, -9572, -2555)), 1, 1, 21,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0072 : BasePool := (.node gPool8p104_pool104_part_0070
    gPool8p104_pool104_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0073 : BasePool := (.leaf ⟨((-6061, -7960, -52), (2552,
    -2005, 9464), (-7540, 5720, 3245)), 1, 3,
    13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0074 : BasePool := (.leaf ⟨((-5771, -1280, -8072),
    (-928,
    -9715, 2204), (-8120, 2020, 5485)), 1, 3, 13,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0075 : BasePool := (.node gPool8p104_pool104_part_0073
    gPool8p104_pool104_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0076 : BasePool := (.node gPool8p104_pool104_part_0072
    gPool8p104_pool104_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0077 : BasePool := (.node gPool8p104_pool104_part_0069
    gPool8p104_pool104_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0078 : BasePool := (.leaf ⟨((-1421, -6128, -7780),
    (-2320,
    -7435, 6280), (-9628,
    2696, -365)), 2, 1, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0079 : BasePool := (.leaf ⟨((5261, 6752, -5180),
    (-2080,
    -4885, -8480), (-8252,
    5536, -1165)), 2, 4, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0080 : BasePool := (.node gPool8p104_pool104_part_0078
    gPool8p104_pool104_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0081 : BasePool := (.leaf ⟨((-1363, 1960, 9716), (8120,
    5845, -40), (-5684,
    7880, -2387)), 3, 2, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0082 : BasePool := (.leaf ⟨((493, -1624, -9860),
    (-6824,
    7157, -1520), (7300, 6800,
    -755)), 3, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0083 : BasePool := (.node gPool8p104_pool104_part_0081
    gPool8p104_pool104_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0084 : BasePool := (.node gPool8p104_pool104_part_0080
    gPool8p104_pool104_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0085 : BasePool := (.leaf ⟨((-755, -9040, 4220), (8912,
    1291, 4360),
    (-4484, 4088, 7955)), 4, 1, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0086 : BasePool := (.leaf ⟨((-5611, 2320, -7952), (848,
    9715, 2236), (8240,
    580, -5645)), 4, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0087 : BasePool := (.node gPool8p104_pool104_part_0085
    gPool8p104_pool104_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0088 : BasePool := (.leaf ⟨((1675, 9800, -1120),
    (-9352,
    1939, 2980), (3136,
    548, 9485)), 4, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0089 : BasePool := (.leaf ⟨((2605, 9640, 620), (-5048,
    811, 8600), (8236, -2552,
    5075)), 2, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0090 : BasePool := (.node gPool8p104_pool104_part_0088
    gPool8p104_pool104_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0091 : BasePool := (.node gPool8p104_pool104_part_0087
    gPool8p104_pool104_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0092 : BasePool := (.node gPool8p104_pool104_part_0084
    gPool8p104_pool104_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0093 : BasePool := (.node gPool8p104_pool104_part_0077
    gPool8p104_pool104_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0094 : BasePool := (.leaf ⟨((1747, -5804, 7960),
    (-1004,
    -8147, -5720), (9800, 200, -2005)), 1, 1, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0095 : BasePool := (.leaf ⟨((2827, 5680, -7736),
    (-4880,
    7795,
    3940), (8264, 2660, 4973)), 1, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0096 : BasePool := (.node gPool8p104_pool104_part_0094
    gPool8p104_pool104_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0097 : BasePool := (.leaf ⟨((-8389, -2548, 4820),
    (-4220,
    8635,
    -2780), (-3452, -4364, -8315)), 1, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0098 : BasePool := (.leaf ⟨((-3563, -2384, -9040),
    (-6416,
    -6413,
    4220), (-6800, 7300, 755)), 2, 1, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0099 : BasePool := (.node gPool8p104_pool104_part_0097
    gPool8p104_pool104_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0100 : BasePool := (.node gPool8p104_pool104_part_0096
    gPool8p104_pool104_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0101 : BasePool := (.leaf ⟨((1595, 2204, 9628), (6380,
    -7675, 700), (7540, 6028, -2629)), 2, 6, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0102 : BasePool := (.leaf ⟨((-9485, -2684, 1712),
    (-2180,
    1555,
    -9640), (2320, -9512, -2059)), 2, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0103 : BasePool := (.node gPool8p104_pool104_part_0101
    gPool8p104_pool104_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0104 : BasePool := (.leaf ⟨((1939, 5852, -7880),
    (-2660,
    8045, 5320), (9448, 1064, 3115)), 3, 1, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0105 : BasePool := (.leaf ⟨((-1165, -1520, 9820),
    (6416,
    7435,
    1912), (-7588, 6520, 109)), 4, 3, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0106 : BasePool := (.node gPool8p104_pool104_part_0104
    gPool8p104_pool104_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0107 : BasePool := (.node gPool8p104_pool104_part_0103
    gPool8p104_pool104_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0108 : BasePool := (.node gPool8p104_pool104_part_0100
    gPool8p104_pool104_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0109 : BasePool := (.leaf ⟨((5893, 3476,
    -7300), (7676, -5243, 3700), (-2540, -7780, -5755)), 4, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0110 : BasePool := (.leaf ⟨((9715, 2204,
    -928), (-1180, 7795, 6160), (2080, -5872, 7829)), 4, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0111 : BasePool := (.node gPool8p104_pool104_part_0109
    gPool8p104_pool104_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0112 : BasePool := (.leaf ⟨((7637, -3784,
    -5240), (6184, 6637, 4220), (1880, -6460, 7405)), 2, 1, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0113 : BasePool := (.leaf ⟨((-83, 1100, -9944),
    (9460, 3245, 280), (3256, -9400, -1067)), 3, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0114 : BasePool := (.node gPool8p104_pool104_part_0112
    gPool8p104_pool104_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0115 : BasePool := (.node gPool8p104_pool104_part_0111
    gPool8p104_pool104_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0116 : BasePool := (.leaf ⟨((2797, -8260,
    -4904), (8380, 4595, -2960), (4696, -3280, 8203)), 3, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0117 : BasePool := (.leaf ⟨((-5515, 5720,
    -6080), (6248, 7661, 1540), (5536, -2948, -7795)), 2, 4, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0118 : BasePool := (.node gPool8p104_pool104_part_0116
    gPool8p104_pool104_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0119 : BasePool := (.leaf ⟨((1067, 3256,
    -9400), (9944, -83, 1100), (280, -9460, -3245)), 3, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0120 : BasePool := (.leaf ⟨((-4165, 724, -9068),
    (-9020, 965, 4220), (1180, 9932, 251)), 4, 5, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0121 : BasePool := (.node gPool8p104_pool104_part_0119
    gPool8p104_pool104_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0122 : BasePool := (.node gPool8p104_pool104_part_0118
    gPool8p104_pool104_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0123 : BasePool := (.node gPool8p104_pool104_part_0115
    gPool8p104_pool104_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0124 : BasePool := (.node gPool8p104_pool104_part_0108
    gPool8p104_pool104_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0125 : BasePool := (.node gPool8p104_pool104_part_0093
    gPool8p104_pool104_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0126 : BasePool := (.node gPool8p104_pool104_part_0062
    gPool8p104_pool104_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0127 : BasePool := (.leaf ⟨((-4045, 4204, 8128), (6380,
    -5075, 5800), (6560, 7528, -629)), 4, 6,
    20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0128 : BasePool := (.leaf ⟨((-4717, 5156, 7160),
    (-7844,
    1267, -6080), (-4040, -8480, 3445)), 1, 4, 22,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0129 : BasePool := (.node gPool8p104_pool104_part_0127
    gPool8p104_pool104_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0130 : BasePool := (.leaf ⟨((-6005, -6520, -4640),
    (7736,
    -3245, -5452), (2048, -6860, 6989)), 3, 2,
    21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0131 : BasePool := (.leaf ⟨((-5165, -6380, -5720),
    (8404,
    -5075, -1928), (-1672, -5800, 7979)), 1, 2, 20,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0132 : BasePool := (.node gPool8p104_pool104_part_0130
    gPool8p104_pool104_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0133 : BasePool := (.node gPool8p104_pool104_part_0129
    gPool8p104_pool104_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0134 : BasePool := (.leaf ⟨((965, -5380, -8380), (4684,
    7675, -4388), (8788, -3500, 3259)),
    1, 2, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0135 : BasePool := (.leaf ⟨((-8851, -2332, 4040),
    (-2660,
    -4595, -8480), (3832, -8576, 3445)), 1,
    4, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0136 : BasePool := (.node gPool8p104_pool104_part_0134
    gPool8p104_pool104_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0137 : BasePool := (.leaf ⟨((6443, 3560, -6776), (6280,
    2605, 7340), (4376, -8980, -557)), 2,
    2, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0138 : BasePool := (.leaf ⟨((-371, 7900, 6128), (-8228,
    -3725, 4304), (5680, -4880, 6635)), 2, 3, 13,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0139 : BasePool := (.node gPool8p104_pool104_part_0137
    gPool8p104_pool104_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0140 : BasePool := (.node gPool8p104_pool104_part_0136
    gPool8p104_pool104_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0141 : BasePool := (.node gPool8p104_pool104_part_0133
    gPool8p104_pool104_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0142 : BasePool := (.leaf ⟨((1555, 3016, -9412),
    (-9880,
    725, -1400), (260, 9512,
    3091)), 2, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0143 : BasePool := (.leaf ⟨((8045, 1064, -5852),
    (-5320,
    -3115, -7880), (-2660, 9448,
    -1939)), 2, 6, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0144 : BasePool := (.node gPool8p104_pool104_part_0142
    gPool8p104_pool104_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0145 : BasePool := (.leaf ⟨((-5837, -6640, 4684), (400,
    -5995, -8000), (8116,
    -4480, 3763)), 3, 2, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0146 : BasePool := (.leaf ⟨((6139, -52, 7900), (4420,
    8315, -3380), (-6548, 5564,
    5125)), 3, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0147 : BasePool := (.node gPool8p104_pool104_part_0145
    gPool8p104_pool104_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0148 : BasePool := (.node gPool8p104_pool104_part_0144
    gPool8p104_pool104_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0149 : BasePool := (.leaf ⟨((4795, 5156, 7108), (4820,
    -8315, 2780), (7340,
    2092, -6469)), 3, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0150 : BasePool := (.leaf ⟨((1165, 8252, 5536), (5180,
    -5261, 6752), (8480, 2080,
    -4885)), 3, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0151 : BasePool := (.node gPool8p104_pool104_part_0149
    gPool8p104_pool104_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0152 : BasePool := (.leaf ⟨((5075, 1624, 8468), (-3880,
    9205, 560), (-7700,
    -3568, 5299)), 3, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0153 : BasePool := (.leaf ⟨((-8459, -3440, -4088),
    (-3088,
    9395, -1516), (4360,
    -20, -9005)), 1, 3, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0154 : BasePool := (.node gPool8p104_pool104_part_0152
    gPool8p104_pool104_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0155 : BasePool := (.node gPool8p104_pool104_part_0151
    gPool8p104_pool104_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0156 : BasePool := (.node gPool8p104_pool104_part_0148
    gPool8p104_pool104_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0157 : BasePool := (.node gPool8p104_pool104_part_0141
    gPool8p104_pool104_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0158 : BasePool := (.leaf ⟨((5683, 3520, -7444),
    (-1760, 9355, 3080), (8044, -440, 5933)), 2, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0159 : BasePool := (.leaf ⟨((9275, -3700, -620), (-892,
    -3781, 9220), (-3644, -8492, -3835)), 2, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0160 : BasePool := (.node gPool8p104_pool104_part_0158
    gPool8p104_pool104_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0161 : BasePool := (.leaf ⟨((-197, -7340, -6796),
    (-6940, -4795, 5380), (-7204, 4820, -4997)), 2, 2, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0162 : BasePool := (.leaf ⟨((-5587, -8084, 1880),
    (8084, -4787, 3440), (-1880, 3440, 9205)), 3, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0163 : BasePool := (.node gPool8p104_pool104_part_0161
    gPool8p104_pool104_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0164 : BasePool := (.node gPool8p104_pool104_part_0160
    gPool8p104_pool104_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0165 : BasePool := (.leaf ⟨((5075, 8120,
    2900), (-6776, 1675, 7168), (5332, -5600, 6349)), 1, 3, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0166 : BasePool := (.leaf ⟨((2245, -9380, -2660),
    (9716, 1925, 1412), (-812, -2900, 9541)), 1, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0167 : BasePool := (.node gPool8p104_pool104_part_0165
    gPool8p104_pool104_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0168 : BasePool := (.leaf ⟨((9901, 1420, 232),
    (-332, 685, 9976), (1400, -9880, 725)), 1, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0169 : BasePool := (.leaf ⟨((-1363, 9800, 1484),
    (-8120,
    -245, -5840), (-5684, -2000, 7987)), 1, 3, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0170 : BasePool := (.node gPool8p104_pool104_part_0168
    gPool8p104_pool104_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0171 : BasePool := (.node gPool8p104_pool104_part_0167
    gPool8p104_pool104_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0172 : BasePool := (.node gPool8p104_pool104_part_0164
    gPool8p104_pool104_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0173 : BasePool := (.leaf ⟨((-4987,
    -4684, -7300), (-2884, 8837, -3700), (8180, 260, -5755)), 1, 4, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0174 : BasePool := (.leaf ⟨((-9139, -400,
    -4052), (3952, 1525, -9064), (980, -9880, -1235)), 2, 2, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0175 : BasePool := (.node gPool8p104_pool104_part_0173
    gPool8p104_pool104_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0176 : BasePool := (.leaf ⟨((-3115,
    -9448, -1064), (7880, -1939, -5852), (5320, -2660, 8045)), 2, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0177 : BasePool := (.leaf ⟨((5365, -944,
    -8392), (-2320, 9395, -2540), (8120, 3308, 4819)), 2, 5, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0178 : BasePool := (.node gPool8p104_pool104_part_0176
    gPool8p104_pool104_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0179 : BasePool := (.node gPool8p104_pool104_part_0175
    gPool8p104_pool104_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0180 : BasePool := (.leaf ⟨((-8005, 1100, -5900),
    (-2660,
    -9467, 1844), (-5380, 3044, 7867)), 2, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0181 : BasePool := (.leaf ⟨((1285, -8708, -4756),
    (-8980,
    1019, -4292), (4220, 4820, -7685)), 2, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0182 : BasePool := (.node gPool8p104_pool104_part_0180
    gPool8p104_pool104_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0183 : BasePool := (.leaf ⟨((-5075, 1516, -8488),
    (-6380,
    5965, 4880), (5800, 7888, -2059)), 2, 6, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0184 : BasePool := (.leaf ⟨((6035, -2264, 7652),
    (-7720,
    -4085, 4880), (2020, -8848, -4211)), 3, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0185 : BasePool := (.node gPool8p104_pool104_part_0183
    gPool8p104_pool104_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0186 : BasePool := (.node gPool8p104_pool104_part_0182
    gPool8p104_pool104_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0187 : BasePool := (.node gPool8p104_pool104_part_0179
    gPool8p104_pool104_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0188 : BasePool := (.node gPool8p104_pool104_part_0172
    gPool8p104_pool104_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0189 : BasePool := (.node gPool8p104_pool104_part_0157
    gPool8p104_pool104_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0190 : BasePool := (.leaf ⟨((-1669, -5908, 7900),
    (9220,
    1915, 3380), (-3508,
    7844, 5125)), 2, 4, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0191 : BasePool := (.leaf ⟨((7795, 3760, 5020), (-6160,
    3083, 7256), (1180, -8744,
    4717)), 1, 6, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0192 : BasePool := (.node gPool8p104_pool104_part_0190
    gPool8p104_pool104_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0193 : BasePool := (.leaf ⟨((4883, 8456, -2180), (2456,
    1067, 9640), (8380, -5240,
    -1555)), 2, 4, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0194 : BasePool := (.leaf ⟨((-3539, -8120, -4652),
    (1352,
    -5365, 8336), (-9260, 2320,
    2995)), 1, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0195 : BasePool := (.node gPool8p104_pool104_part_0193
    gPool8p104_pool104_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0196 : BasePool := (.node gPool8p104_pool104_part_0192
    gPool8p104_pool104_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0197 : BasePool := (.leaf ⟨((9995, -400, 200), (-80,
    2803,
    9604), (-440,
    -9596, 2797)), 1, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0198 : BasePool := (.leaf ⟨((3277, -9164, -2320),
    (9164,
    2477, 3160), (-2320, -3160,
    9205)), 2, 1, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0199 : BasePool := (.node gPool8p104_pool104_part_0197
    gPool8p104_pool104_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0200 : BasePool := (.leaf ⟨((-7829, 4880, -3872),
    (6128,
    4915, -6196), (-1120,
    -7220, -6835)), 3, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0201 : BasePool := (.leaf ⟨((-1675, 7168, 6776), (5600,
    6349, -5332), (-8120, 2900,
    -5075)), 3, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0202 : BasePool := (.node gPool8p104_pool104_part_0200
    gPool8p104_pool104_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0203 : BasePool := (.node gPool8p104_pool104_part_0199
    gPool8p104_pool104_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0204 : BasePool := (.node gPool8p104_pool104_part_0196
    gPool8p104_pool104_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0205 : BasePool := (.leaf ⟨((-9845, 1760, -280), (1280,
    8077,
    5764), (1240, 5636, -8173)), 4, 6, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0206 : BasePool := (.leaf ⟨((-8315, 5116, 2188), (1420,
    5755, -8060),
    (-5380, -6388, -5509)), 1, 5, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0207 : BasePool := (.node gPool8p104_pool104_part_0205
    gPool8p104_pool104_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0208 : BasePool := (.leaf ⟨((5845, 8120, 40), (1960,
    -1363,
    -9716), (-7880, 5684, -2387)), 3, 6, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0209 : BasePool := (.leaf ⟨((-9205, 3568, 1624), (-560,
    -5299, 8468),
    (3880, 7700, 5075)), 4, 5, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0210 : BasePool := (.node gPool8p104_pool104_part_0208
    gPool8p104_pool104_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0211 : BasePool := (.node gPool8p104_pool104_part_0207
    gPool8p104_pool104_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0212 : BasePool := (.leaf ⟨((-557, 8980, -4376), (7340,
    -2605,
    -6280), (-6776, -3560, -6443)), 1, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0213 : BasePool := (.leaf ⟨((2059, -8240, -5288),
    (7888,
    -1805,
    5884), (-5800, -5380, 6125)), 1, 2, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0214 : BasePool := (.node gPool8p104_pool104_part_0212
    gPool8p104_pool104_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0215 : BasePool := (.leaf ⟨((-685, 4792, -8756), (5720,
    7381, 3592), (8180, -4760, -3245)), 4, 6, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0216 : BasePool := (.leaf ⟨((-7301, -6380, -2468),
    (-6268,
    7685, -1324), (2740, 580, -9605)), 1, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0217 : BasePool := (.node gPool8p104_pool104_part_0215
    gPool8p104_pool104_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0218 : BasePool := (.node gPool8p104_pool104_part_0214
    gPool8p104_pool104_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0219 : BasePool := (.node gPool8p104_pool104_part_0211
    gPool8p104_pool104_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0220 : BasePool := (.node gPool8p104_pool104_part_0204
    gPool8p104_pool104_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0221 : BasePool := (.leaf ⟨((-3245, -7736, 5452),
    (6520,
    -6005, -4640), (6860, 2048, 6989)), 1, 5, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0222 : BasePool := (.leaf ⟨((5621, 3560, -7472),
    (-7528,
    -1555, -6404), (-3440, 9220, 1805)), 2, 2, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0223 : BasePool := (.node gPool8p104_pool104_part_0221
    gPool8p104_pool104_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0224 : BasePool := (.leaf ⟨((-1669, -7900, 5908),
    (3508,
    5125, 7844), (-9220, 3380, 1915)), 2, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0225 : BasePool := (.leaf ⟨((109, -2012, 9800), (3100,
    9325, 1880), (-9512, 3016, 725)), 2, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0226 : BasePool := (.node gPool8p104_pool104_part_0224
    gPool8p104_pool104_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0227 : BasePool := (.node gPool8p104_pool104_part_0223
    gPool8p104_pool104_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0228 : BasePool := (.leaf ⟨((-9101, 3868, 1520), (2020,
    7315, -6520), (-3632, -5624, -7435)), 2, 4, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0229 : BasePool := (.leaf ⟨((9715, -2372, -304), (580,
    3571, -9328), (2320, 9040, 3605)), 2, 6, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0230 : BasePool := (.node gPool8p104_pool104_part_0228
    gPool8p104_pool104_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0231 : BasePool := (.leaf ⟨((6157, 400, 7876), (-6160,
    -5995, 5120), (4924, -8000, -3443)), 1, 2, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0232 : BasePool := (.leaf ⟨((-5515, 6080, 5720),
    (-5536,
    -7795, 2948), (6248, -1540, 7661)), 1, 3, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0233 : BasePool := (.node gPool8p104_pool104_part_0231
    gPool8p104_pool104_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0234 : BasePool := (.node gPool8p104_pool104_part_0230
    gPool8p104_pool104_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0235 : BasePool := (.node gPool8p104_pool104_part_0227
    gPool8p104_pool104_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0236 : BasePool := (.leaf ⟨((-1861, 8180, -5452),
    (8452,
    4165, 3364), (5020, -3980, -7685)), 1, 3,
    16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0237 : BasePool := (.leaf ⟨((5621, -7472, 3560),
    (-3440,
    1805, 9220), (-7528, -6404, -1555)), 3, 1, 23,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0238 : BasePool := (.node gPool8p104_pool104_part_0236
    gPool8p104_pool104_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0239 : BasePool := (.leaf ⟨((-6773, -640, -7336),
    (2080,
    9395, -2740), (7064, -3380, -6227)), 4, 3,
    23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0240 : BasePool := (.leaf ⟨((9715, 2204, -928), (2020,
    -5485, 8120), (1280, -8072, -5771)), 4, 5, 7,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0241 : BasePool := (.node gPool8p104_pool104_part_0239
    gPool8p104_pool104_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0242 : BasePool := (.node gPool8p104_pool104_part_0238
    gPool8p104_pool104_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0243 : BasePool := (.leaf ⟨((8309, 5288, 1760), (3560,
    -2605, -8980), (-4288, 8084, -4045)),
    1, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0244 : BasePool := (.leaf ⟨((-4165, 9068, -724),
    (-1180,
    251, 9932), (9020, 4220, 965)), 1, 6, 7,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0245 : BasePool := (.node gPool8p104_pool104_part_0243
    gPool8p104_pool104_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0246 : BasePool := (.leaf ⟨((-8645, -4940, 980),
    (-4732,
    7301, -4940), (1724, -4732, -8645)), 2, 4,
    21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0247 : BasePool := (.leaf ⟨((5515, 1432, -8224), (-680,
    9901, 1268), (8320, -140, 5555)), 2, 5, 1,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0248 : BasePool := (.node gPool8p104_pool104_part_0246
    gPool8p104_pool104_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0249 : BasePool := (.node gPool8p104_pool104_part_0245
    gPool8p104_pool104_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0250 : BasePool := (.node gPool8p104_pool104_part_0242
    gPool8p104_pool104_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0251 : BasePool := (.node gPool8p104_pool104_part_0235
    gPool8p104_pool104_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0252 : BasePool := (.node gPool8p104_pool104_part_0220
    gPool8p104_pool104_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0253 : BasePool := (.node gPool8p104_pool104_part_0189
    gPool8p104_pool104_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0254 : BasePool := (.node gPool8p104_pool104_part_0126
    gPool8p104_pool104_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0255 : BasePool := (.leaf ⟨((-7283, -1660, -6656),
    (-5380, 7405, 4040), (4256, 6520, -6283)), 3, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0256 : BasePool := (.leaf ⟨((9779, -1760, -1172), (928,
    8555, -5104), (1900, 4880, 8525)), 4, 3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0257 : BasePool := (.node gPool8p104_pool104_part_0255
    gPool8p104_pool104_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0258 : BasePool := (.leaf ⟨((7501, -5300, -3968),
    (-3532, -8275, 4376), (-5600, -1880, -8075)), 1, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0259 : BasePool := (.leaf ⟨((-1235, -9880, -980),
    (9064, -1525, 3952), (-4052, -400, 9139)), 3, 2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0260 : BasePool := (.node gPool8p104_pool104_part_0258
    gPool8p104_pool104_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0261 : BasePool := (.node gPool8p104_pool104_part_0257
    gPool8p104_pool104_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0262 : BasePool := (.leaf ⟨((-1235,
    -9880, 980), (9064, -1525, -3952), (4052, 400, 9139)), 4, 3, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0263 : BasePool := (.leaf ⟨((2603, -2600,
    -9304), (-8840, 3245, -3380), (3896, 9100, -1453)), 3, 3, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0264 : BasePool := (.node gPool8p104_pool104_part_0262
    gPool8p104_pool104_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0265 : BasePool := (.leaf ⟨((5075,
    5800, 6380), (-1928, 7979, -5720), (-8404, 1672, 5165)), 3, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0266 : BasePool := (.leaf ⟨((7027, -6236,
    -3440), (164, 4973, -8680), (7120, 6040, 3595)), 1, 4, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0267 : BasePool := (.node gPool8p104_pool104_part_0265
    gPool8p104_pool104_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0268 : BasePool := (.node gPool8p104_pool104_part_0264
    gPool8p104_pool104_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0269 : BasePool := (.node gPool8p104_pool104_part_0261
    gPool8p104_pool104_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0270 : BasePool := (.leaf ⟨((-9325, -2332, -2776),
    (3100,
    -9101, -2768), (-1880, -3440, 9205)), 1, 5, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0271 : BasePool := (.leaf ⟨((-4235, -8312, 3616),
    (7480,
    -5459, -3788), (5120, 1100, 8525)), 1, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0272 : BasePool := (.node gPool8p104_pool104_part_0270
    gPool8p104_pool104_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0273 : BasePool := (.leaf ⟨((-8435, -4352, -3164),
    (4480,
    -8939, 352), (-2980, -1120, 9485)), 1, 6, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0274 : BasePool := (.leaf ⟨((-7955, -5636, -2248),
    (6020,
    -7795, -1760), (-760, -2752, 9589)), 2, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0275 : BasePool := (.node gPool8p104_pool104_part_0273
    gPool8p104_pool104_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0276 : BasePool := (.node gPool8p104_pool104_part_0272
    gPool8p104_pool104_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0277 : BasePool := (.leaf ⟨((-6005, 6280, -4960),
    (-200,
    -6317, -7756), (-8000, -4556, 3917)), 2,
    5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0278 : BasePool := (.leaf ⟨((-245, -9040, 4280), (2992,
    4019, 8660), (-9544, 1492, 2605)), 4, 4, 17,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0279 : BasePool := (.node gPool8p104_pool104_part_0277
    gPool8p104_pool104_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0280 : BasePool := (.leaf ⟨((-9005, -1240, 4180),
    (2632,
    6101, 7480), (-3476, 7832, -5165)), 3, 1,
    10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0281 : BasePool := (.leaf ⟨((8723, 4360, -2236),
    (-4840,
    6955, -5320), (-764, 5720, 8173)), 3, 2, 20,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0282 : BasePool := (.node gPool8p104_pool104_part_0280
    gPool8p104_pool104_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0283 : BasePool := (.node gPool8p104_pool104_part_0279
    gPool8p104_pool104_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0284 : BasePool := (.node gPool8p104_pool104_part_0276
    gPool8p104_pool104_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0285 : BasePool := (.node gPool8p104_pool104_part_0269
    gPool8p104_pool104_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0286 : BasePool := (.leaf ⟨((-59, 8540, 5212), (-3788,
    4805, -7916), (-9260,
    -2020, 3205)), 3, 3, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0287 : BasePool := (.leaf ⟨((-5771, -8000, 1672), (928,
    -2675, -9596), (8120, -5380,
    2285)), 1, 2, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0288 : BasePool := (.node gPool8p104_pool104_part_0286
    gPool8p104_pool104_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0289 : BasePool := (.leaf ⟨((-1165, 1520, -9820),
    (-6416,
    7435, 1912), (7588, 6520,
    109)), 1, 2, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0290 : BasePool := (.leaf ⟨((-6061, 7220, -3352),
    (-5452,
    -6835, -4864), (-5800, -1120,
    8075)), 1, 3, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0291 : BasePool := (.node gPool8p104_pool104_part_0289
    gPool8p104_pool104_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0292 : BasePool := (.node gPool8p104_pool104_part_0288
    gPool8p104_pool104_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0293 : BasePool := (.leaf ⟨((7085, -4684, 5288),
    (-5620,
    -8275, 200),
    (4280, -3112, -8491)), 1, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0294 : BasePool := (.leaf ⟨((8491, -5288, 200), (-4280,
    -7085, -5620), (3112,
    4684, -8275)), 2, 4, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0295 : BasePool := (.node gPool8p104_pool104_part_0293
    gPool8p104_pool104_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0296 : BasePool := (.leaf ⟨((725, -1400, 9880), (-232,
    9901, 1420), (-9976,
    -332, 685)), 4, 4, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0297 : BasePool := (.leaf ⟨((7685, -1324, 6268), (580,
    -9605, -2740), (6380, 2468,
    -7301)), 2, 5, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0298 : BasePool := (.node gPool8p104_pool104_part_0296
    gPool8p104_pool104_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0299 : BasePool := (.node gPool8p104_pool104_part_0295
    gPool8p104_pool104_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0300 : BasePool := (.node gPool8p104_pool104_part_0292
    gPool8p104_pool104_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0301 : BasePool := (.leaf ⟨((-9541, -2660, 1412), (812,
    2245,
    9716), (-2900, 9380, -1925)), 3, 2, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0302 : BasePool := (.leaf ⟨((-43, -9976, 760), (7976,
    -493, -6020),
    (6040, 580, 7955)), 2, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0303 : BasePool := (.node gPool8p104_pool104_part_0301
    gPool8p104_pool104_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0304 : BasePool := (.leaf ⟨((-2555, 6820, -6860),
    (6356,
    -4165, -6508),
    (-7292, -6020, -3269)), 1, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0305 : BasePool := (.leaf ⟨((-9355, -440, -3520),
    (-2552,
    -6061, 7540),
    (-2464, 7948, 5555)), 3, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0306 : BasePool := (.node gPool8p104_pool104_part_0304
    gPool8p104_pool104_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0307 : BasePool := (.node gPool8p104_pool104_part_0303
    gPool8p104_pool104_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0308 : BasePool := (.leaf ⟨((6931, -1240, -7108),
    (7192,
    395,
    6944), (-580, -9920, 1165)), 4, 3, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0309 : BasePool := (.leaf ⟨((5125, -7444, 4292),
    (-8380,
    -5435, 580),
    (1900, -3892, -9019)), 4, 6, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0310 : BasePool := (.node gPool8p104_pool104_part_0308
    gPool8p104_pool104_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0311 : BasePool := (.leaf ⟨((-7637, 6184, 1880),
    (-3784,
    -6637,
    6460), (5240, 4220, 7405)), 2, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0312 : BasePool := (.leaf ⟨((395, 4960, -8680), (-3968,
    8051, 4420),
    (9176, 3268, 2285)), 3, 1, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0313 : BasePool := (.node gPool8p104_pool104_part_0311
    gPool8p104_pool104_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0314 : BasePool := (.node gPool8p104_pool104_part_0310
    gPool8p104_pool104_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0315 : BasePool := (.node gPool8p104_pool104_part_0307
    gPool8p104_pool104_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0316 : BasePool := (.node gPool8p104_pool104_part_0300
    gPool8p104_pool104_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0317 : BasePool := (.node gPool8p104_pool104_part_0285
    gPool8p104_pool104_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0318 : BasePool := (.leaf ⟨((-10003,
    -196, -40), (-196, 9203, 3920), (-40, 3920, -9205)), 1, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0319 : BasePool := (.leaf ⟨((-5995, 7792,
    -1856), (-6640, -6131, -4292), (-4480, -1340, 8845)), 4, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0320 : BasePool := (.node gPool8p104_pool104_part_0318
    gPool8p104_pool104_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0321 : BasePool := (.leaf ⟨((-6349,
    2900, -7168), (5332, -5075, -6776), (-5600, -8120, 1675)), 1, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0322 : BasePool := (.leaf ⟨((-9715, 580,
    -2320), (-2372, -3571, 9040), (-304, 9328, 3605)), 3, 1, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0323 : BasePool := (.node gPool8p104_pool104_part_0321
    gPool8p104_pool104_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0324 : BasePool := (.node gPool8p104_pool104_part_0320
    gPool8p104_pool104_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0325 : BasePool := (.leaf ⟨((-3595, 8680, 3440),
    (-5144,
    1235, -8492), (-7792, -4820, 4019)), 3, 2, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0326 : BasePool := (.leaf ⟨((-8683, 4880, 944), (-3920,
    -5555, -7340), (-3056, -6740, 6733)), 1, 3, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0327 : BasePool := (.node gPool8p104_pool104_part_0325
    gPool8p104_pool104_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0328 : BasePool := (.leaf ⟨((-3323, 1036, 9380), (8764,
    4027, 2660), (-3500, 9100, -2245)), 2, 1, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0329 : BasePool := (.leaf ⟨((-6587, 5684, 4940), (6916,
    7163, 980), (-2980, 4060, -8645)), 4, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0330 : BasePool := (.node gPool8p104_pool104_part_0328
    gPool8p104_pool104_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0331 : BasePool := (.node gPool8p104_pool104_part_0327
    gPool8p104_pool104_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0332 : BasePool := (.node gPool8p104_pool104_part_0324
    gPool8p104_pool104_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0333 : BasePool := (.leaf ⟨((7163, 6916, -980), (5684,
    -6587, -4940), (-4060, 2980, -8645)), 4, 4,
    7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0334 : BasePool := (.leaf ⟨((4819, -2540, -8392),
    (3308,
    9395, -944), (8120, -2320, 5365)), 2, 3, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0335 : BasePool := (.node gPool8p104_pool104_part_0333
    gPool8p104_pool104_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0336 : BasePool := (.leaf ⟨((-205, -1120, 9940), (9856,
    1675, 392), (-1708, 9800, 1069)), 2, 3, 8,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0337 : BasePool := (.leaf ⟨((-3445, 9272, -1504),
    (-7160,
    -3629, -5972), (-6080, -980, 7885)), 1, 5, 10,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0338 : BasePool := (.node gPool8p104_pool104_part_0336
    gPool8p104_pool104_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0339 : BasePool := (.node gPool8p104_pool104_part_0335
    gPool8p104_pool104_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0340 : BasePool := (.leaf ⟨((389, 9860, 1652), (5452,
    -1595, 8236), (8380, 580, -5435)), 1,
    2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0341 : BasePool := (.leaf ⟨((-7675, -3620, 5300),
    (2636,
    5755, 7748), (-5852, 7340, -3461)), 3, 2, 5,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0342 : BasePool := (.node gPool8p104_pool104_part_0340
    gPool8p104_pool104_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0343 : BasePool := (.leaf ⟨((6035, -7652, 2264),
    (-2020,
    -4211, -8848), (7720, 4880, -4085)), 3, 5,
    9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0344 : BasePool := (.leaf ⟨((2419, -560, 9692), (-9008,
    3595, 2456), (-3620, -9320, 365)), 2, 2, 22,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0345 : BasePool := (.node gPool8p104_pool104_part_0343
    gPool8p104_pool104_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0346 : BasePool := (.node gPool8p104_pool104_part_0342
    gPool8p104_pool104_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0347 : BasePool := (.node gPool8p104_pool104_part_0339
    gPool8p104_pool104_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0348 : BasePool := (.node gPool8p104_pool104_part_0332
    gPool8p104_pool104_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0349 : BasePool := (.leaf ⟨((9541, -812, 2900), (-2660,
    2245, 9380), (-1412,
    -9716, 1925)), 2, 1, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0350 : BasePool := (.leaf ⟨((2933, -640, 9544), (-9440,
    -1805, 2780), (1544, -9820,
    -1133)), 2, 2, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0351 : BasePool := (.node gPool8p104_pool104_part_0349
    gPool8p104_pool104_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0352 : BasePool := (.leaf ⟨((205, 9856, -1708), (1120,
    1675, 9800), (9940, -392,
    -1069)), 2, 6, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0353 : BasePool := (.leaf ⟨((-8389, -4820, 2548),
    (3452,
    -8315, -4364), (4220, -2780,
    8635)), 4, 2, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0354 : BasePool := (.node gPool8p104_pool104_part_0352
    gPool8p104_pool104_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0355 : BasePool := (.node gPool8p104_pool104_part_0351
    gPool8p104_pool104_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0356 : BasePool := (.leaf ⟨((-59, 9260, 3788), (5212,
    -3205, 7916), (8540,
    2020, -4805)), 4, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0357 : BasePool := (.leaf ⟨((-4045, 8128, 4204), (6560,
    -629, 7528), (6380, 5800,
    -5075)), 4, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0358 : BasePool := (.node gPool8p104_pool104_part_0356
    gPool8p104_pool104_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0359 : BasePool := (.leaf ⟨((3323, -8764, 3500), (1036,
    4027, 9100), (-9380,
    -2660, 2245)), 1, 4, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0360 : BasePool := (.leaf ⟨((-595, -9160, -3980),
    (-9880,
    -43, 1576), (-1460, 4024,
    -9043)), 2, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0361 : BasePool := (.node gPool8p104_pool104_part_0359
    gPool8p104_pool104_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0362 : BasePool := (.node gPool8p104_pool104_part_0358
    gPool8p104_pool104_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0363 : BasePool := (.node gPool8p104_pool104_part_0355
    gPool8p104_pool104_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0364 : BasePool := (.leaf ⟨((2419, 560, 9692), (9008,
    3595,
    -2456), (-3620, 9320, 365)), 4, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0365 : BasePool := (.leaf ⟨((5165, -8536, 748), (5720,
    4085, 7120),
    (-6380, -3248, 6989)), 2, 6, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0366 : BasePool := (.node gPool8p104_pool104_part_0364
    gPool8p104_pool104_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0367 : BasePool := (.leaf ⟨((-3661, -6080, -7052),
    (4448,
    5515,
    -7064), (8180, -5720, 685)), 4, 3, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0368 : BasePool := (.leaf ⟨((3445, -8320, -4360),
    (-2080,
    3853,
    -8996), (9160, 4004, -403)), 4, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0369 : BasePool := (.node gPool8p104_pool104_part_0367
    gPool8p104_pool104_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0370 : BasePool := (.node gPool8p104_pool104_part_0366
    gPool8p104_pool104_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0371 : BasePool := (.leaf ⟨((2603, -2600, 9304),
    (-8840, 3245, 3380), (-3896, -9100, -1453)), 4, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0372 : BasePool := (.leaf ⟨((7795, 1540, -6080),
    (-2948, -7661, -5720), (-5536, 6248, -5515)), 1, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0373 : BasePool := (.node gPool8p104_pool104_part_0371
    gPool8p104_pool104_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0374 : BasePool := (.leaf ⟨((3829, -9040,
    -1928), (-6128, -4045, 6796), (-6920, -1420, -7085)), 3, 2, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0375 : BasePool := (.leaf ⟨((-5683, 8044,
    1760), (7444, 5933, -3080), (-3520, -440, -9355)), 3, 4, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0376 : BasePool := (.node gPool8p104_pool104_part_0374
    gPool8p104_pool104_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0377 : BasePool := (.node gPool8p104_pool104_part_0373
    gPool8p104_pool104_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0378 : BasePool := (.node gPool8p104_pool104_part_0370
    gPool8p104_pool104_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0379 : BasePool := (.node gPool8p104_pool104_part_0363
    gPool8p104_pool104_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0380 : BasePool := (.node gPool8p104_pool104_part_0348
    gPool8p104_pool104_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0381 : BasePool := (.node gPool8p104_pool104_part_0317
    gPool8p104_pool104_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0382 : BasePool := (.leaf ⟨((-5683, 8044, -1760),
    (7444,
    5933, 3080), (3520, 440, -9355)),
    4, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0383 : BasePool := (.leaf ⟨((6125, -7784, -1412),
    (7880,
    5845, 1960), (-700, -2312, 9709)), 4, 5,
    8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0384 : BasePool := (.node gPool8p104_pool104_part_0382
    gPool8p104_pool104_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0385 : BasePool := (.leaf ⟨((-7483, 5180, 4156), (3500,
    -2245, 9100), (5644, 8260, -133)), 2, 2,
    1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0386 : BasePool := (.leaf ⟨((1267, 6080, -7844),
    (-8480,
    -3445, -4040), (-5156, 7160, 4717)), 3, 2, 11,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0387 : BasePool := (.node gPool8p104_pool104_part_0385
    gPool8p104_pool104_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0388 : BasePool := (.node gPool8p104_pool104_part_0384
    gPool8p104_pool104_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0389 : BasePool := (.leaf ⟨((-1235, -8680, -4820),
    (5144,
    3595, -7792), (8492, -3440, 4019)),
    3, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0390 : BasePool := (.leaf ⟨((-1397, -7480, 6496),
    (4360,
    -6355, -6380), (8896, 1940, 4147)), 3, 3,
    24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0391 : BasePool := (.node gPool8p104_pool104_part_0389
    gPool8p104_pool104_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0392 : BasePool := (.leaf ⟨((-4085, -7120, -5720),
    (3248,
    -6989, 6380), (-8536, 748, 5165)), 3,
    4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0393 : BasePool := (.leaf ⟨((2885, -7652, -5764),
    (4180,
    -4411, 7948), (-8620, -4700, 1925)), 3, 6,
    24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0394 : BasePool := (.node gPool8p104_pool104_part_0392
    gPool8p104_pool104_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0395 : BasePool := (.node gPool8p104_pool104_part_0391
    gPool8p104_pool104_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0396 : BasePool := (.node gPool8p104_pool104_part_0388
    gPool8p104_pool104_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0397 : BasePool := (.leaf ⟨((7315, -6520, -2020),
    (-5288,
    -3541, -7720), (4316,
    6712, -6035)), 4, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0398 : BasePool := (.leaf ⟨((365, 9976, -668), (-1880,
    725, 9800), (9820, -232,
    1901)), 4, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0399 : BasePool := (.node gPool8p104_pool104_part_0397
    gPool8p104_pool104_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0400 : BasePool := (.leaf ⟨((7445, -2912, 6016), (6560,
    1459, -7412), (1280, 9460,
    2995)), 4, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0401 : BasePool := (.leaf ⟨((1229, 9772, -1760),
    (-6700,
    2125, 7120), (7328, 304, 6805)),
    4, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0402 : BasePool := (.node gPool8p104_pool104_part_0400
    gPool8p104_pool104_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0403 : BasePool := (.node gPool8p104_pool104_part_0399
    gPool8p104_pool104_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0404 : BasePool := (.leaf ⟨((1709, 8312, -5300), (9320,
    -3115, -1880), (-3212,
    -4616, -8275)), 2, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0405 : BasePool := (.leaf ⟨((493, -8260, -5624), (580,
    5645, -8240), (9976, 80,
    757)), 3, 3, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0406 : BasePool := (.node gPool8p104_pool104_part_0404
    gPool8p104_pool104_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0407 : BasePool := (.leaf ⟨((827, -2020, 9764), (9580,
    -2555, -1340), (2764, 9460,
    1723)), 1, 3, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0408 : BasePool := (.leaf ⟨((-5837, 6640, -4684),
    (-400,
    -5995, -8000), (-8116, -4480,
    3763)), 2, 3, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0409 : BasePool := (.node gPool8p104_pool104_part_0407
    gPool8p104_pool104_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0410 : BasePool := (.node gPool8p104_pool104_part_0406
    gPool8p104_pool104_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0411 : BasePool := (.node gPool8p104_pool104_part_0403
    gPool8p104_pool104_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0412 : BasePool := (.node gPool8p104_pool104_part_0396
    gPool8p104_pool104_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0413 : BasePool := (.leaf ⟨((-3853, -496, 9220),
    (-7504,
    -5653, -3440), (5380, -8240, 1805)), 2, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0414 : BasePool := (.leaf ⟨((-493, 6824, 7300), (1624,
    -7157,
    6800), (9860, 1520, -755)), 2, 4, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0415 : BasePool := (.node gPool8p104_pool104_part_0413
    gPool8p104_pool104_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0416 : BasePool := (.leaf ⟨((3947, -8896, 2320), (8704,
    2803,
    -4060), (2960, 3620, 8845)), 2, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0417 : BasePool := (.leaf ⟨((-6349, 7340, -2432),
    (-5932,
    -2605, 7624),
    (4960, 6280, 6005)), 2, 2, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0418 : BasePool := (.node gPool8p104_pool104_part_0416
    gPool8p104_pool104_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0419 : BasePool := (.node gPool8p104_pool104_part_0415
    gPool8p104_pool104_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0420 : BasePool := (.leaf ⟨((6131, 1408, 7780), (-1760,
    -9355,
    3080), (7708, -3256, -5485)), 4, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0421 : BasePool := (.leaf ⟨((4599, -8682, 1890),
    (-5982,
    -4599,
    -6570), (6570, 1890, -7305)), 0, 4, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0422 : BasePool := (.node gPool8p104_pool104_part_0420
    gPool8p104_pool104_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0423 : BasePool := (.leaf ⟨((-5243, 3700, 7676),
    (-7780,
    -5755, -2540), (3476, -7300, 5893)), 2, 2, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0424 : BasePool := (.leaf ⟨((-8683, 4880, -944),
    (-3920,
    -5555, 7340), (3056, 6740, 6733)), 2, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0425 : BasePool := (.node gPool8p104_pool104_part_0423
    gPool8p104_pool104_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0426 : BasePool := (.node gPool8p104_pool104_part_0422
    gPool8p104_pool104_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0427 : BasePool := (.node gPool8p104_pool104_part_0419
    gPool8p104_pool104_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0428 : BasePool := (.leaf ⟨((-5509,
    8060, 2188), (-6388, -5755, 5116), (5380, 1420, 8315)), 2, 2, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0429 : BasePool := (.leaf ⟨((-9139, 400,
    4052), (-3952, 1525, -9064), (-980, -9880, -1235)), 3, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0430 : BasePool := (.node gPool8p104_pool104_part_0428
    gPool8p104_pool104_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0431 : BasePool := (.leaf ⟨((8173,
    -5764, 280), (-5636, -8077, -1760), (1240, 1280, -9845)), 3, 4, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0432 : BasePool := (.leaf ⟨((3205, 7916,
    5212), (-2020, -4805, 8540), (9260, -3788, 59)), 3, 6, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0433 : BasePool := (.node gPool8p104_pool104_part_0431
    gPool8p104_pool104_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0434 : BasePool := (.node gPool8p104_pool104_part_0430
    gPool8p104_pool104_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0435 : BasePool := (.leaf ⟨((-5683, -8180, -944),
    (5900,
    -3245, -7400), (5744, -4760, 6667)), 4, 2, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0436 : BasePool := (.leaf ⟨((-4499, -8540, -2632),
    (-8932,
    4205, 1624), (-280, 3080, -9515)), 2, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0437 : BasePool := (.node gPool8p104_pool104_part_0435
    gPool8p104_pool104_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0438 : BasePool := (.leaf ⟨((2797, -9020, -3304),
    (9220,
    1555, 3560), (-2696, -4040, 8747)), 2, 2, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0439 : BasePool := (.leaf ⟨((4165, 6356, -6508), (6820,
    2555, 6860), (6020, -7292, -3269)), 4, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0440 : BasePool := (.node gPool8p104_pool104_part_0438
    gPool8p104_pool104_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0441 : BasePool := (.node gPool8p104_pool104_part_0437
    gPool8p104_pool104_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0442 : BasePool := (.node gPool8p104_pool104_part_0434
    gPool8p104_pool104_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0443 : BasePool := (.node gPool8p104_pool104_part_0427
    gPool8p104_pool104_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0444 : BasePool := (.node gPool8p104_pool104_part_0412
    gPool8p104_pool104_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0445 : BasePool := (.leaf ⟨((-371, -6128, -7900),
    (5680,
    -6635, 4880), (-8228,
    -4304, 3725)), 2, 1, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0446 : BasePool := (.leaf ⟨((8845, 4060, -2320), (2780,
    -8557, -4376), (-3760, 3224,
    -8693)), 2, 5, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0447 : BasePool := (.node gPool8p104_pool104_part_0445
    gPool8p104_pool104_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0448 : BasePool := (.leaf ⟨((5075, -7880, -3500),
    (-8584,
    -4235, -2912), (812,
    4480, -8909)), 4, 2, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0449 : BasePool := (.leaf ⟨((-5771, 8072, -1280),
    (8120,
    5485, -2020), (-928,
    -2204, -9715)), 3, 1, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0450 : BasePool := (.node gPool8p104_pool104_part_0448
    gPool8p104_pool104_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0451 : BasePool := (.node gPool8p104_pool104_part_0447
    gPool8p104_pool104_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0452 : BasePool := (.leaf ⟨((7085, 3016, 6388), (-4280,
    -5365,
    7280), (5620, -7888, -2509)), 4, 5, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0453 : BasePool := (.leaf ⟨((2885, -7676, -5732),
    (4180,
    6395,
    -6460), (8620, -532, 5051)), 4, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0454 : BasePool := (.node gPool8p104_pool104_part_0452
    gPool8p104_pool104_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0455 : BasePool := (.leaf ⟨((3115, -6920, 6520), (3112,
    -5741, -7580), (8984, 4388, 365)), 1, 4, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0456 : BasePool := (.leaf ⟨((1555, -6404, 7528),
    (-9220,
    1805,
    3440), (-3560, -7472, -5621)), 1, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0457 : BasePool := (.node gPool8p104_pool104_part_0455
    gPool8p104_pool104_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0458 : BasePool := (.node gPool8p104_pool104_part_0454
    gPool8p104_pool104_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0459 : BasePool := (.node gPool8p104_pool104_part_0451
    gPool8p104_pool104_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0460 : BasePool := (.leaf ⟨((-7405, 5380,
    -4040), (1660, 7283, 6656), (6520, 4256, -6283)), 4, 6, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0461 : BasePool := (.leaf ⟨((5125, -4292, 7444),
    (-1900, -9019, -3892), (8380, 580, -5435)), 1, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0462 : BasePool := (.node gPool8p104_pool104_part_0460
    gPool8p104_pool104_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0463 : BasePool := (.leaf ⟨((7301, 6500, 2132),
    (-2132, 5125, -8324), (-6500, 5620, 5125)), 1, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0464 : BasePool := (.leaf ⟨((-3947, 2960, 8704),
    (-2320, 8845, -4060), (-8896, -3620, -2803)), 3, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0465 : BasePool := (.node gPool8p104_pool104_part_0463
    gPool8p104_pool104_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0466 : BasePool := (.node gPool8p104_pool104_part_0462
    gPool8p104_pool104_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0467 : BasePool := (.leaf ⟨((8315,
    4420, 3380), (-5356, 8005, 2708), (-1508, -4060, 9019)), 3, 3, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0468 : BasePool := (.leaf ⟨((205, -1708,
    9856), (9940, -1069, -392), (1120, 9800, 1675)), 3, 5, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0469 : BasePool := (.node gPool8p104_pool104_part_0467
    gPool8p104_pool104_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0470 : BasePool := (.leaf ⟨((-4805,
    -6076, -6332), (-5620, 7675, -3100), (6740, 2068, -7099)), 3, 6, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0471 : BasePool := (.leaf ⟨((-1165, 580,
    9920), (-7108, 6931, -1240), (-6944, -7192, -395)), 3, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0472 : BasePool := (.node gPool8p104_pool104_part_0470
    gPool8p104_pool104_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0473 : BasePool := (.node gPool8p104_pool104_part_0469
    gPool8p104_pool104_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0474 : BasePool := (.node gPool8p104_pool104_part_0466
    gPool8p104_pool104_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0475 : BasePool := (.node gPool8p104_pool104_part_0459
    gPool8p104_pool104_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0476 : BasePool := (.leaf ⟨((-1915, -20, -9820),
    (-9404,
    2885, 1828), (2828, 9580, -571)), 3, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0477 : BasePool := (.leaf ⟨((-685, -3112, -9484),
    (-9880,
    -1141, 1088), (-1420, 9440, -2995)), 1, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0478 : BasePool := (.node gPool8p104_pool104_part_0476
    gPool8p104_pool104_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0479 : BasePool := (.leaf ⟨((8683, -3056, 3920), (944,
    -6733, -7340), (4880, 6740, -5555)), 2, 1, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0480 : BasePool := (.leaf ⟨((5893, -7676, 2540),
    (-3476,
    -5243, -7780), (7300, 3700, -5755)), 2, 1, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0481 : BasePool := (.node gPool8p104_pool104_part_0479
    gPool8p104_pool104_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0482 : BasePool := (.node gPool8p104_pool104_part_0478
    gPool8p104_pool104_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0483 : BasePool := (.leaf ⟨((8051, 3968, 4420), (-4960,
    395, 8680), (3268, -9176, 2285)), 2, 1, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0484 : BasePool := (.leaf ⟨((-9325, -2012, -3016),
    (-3100,
    109, 9512), (-1880, 9800, -725)), 3, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0485 : BasePool := (.node gPool8p104_pool104_part_0483
    gPool8p104_pool104_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0486 : BasePool := (.leaf ⟨((4595, 2332, -8576), (2660,
    8851, 3832), (8480, -4040, 3445)), 4, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0487 : BasePool := (.leaf ⟨((2005, 200, 9800), (-5720,
    8147, 1004), (-7960, -5804, 1747)), 4, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0488 : BasePool := (.node gPool8p104_pool104_part_0486
    gPool8p104_pool104_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0489 : BasePool := (.node gPool8p104_pool104_part_0485
    gPool8p104_pool104_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0490 : BasePool := (.node gPool8p104_pool104_part_0482
    gPool8p104_pool104_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0491 : BasePool := (.leaf ⟨((-83, -1100, -9944),
    (-9460,
    3245, -280), (3256, 9400, -1067)),
    1, 2, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0492 : BasePool := (.leaf ⟨((6355, 2488, -7316), (6040,
    4309, 6712), (4820, -8680, 1235)), 1, 5, 3,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0493 : BasePool := (.node gPool8p104_pool104_part_0491
    gPool8p104_pool104_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0494 : BasePool := (.leaf ⟨((-83, 3256, -9460), (-9944,
    -1067, -280), (-1100, 9400, 3245)), 2, 1,
    13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0495 : BasePool := (.leaf ⟨((3629, -7720, -5228),
    (-9128,
    -4085, -304), (-1900, 4880, -8525)), 2, 2, 2,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0496 : BasePool := (.node gPool8p104_pool104_part_0494
    gPool8p104_pool104_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0497 : BasePool := (.node gPool8p104_pool104_part_0493
    gPool8p104_pool104_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0498 : BasePool := (.leaf ⟨((-493, 7300, 6824), (9860,
    -755, 1520), (1624, 6800, -7157)), 3,
    3, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0499 : BasePool := (.leaf ⟨((8627, -5036, 560), (1364,
    3373, 9320), (-4880, -7960, 3595)), 3, 4, 12,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0500 : BasePool := (.node gPool8p104_pool104_part_0498
    gPool8p104_pool104_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0501 : BasePool := (.leaf ⟨((2995, -1420, 9440),
    (-3700,
    -9293, -224), (8800, -3424, -3307)), 4, 5,
    8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0502 : BasePool := (.leaf ⟨((-5125, -284, -8588),
    (-5620,
    7675, 3100), (6500, 6412, -4091)), 4, 6, 4,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0503 : BasePool := (.node gPool8p104_pool104_part_0501
    gPool8p104_pool104_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0504 : BasePool := (.node gPool8p104_pool104_part_0500
    gPool8p104_pool104_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0505 : BasePool := (.node gPool8p104_pool104_part_0497
    gPool8p104_pool104_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0506 : BasePool := (.node gPool8p104_pool104_part_0490
    gPool8p104_pool104_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0507 : BasePool := (.node gPool8p104_pool104_part_0475
    gPool8p104_pool104_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0508 : BasePool := (.node gPool8p104_pool104_part_0444
    gPool8p104_pool104_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0509 : BasePool := (.node gPool8p104_pool104_part_0381
    gPool8p104_pool104_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p104_pool104_part_0510 : BasePool := (.node gPool8p104_pool104_part_0254
    gPool8p104_pool104_part_0509)

/-- Generated certificate root. -/
noncomputable def pool104 : BasePool := gPool8p104_pool104_part_0510

theorem pool104_ok : poolValid 23 29 dirs23 dirs29 pool104 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
