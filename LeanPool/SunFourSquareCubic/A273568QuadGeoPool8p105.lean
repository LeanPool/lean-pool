/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p105 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool105` for the quad geo pool8p105 case. -/
noncomputable abbrev gPool8p105_pool105Part0000 : BasePool := (.leaf ⟨((5365, -3256, -7792),
    (8120,
    4525, 3700), (2320, -8308, 5069)), 4, 6, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0001 : BasePool := (.leaf ⟨((8339, 1400, 5348), (-3752,
    -5675,
    7336), (4060, -8120, -4205)), 1, 3, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0002 : BasePool := (.node gPool8p105_pool105Part0000
    gPool8p105_pool105Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0003 : BasePool := (.leaf ⟨((5995, 8000, 400), (-5120,
    3443,
    7876), (6160, -4924, 6157)), 3, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0004 : BasePool := (.leaf ⟨((6899, -1280, 7132), (7168,
    -235, -6976),
    (1060, 9920, 755)), 4, 2, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0005 : BasePool := (.node gPool8p105_pool105Part0003
    gPool8p105_pool105Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0006 : BasePool := (.node gPool8p105_pool105Part0002
    gPool8p105_pool105Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0007 : BasePool := (.leaf ⟨((9811, -1352, 1420), (1960,
    6955,
    -6920), (-52, 7064, 7085)), 1, 1, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0008 : BasePool := (.leaf ⟨((9811, -1420, -1352), (-52,
    -7085, 7064),
    (-1960, -6920, -6955)), 3, 2, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0009 : BasePool := (.node gPool8p105_pool105Part0007
    gPool8p105_pool105Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0010 : BasePool := (.leaf ⟨((-1235, 8680, 4820),
    (-5144,
    3595,
    -7792), (-8492, -3440, 4019)), 2, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0011 : BasePool := (.leaf ⟨((-245, 7480, -6640), (-200,
    6637, 7484),
    (10000, 316, -13)), 2, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0012 : BasePool := (.node gPool8p105_pool105Part0010
    gPool8p105_pool105Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0013 : BasePool := (.node gPool8p105_pool105Part0009
    gPool8p105_pool105Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0014 : BasePool := (.node gPool8p105_pool105Part0006
    gPool8p105_pool105Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0015 : BasePool := (.leaf ⟨((-9325, 3100, 1880),
    (-2012, -109, -9800), (-3016, -9512, 725)), 3, 4, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0016 : BasePool := (.leaf ⟨((9227, -2600, -2864),
    (1240, 9005, -4180), (3664, 3500, 8627)), 4, 2, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0017 : BasePool := (.node gPool8p105_pool105Part0015
    gPool8p105_pool105Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0018 : BasePool := (.leaf ⟨((2885, -8516,
    -4388), (9580, 2555, 1340), (-20, -4588, 8891)), 4, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0019 : BasePool := (.leaf ⟨((4165, -6508, 6356),
    (6020, -3269, -7292), (6820, 6860, 2555)), 4, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0020 : BasePool := (.node gPool8p105_pool105Part0018
    gPool8p105_pool105Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0021 : BasePool := (.node gPool8p105_pool105Part0017
    gPool8p105_pool105Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0022 : BasePool := (.leaf ⟨((5075,
    -8584, -812), (3880, 3115, -8680), (7700, 4088, 4909)), 2, 5, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0023 : BasePool := (.leaf ⟨((-3461, -5300,
    -7748), (-5852, 7675, -2636), (7340, 3620, -5755)), 1, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0024 : BasePool := (.node gPool8p105_pool105Part0022
    gPool8p105_pool105Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0025 : BasePool := (.leaf ⟨((-3595,
    -7120, 6040), (3440, -7027, -6236), (8680, -164, 4973)), 2, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0026 : BasePool := (.leaf ⟨((235, 1280,
    -9920), (-8704, 4915, 428), (4928, 8620, 1229)), 3, 2, 24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0027 : BasePool := (.node gPool8p105_pool105Part0025
    gPool8p105_pool105Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0028 : BasePool := (.node gPool8p105_pool105Part0024
    gPool8p105_pool105Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0029 : BasePool := (.node gPool8p105_pool105Part0021
    gPool8p105_pool105Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0030 : BasePool := (.node gPool8p105_pool105Part0014
    gPool8p105_pool105Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0031 : BasePool := (.leaf ⟨((5845, -40, -8120), (7880,
    -2387, 5684), (-1960, -9716, -1363)), 3, 5, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0032 : BasePool := (.leaf ⟨((1595, -2204, -9628),
    (-6380,
    -7675, 700), (-7540, 6028, -2629)), 3, 6, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0033 : BasePool := (.node gPool8p105_pool105Part0031
    gPool8p105_pool105Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0034 : BasePool := (.leaf ⟨((-8203, 2960, -4904),
    (-3280,
    4595, 8260), (4696, 8380, -2797)), 2, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0035 : BasePool := (.leaf ⟨((-1019, -1100, 9892),
    (-508,
    -9925, -1156), (9940, -620, 955)), 1, 3, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0036 : BasePool := (.node gPool8p105_pool105Part0034
    gPool8p105_pool105Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0037 : BasePool := (.node gPool8p105_pool105Part0033
    gPool8p105_pool105Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0038 : BasePool := (.leaf ⟨((-5587, -1880, -8084),
    (-1880,
    -9205, 3440), (-8084, 3440, 4787)), 4,
    3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0039 : BasePool := (.leaf ⟨((4781, 392, -8780), (7880,
    4235, 4480), (3892, -9056, 1715)), 2, 4, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0040 : BasePool := (.node gPool8p105_pool105Part0038
    gPool8p105_pool105Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0041 : BasePool := (.leaf ⟨((-371, -7900, -6128),
    (8228,
    -3725, 4304), (-5680, -4880, 6635)), 3, 2,
    16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0042 : BasePool := (.leaf ⟨((2059, 5288, -8240),
    (-5800,
    -6125, -5380), (-7888, 5884, 1805)), 3, 4, 16,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0043 : BasePool := (.node gPool8p105_pool105Part0041
    gPool8p105_pool105Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0044 : BasePool := (.node gPool8p105_pool105Part0040
    gPool8p105_pool105Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0045 : BasePool := (.node gPool8p105_pool105Part0037
    gPool8p105_pool105Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0046 : BasePool := (.leaf ⟨((5837, 400, 8116), (-6640,
    5995, 4480), (-4684, -8000,
    3763)), 4, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0047 : BasePool := (.leaf ⟨((-7829, 6128, 1120), (4880,
    4915, 7220), (3872, 6196, -6835)),
    3, 1, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0048 : BasePool := (.node gPool8p105_pool105Part0046
    gPool8p105_pool105Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0049 : BasePool := (.leaf ⟨((2605, 4360, 8620), (-8408,
    5419, -200), (-4756, -7192,
    5075)), 1, 4, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0050 : BasePool := (.leaf ⟨((-8627, 4180, 2864),
    (-3500,
    -9005, 2600), (3664, 1240,
    9227)), 2, 2, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0051 : BasePool := (.node gPool8p105_pool105Part0049
    gPool8p105_pool105Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0052 : BasePool := (.node gPool8p105_pool105Part0048
    gPool8p105_pool105Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0053 : BasePool := (.leaf ⟨((4525, 8600, -2380), (7832,
    -2549, 5680),
    (4276, -4432, -7885)), 4, 1, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0054 : BasePool := (.leaf ⟨((-9325, 2776, 2332), (1880,
    9205, -3440),
    (-3100, -2768, -9101)), 4, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0055 : BasePool := (.node gPool8p105_pool105Part0053
    gPool8p105_pool105Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0056 : BasePool := (.leaf ⟨((-6587, -5684, -4940),
    (-6916,
    7163,
    980), (2980, 4060, -8645)), 1, 4, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0057 : BasePool := (.leaf ⟨((-9395, -1516, 3088), (20,
    -9005, -4360),
    (3440, -4088, 8459)), 3, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0058 : BasePool := (.node gPool8p105_pool105Part0056
    gPool8p105_pool105Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0059 : BasePool := (.node gPool8p105_pool105Part0055
    gPool8p105_pool105Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0060 : BasePool := (.node gPool8p105_pool105Part0052
    gPool8p105_pool105Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0061 : BasePool := (.node gPool8p105_pool105Part0045
    gPool8p105_pool105Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0062 : BasePool := (.node gPool8p105_pool105Part0030
    gPool8p105_pool105Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0063 : BasePool := (.leaf ⟨((-245,
    9040, -4280), (-2992, 4019, 8660), (9544, 1492, 2605)), 1, 1, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0064 : BasePool := (.leaf ⟨((5947, 6460,
    4796), (-6860, 955, 7220), (4204, -7580, 4997)), 2, 2, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0065 : BasePool := (.node gPool8p105_pool105Part0063
    gPool8p105_pool105Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0066 : BasePool := (.leaf ⟨((4595, 8380,
    2960), (-8260, 2797, 4904), (3280, -4696, 8203)), 3, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0067 : BasePool := (.leaf ⟨((4147, 6380, -6496),
    (1940, 6355, 7480), (8896, -4360, 1397)), 4, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0068 : BasePool := (.node gPool8p105_pool105Part0066
    gPool8p105_pool105Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0069 : BasePool := (.node gPool8p105_pool105Part0065
    gPool8p105_pool105Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0070 : BasePool := (.leaf ⟨((9811, -1420,
    1352), (-52, -7085, -7064), (1960, 6920, -6955)), 4, 3, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0071 : BasePool := (.leaf ⟨((-9395, 3088, 1516),
    (3440, 8459, 4088), (-20, 4360, -9005)), 1, 6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0072 : BasePool := (.node gPool8p105_pool105Part0070
    gPool8p105_pool105Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0073 : BasePool := (.leaf ⟨((1165, -8252, 5536),
    (-5180, -5261, -6752), (8480, -2080, -4885)), 1, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0074 : BasePool := (.leaf ⟨((-4499, 8932, -280),
    (-8540, -4205, 3080), (2632, 1624, 9515)), 2, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0075 : BasePool := (.node gPool8p105_pool105Part0073
    gPool8p105_pool105Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0076 : BasePool := (.node gPool8p105_pool105Part0072
    gPool8p105_pool105Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0077 : BasePool := (.node gPool8p105_pool105Part0069
    gPool8p105_pool105Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0078 : BasePool := (.leaf ⟨((-9965, 680, 580), (56,
    6955,
    -7192), (-892, -7160, -6931)), 3, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0079 : BasePool := (.leaf ⟨((-6587,
    4940, -5684), (-2980, -8645, -4060), (-6916, -980, 7163)), 3, 3, 22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0080 : BasePool := (.node gPool8p105_pool105Part0078
    gPool8p105_pool105Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0081 : BasePool := (.leaf ⟨((9979, 428, 580), (-700,
    7675,
    6380), (-172, -6404, 7685)), 3, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0082 : BasePool := (.leaf ⟨((5125,
    -7444, -4292), (-8380, -5435, -580), (-1900, 3892, -9019)), 3, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0083 : BasePool := (.node gPool8p105_pool105Part0081
    gPool8p105_pool105Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0084 : BasePool := (.node gPool8p105_pool105Part0080
    gPool8p105_pool105Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0085 : BasePool := (.leaf ⟨((-83, -3256, -9460), (9944,
    -1067, 280), (-1100, -9400, 3245)), 4, 4, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0086 : BasePool := (.leaf ⟨((-8581, 3940, 3308),
    (-2092,
    3205, -9244), (-4700, -8620, -1925)), 3, 3, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0087 : BasePool := (.node gPool8p105_pool105Part0085
    gPool8p105_pool105Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0088 : BasePool := (.leaf ⟨((1421, 9860, -928), (-8572,
    755, -5104), (-4960, 1520, 8555)), 1, 3, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0089 : BasePool := (.leaf ⟨((-1555, -2180, 9640),
    (-2684,
    9485, 1712), (-9512, -2320, -2059)), 4, 3, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0090 : BasePool := (.node gPool8p105_pool105Part0088
    gPool8p105_pool105Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0091 : BasePool := (.node gPool8p105_pool105Part0087
    gPool8p105_pool105Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0092 : BasePool := (.node gPool8p105_pool105Part0084
    gPool8p105_pool105Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0093 : BasePool := (.node gPool8p105_pool105Part0077
    gPool8p105_pool105Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0094 : BasePool := (.leaf ⟨((371, -8228, 5680), (7900,
    3725, 4880), (-6128, 4304, 6635)), 4,
    4, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0095 : BasePool := (.leaf ⟨((-6413, 2384, 7300),
    (-6416,
    3563, -6800), (-4220, -9040, -755)), 3, 4,
    22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0096 : BasePool := (.node gPool8p105_pool105Part0094
    gPool8p105_pool105Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0097 : BasePool := (.leaf ⟨((-1019, 1100, -9892), (508,
    -9925, -1156), (-9940, -620, 955)), 4,
    2, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0098 : BasePool := (.leaf ⟨((-955, 1660, -9820),
    (-2188,
    -9659, -1420), (-9716, 2012, 1285)), 3, 1,
    18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0099 : BasePool := (.node gPool8p105_pool105Part0097
    gPool8p105_pool105Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0100 : BasePool := (.node gPool8p105_pool105Part0096
    gPool8p105_pool105Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0101 : BasePool := (.leaf ⟨((7099, 6740, -2068),
    (-6332,
    4805, -6076), (-3100, 5620,
    7675)), 4, 2, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0102 : BasePool := (.leaf ⟨((4211, 2020, 8848), (7652,
    -6035, -2264), (4880, 7720, -4085)),
    4, 2, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0103 : BasePool := (.node gPool8p105_pool105Part0101
    gPool8p105_pool105Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0104 : BasePool := (.leaf ⟨((5741, -6920, -4388),
    (-3112,
    3115, -8984), (7580, 6520,
    -365)), 4, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0105 : BasePool := (.leaf ⟨((8837, 2884, 3700), (4684,
    -4987, -7300), (-260, 8180, -5755)),
    4, 4, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0106 : BasePool := (.node gPool8p105_pool105Part0104
    gPool8p105_pool105Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0107 : BasePool := (.node gPool8p105_pool105Part0103
    gPool8p105_pool105Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0108 : BasePool := (.node gPool8p105_pool105Part0100
    gPool8p105_pool105Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0109 : BasePool := (.leaf ⟨((-3205, 4532, -8324),
    (-6140,
    5701, 5468),
    (7220, 6860, 955)), 2, 5, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0110 : BasePool := (.leaf ⟨((-307, 9040, -4276),
    (-10000,
    -245, 200), (76,
    4280, 9043)), 3, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0111 : BasePool := (.node gPool8p105_pool105Part0109
    gPool8p105_pool105Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0112 : BasePool := (.leaf ⟨((-9331, -3280, 1508),
    (-2992,
    9365, 1856),
    (-2020, 1280, -9715)), 1, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0113 : BasePool := (.leaf ⟨((-6835, 7280, 620), (6448,
    5611, 5200), (3436,
    3952, -8525)), 1, 4, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0114 : BasePool := (.node gPool8p105_pool105Part0112
    gPool8p105_pool105Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0115 : BasePool := (.node gPool8p105_pool105Part0111
    gPool8p105_pool105Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0116 : BasePool := (.leaf ⟨((4235, 2912, 8584), (4480,
    -8909, 812),
    (7880, 3500, -5075)), 2, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0117 : BasePool := (.leaf ⟨((5965, 8032, -76), (-3520,
    2699, 8968), (7220,
    -5320, 4435)), 2, 6, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0118 : BasePool := (.node gPool8p105_pool105Part0116
    gPool8p105_pool105Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0119 : BasePool := (.leaf ⟨((-9395, 2320, 2540), (3440,
    6293, 6976), (20,
    7424, -6707)), 2, 6, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0120 : BasePool := (.leaf ⟨((-8051, 3632, -4700),
    (-2320,
    5365, 8120), (5468, 7624,
    -3475)), 3, 1, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0121 : BasePool := (.node gPool8p105_pool105Part0119
    gPool8p105_pool105Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0122 : BasePool := (.node gPool8p105_pool105Part0118
    gPool8p105_pool105Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0123 : BasePool := (.node gPool8p105_pool105Part0115
    gPool8p105_pool105Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0124 : BasePool := (.node gPool8p105_pool105Part0108
    gPool8p105_pool105Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0125 : BasePool := (.node gPool8p105_pool105Part0093
    gPool8p105_pool105Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0126 : BasePool := (.node gPool8p105_pool105Part0062
    gPool8p105_pool105Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0127 : BasePool := (.leaf ⟨((-3115, -1064,
    -9448), (5320, 8045, -2660), (7880, -5852, -1939)), 3, 6, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0128 : BasePool := (.leaf ⟨((5069, -8308,
    -2320), (-3700, -4525, 8120), (-7792, -3256, -5365)), 1, 1, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0129 : BasePool := (.node gPool8p105_pool105Part0127
    gPool8p105_pool105Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0130 : BasePool := (.leaf ⟨((-6469,
    -2092, 7340), (2780, 8315, 4820), (-7108, 5156, -4795)), 1, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0131 : BasePool := (.leaf ⟨((1805, -9820,
    -640), (8284, 1165, 5488), (-5312, -1520, 8341)), 1, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0132 : BasePool := (.node gPool8p105_pool105Part0130
    gPool8p105_pool105Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0133 : BasePool := (.node gPool8p105_pool105Part0129
    gPool8p105_pool105Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0134 : BasePool := (.leaf ⟨((7885,
    4276, 4432), (-2380, -4525, 8600), (5680, -7832, -2549)), 1, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0135 : BasePool := (.leaf ⟨((8821, 872,
    -4640), (680, -9965, -580), (-4672, 196, -8845)), 3, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0136 : BasePool := (.node gPool8p105_pool105Part0134
    gPool8p105_pool105Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0137 : BasePool := (.leaf ⟨((2699, -8968,
    -3520), (-5320, -4435, 7220), (-8032, -76, -5965)), 1, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0138 : BasePool := (.leaf ⟨((-6349, -7732, 80),
    (7220, -5965, -3520), (2768, -2176, 9365)), 1, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0139 : BasePool := (.node gPool8p105_pool105Part0137
    gPool8p105_pool105Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0140 : BasePool := (.node gPool8p105_pool105Part0136
    gPool8p105_pool105Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0141 : BasePool := (.node gPool8p105_pool105Part0133
    gPool8p105_pool105Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0142 : BasePool := (.leaf ⟨((7301, 6820, -532), (-4468,
    4165, -7924), (-5180, 6020, 6085)), 3, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0143 : BasePool := (.leaf ⟨((-629, 8480, 5272), (9472,
    -1165, 3004), (3160, 5180, -7955)), 3, 3, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0144 : BasePool := (.node gPool8p105_pool105Part0142
    gPool8p105_pool105Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0145 : BasePool := (.leaf ⟨((2885, -8516, 4388), (9580,
    2555, -1340), (20, 4588, 8891)), 3, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0146 : BasePool := (.leaf ⟨((-2957,
    6020, 7424), (4220, 7795, -4640), (-8576, 1760, -4843)), 4, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0147 : BasePool := (.node gPool8p105_pool105Part0145
    gPool8p105_pool105Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0148 : BasePool := (.node gPool8p105_pool105Part0144
    gPool8p105_pool105Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0149 : BasePool := (.leaf ⟨((-7795, -4640, 4220),
    (6272,
    -5771, 5240), (4, 6728, 7405)), 3, 4, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0150 : BasePool := (.leaf ⟨((7445,
    -4960, -4480), (-6560, -6707, -3476), (-1280, 5524, -8243)), 1, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0151 : BasePool := (.node gPool8p105_pool105Part0149
    gPool8p105_pool105Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0152 : BasePool := (.leaf ⟨((2555, -9580, 1340), (8516,
    2885, 4388), (-4588, 20, 8891)), 1, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0153 : BasePool := (.leaf ⟨((-5653,
    8240, -496), (3440, 1805, -9220), (-7504, -5380, -3853)), 1, 3, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0154 : BasePool := (.node gPool8p105_pool105Part0152
    gPool8p105_pool105Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0155 : BasePool := (.node gPool8p105_pool105Part0151
    gPool8p105_pool105Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0156 : BasePool := (.node gPool8p105_pool105Part0148
    gPool8p105_pool105Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0157 : BasePool := (.node gPool8p105_pool105Part0141
    gPool8p105_pool105Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0158 : BasePool := (.leaf ⟨((-8851, -4040, -2332),
    (-3832,
    3445, 8576), (-2660, 8480, -4595)), 3,
    3, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0159 : BasePool := (.leaf ⟨((-1291, 9040, -4088),
    (-8912,
    755, 4484), (4360, 4220, 7955)), 4, 2, 18,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0160 : BasePool := (.node gPool8p105_pool105Part0158
    gPool8p105_pool105Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0161 : BasePool := (.leaf ⟨((6131, -4292, 6640), (1340,
    8845, 4480), (-7792, -1856, 5995)), 4, 1,
    20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0162 : BasePool := (.leaf ⟨((5365, 7280, 4280), (-5104,
    6835, -5228), (-6728, 620, 7379)), 4, 3, 5,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0163 : BasePool := (.node gPool8p105_pool105Part0161
    gPool8p105_pool105Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0164 : BasePool := (.node gPool8p105_pool105Part0160
    gPool8p105_pool105Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0165 : BasePool := (.leaf ⟨((3205, 7916, -5212),
    (-2020,
    -4805, -8540), (-9260, 3788, 59)),
    4, 5, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0166 : BasePool := (.leaf ⟨((-6469, -5300, 5492), (892,
    -7675, -6356), (7580, -3620, 5435)), 3, 3,
    21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0167 : BasePool := (.node gPool8p105_pool105Part0165
    gPool8p105_pool105Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0168 : BasePool := (.leaf ⟨((-5933, -440, 8044), (3080,
    -9355, 1760), (7444, 3520, 5683)), 1, 3,
    7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0169 : BasePool := (.leaf ⟨((2059, 9640, 1712), (9512,
    -1555, -2684), (-2320, 2180, -9485)), 2, 2, 6,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0170 : BasePool := (.node gPool8p105_pool105Part0168
    gPool8p105_pool105Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0171 : BasePool := (.node gPool8p105_pool105Part0167
    gPool8p105_pool105Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0172 : BasePool := (.node gPool8p105_pool105Part0164
    gPool8p105_pool105Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0173 : BasePool := (.leaf ⟨((-755, 7300, 6800), (-9860,
    493, -1624), (-1520, -6824,
    7157)), 2, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0174 : BasePool := (.leaf ⟨((-1421, -8572, -4960),
    (-9860,
    755, 1520), (-928, 5104, -8555)),
    4, 4, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0175 : BasePool := (.node gPool8p105_pool105Part0173
    gPool8p105_pool105Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0176 : BasePool := (.leaf ⟨((1805, 3440, 9220), (7472,
    5621, -3560), (-6404, 7528, -1555)),
    2, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0177 : BasePool := (.leaf ⟨((4795, -5156, -7108),
    (-4820,
    -8315, 2780), (-7340, 2092, -6469)), 2,
    5, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0178 : BasePool := (.node gPool8p105_pool105Part0176
    gPool8p105_pool105Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0179 : BasePool := (.node gPool8p105_pool105Part0175
    gPool8p105_pool105Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0180 : BasePool := (.leaf ⟨((3205, 6140, 7220), (-9260,
    3653, 1004), (-2020, -7004,
    6853)), 4, 5, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0181 : BasePool := (.leaf ⟨((1709, 9320, 3212), (8312,
    -3115, 4616), (5300, 1880, -8275)),
    1, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0182 : BasePool := (.node gPool8p105_pool105Part0180
    gPool8p105_pool105Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0183 : BasePool := (.leaf ⟨((-493, 6824, -7300), (1624,
    -7157, -6800), (-9860, -1520,
    -755)), 1, 4, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0184 : BasePool := (.leaf ⟨((-6805, 4640, 5680), (6752,
    6989, 2380), (-2864, 5452,
    -7885)), 2, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0185 : BasePool := (.node gPool8p105_pool105Part0183
    gPool8p105_pool105Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0186 : BasePool := (.node gPool8p105_pool105Part0182
    gPool8p105_pool105Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0187 : BasePool := (.node gPool8p105_pool105Part0179
    gPool8p105_pool105Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0188 : BasePool := (.node gPool8p105_pool105Part0172
    gPool8p105_pool105Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0189 : BasePool := (.node gPool8p105_pool105Part0157
    gPool8p105_pool105Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0190 : BasePool := (.leaf ⟨((7675, -5380, 3500),
    (-4684, -965, 8788), (-4388, -8380, -3259)), 4, 2, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0191 : BasePool := (.leaf ⟨((-4085, -7120, 5720),
    (3248, -6989, -6380), (8536, -748, 5165)), 4, 4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0192 : BasePool := (.node gPool8p105_pool105Part0190
    gPool8p105_pool105Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0193 : BasePool := (.leaf ⟨((-3115, 5320,
    -7880), (-1064, 8045, 5852), (9448, 2660, -1939)), 4, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0194 : BasePool := (.leaf ⟨((-493, 7976, 6020),
    (-9976, -43, -760), (-580, -6040, 7955)), 1, 1, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0195 : BasePool := (.node gPool8p105_pool105Part0193
    gPool8p105_pool105Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0196 : BasePool := (.node gPool8p105_pool105Part0192
    gPool8p105_pool105Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0197 : BasePool := (.leaf ⟨((-9605,
    -2780, -340), (-2764, 9605, -452), (452, -340, -9989)), 2, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0198 : BasePool := (.leaf ⟨((1165, -8252,
    -5536), (-5180, -5261, 6752), (-8480, 2080, -4885)), 2, 5, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0199 : BasePool := (.node gPool8p105_pool105Part0197
    gPool8p105_pool105Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0200 : BasePool := (.leaf ⟨((3205,
    -7916, -5212), (2020, -4805, 8540), (-9260, -3788, 59)), 2, 6, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0201 : BasePool := (.leaf ⟨((3917, -4556,
    -8000), (7756, 6317, 200), (4960, -6280, 6005)), 4, 4, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0202 : BasePool := (.node gPool8p105_pool105Part0200
    gPool8p105_pool105Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0203 : BasePool := (.node gPool8p105_pool105Part0199
    gPool8p105_pool105Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0204 : BasePool := (.node gPool8p105_pool105Part0196
    gPool8p105_pool105Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0205 : BasePool := (.leaf ⟨((9461, 1352, 2960), (200,
    -9325, 3620), (3248, -3364, -8845)), 1, 4, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0206 : BasePool := (.leaf ⟨((-3115, -1624, 9368),
    (7880,
    5075, 3500), (-5320, 8468, -301)), 1, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0207 : BasePool := (.node gPool8p105_pool105Part0205
    gPool8p105_pool105Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0208 : BasePool := (.leaf ⟨((-2765, 8780, -3920),
    (3764,
    -2765, -8848), (-8848, -3920, -2539)), 3, 2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0209 : BasePool := (.leaf ⟨((6733, 6740, 3056), (-7340,
    5555, 3920), (944, -4880, 8683)), 4, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0210 : BasePool := (.node gPool8p105_pool105Part0208
    gPool8p105_pool105Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0211 : BasePool := (.node gPool8p105_pool105Part0207
    gPool8p105_pool105Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0212 : BasePool := (.leaf ⟨((1723, -1340, -9764),
    (-9460,
    2555, -2020), (2764, 9580, -827)), 1, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0213 : BasePool := (.leaf ⟨((-1069, -1708, -9800),
    (-9940,
    -205, 1120), (-392, 9856, -1675)), 2, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0214 : BasePool := (.node gPool8p105_pool105Part0212
    gPool8p105_pool105Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0215 : BasePool := (.leaf ⟨((-83, -3256, 9460), (9944,
    -1067, -280), (1100, 9400, 3245)), 3, 4, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0216 : BasePool := (.leaf ⟨((5381, 2380, -8092),
    (-8092,
    4165, -4156), (2380, 8780, 4165)), 3, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0217 : BasePool := (.node gPool8p105_pool105Part0215
    gPool8p105_pool105Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0218 : BasePool := (.node gPool8p105_pool105Part0214
    gPool8p105_pool105Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0219 : BasePool := (.node gPool8p105_pool105Part0211
    gPool8p105_pool105Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0220 : BasePool := (.node gPool8p105_pool105Part0204
    gPool8p105_pool105Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0221 : BasePool := (.leaf ⟨((-8747, 4696, -1240),
    (-2296,
    -1747, 9580), (4280, 8660, 2605)),
    2, 4, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0222 : BasePool := (.leaf ⟨((9355, -2464, -2552),
    (-3520,
    -5555, -7540), (440, 7948, -6061)), 3,
    5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0223 : BasePool := (.node gPool8p105_pool105Part0221
    gPool8p105_pool105Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0224 : BasePool := (.leaf ⟨((-6587, -7340, 1684),
    (-4700,
    5755, 6700), (-5884, 3620, -7237)),
    1, 2, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0225 : BasePool := (.leaf ⟨((-1363, -1960, 9716),
    (-8120,
    5845, 40), (-5684, -7880, -2387)), 1, 2,
    17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0226 : BasePool := (.node gPool8p105_pool105Part0224
    gPool8p105_pool105Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0227 : BasePool := (.node gPool8p105_pool105Part0223
    gPool8p105_pool105Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0228 : BasePool := (.leaf ⟨((325, -7700, -6380), (2332,
    -6149, 7540), (-9724, -1732,
    1595)), 1, 1, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0229 : BasePool := (.leaf ⟨((9715, -2320, -580), (848,
    5611, -8240), (2236, 7952, 5645)),
    4, 4, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0230 : BasePool := (.node gPool8p105_pool105Part0228
    gPool8p105_pool105Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0231 : BasePool := (.leaf ⟨((2549, -8600, 4432), (7832,
    4525, 4276), (-5680, 2380, 7885)),
    4, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0232 : BasePool := (.leaf ⟨((-1595, 8492, -5044),
    (9860,
    1669, -308), (580, -5020, -8635)), 4, 5, 1,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0233 : BasePool := (.node gPool8p105_pool105Part0231
    gPool8p105_pool105Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0234 : BasePool := (.node gPool8p105_pool105Part0230
    gPool8p105_pool105Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0235 : BasePool := (.node gPool8p105_pool105Part0227
    gPool8p105_pool105Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0236 : BasePool := (.leaf ⟨((5365, -3016, -7888),
    (-7480,
    -6035, -2780), (-3920,
    7388, -5491)), 4, 5, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0237 : BasePool := (.leaf ⟨((-2555, -2020, -9460),
    (1396,
    9605, -2428), (9572,
    -1940, -2171)), 4, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0238 : BasePool := (.node gPool8p105_pool105Part0236
    gPool8p105_pool105Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0239 : BasePool := (.leaf ⟨((-2797, -8380, -4696),
    (8260,
    -4595, 3280),
    (-4904, -2960, 8203)), 1, 2, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0240 : BasePool := (.leaf ⟨((5677, 8236, -200), (-5036,
    3277, -8000),
    (-6520, 4640, 6005)), 1, 1, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0241 : BasePool := (.node gPool8p105_pool105Part0239
    gPool8p105_pool105Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0242 : BasePool := (.node gPool8p105_pool105Part0238
    gPool8p105_pool105Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0243 : BasePool := (.leaf ⟨((-7099, 6332, -3100),
    (-6740,
    -4805, 5620), (2068, 6076, 7675)), 1, 4, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0244 : BasePool := (.leaf ⟨((-1331, -5120, -8492),
    (-8992,
    4235,
    -1144), (4180, 7480, -5165)), 1, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0245 : BasePool := (.node gPool8p105_pool105Part0243
    gPool8p105_pool105Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0246 : BasePool := (.leaf ⟨((7819, 4000, -4792),
    (-3392,
    -3725, -8644), (-5240, 8380, -1555)), 2, 3, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0247 : BasePool := (.leaf ⟨((5755, -3620, 7340), (6700,
    7237,
    -1684), (-4700, 5884, 6587)), 2, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0248 : BasePool := (.node gPool8p105_pool105Part0246
    gPool8p105_pool105Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0249 : BasePool := (.node gPool8p105_pool105Part0245
    gPool8p105_pool105Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0250 : BasePool := (.node gPool8p105_pool105Part0242
    gPool8p105_pool105Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0251 : BasePool := (.node gPool8p105_pool105Part0235
    gPool8p105_pool105Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0252 : BasePool := (.node gPool8p105_pool105Part0220
    gPool8p105_pool105Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0253 : BasePool := (.node gPool8p105_pool105Part0189
    gPool8p105_pool105Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0254 : BasePool := (.node gPool8p105_pool105Part0126
    gPool8p105_pool105Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0255 : BasePool := (.leaf ⟨((3851, -9232, -200),
    (-3280,
    -1165, -9380), (8632, 3676, -3475)), 2, 1, 20,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0256 : BasePool := (.leaf ⟨((-5573, 8236, -1100),
    (7036,
    3973, -5900), (-4420, -4060, -8005)), 1, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0257 : BasePool := (.node gPool8p105_pool105Part0255
    gPool8p105_pool105Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0258 : BasePool := (.leaf ⟨((-6469, 7340, 2092), (7108,
    4795, 5156), (2780, 4820, -8315)), 2, 3, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0259 : BasePool := (.leaf ⟨((5995, -7568, 2624), (6160,
    6451, 4532), (-5120, -1100, 8525)), 2, 6, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0260 : BasePool := (.node gPool8p105_pool105Part0258
    gPool8p105_pool105Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0261 : BasePool := (.node gPool8p105_pool105Part0257
    gPool8p105_pool105Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0262 : BasePool := (.leaf ⟨((365, 2456, 9692), (-9320,
    3595, -560), (-3620, -9008, 2419)), 1, 6,
    21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0263 : BasePool := (.leaf ⟨((571, 9820, -1828), (-2828,
    1915, 9404), (9580, -20, 2885)), 2, 3, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0264 : BasePool := (.node gPool8p105_pool105Part0262
    gPool8p105_pool105Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0265 : BasePool := (.leaf ⟨((-9101, -1520, -3868),
    (3632,
    -7435, -5624), (-2020, -6520, 7315)), 2, 2, 2,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0266 : BasePool := (.leaf ⟨((9715, -956, -2192), (580,
    -7955, 6040), (-2320, -5992, -7669)), 1, 6, 10,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0267 : BasePool := (.node gPool8p105_pool105Part0265
    gPool8p105_pool105Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0268 : BasePool := (.node gPool8p105_pool105Part0264
    gPool8p105_pool105Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0269 : BasePool := (.node gPool8p105_pool105Part0261
    gPool8p105_pool105Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0270 : BasePool := (.leaf ⟨((-5741, 5800, -5788),
    (-6712,
    725, 7384), (4700, 8120,
    3475)), 2, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0271 : BasePool := (.leaf ⟨((-8173, 5720, -764),
    (-5320,
    -6955, 4840), (2236, 4360, 8723)),
    2, 2, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0272 : BasePool := (.node gPool8p105_pool105Part0270
    gPool8p105_pool105Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0273 : BasePool := (.leaf ⟨((7085, -3016, 6388), (4280,
    -5365, -7280), (5620, 7888,
    -2509)), 2, 6, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0274 : BasePool := (.leaf ⟨((-6395, -6460, -4180),
    (532,
    5051, -8620), (7676, -5732,
    -2885)), 4, 1, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0275 : BasePool := (.node gPool8p105_pool105Part0273
    gPool8p105_pool105Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0276 : BasePool := (.node gPool8p105_pool105Part0272
    gPool8p105_pool105Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0277 : BasePool := (.leaf ⟨((-5365, 2320, -8120),
    (-944,
    9395, 3308),
    (8392, 2540, -4819)), 4, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0278 : BasePool := (.leaf ⟨((-3245, -5452, 7736),
    (-6860,
    6989, 2048),
    (-6520, -4640, -6005)), 4, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0279 : BasePool := (.node gPool8p105_pool105Part0277
    gPool8p105_pool105Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0280 : BasePool := (.leaf ⟨((-6587, -1684, 7340),
    (-5884,
    7237,
    -3620), (-4700, -6700, -5755)), 4, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0281 : BasePool := (.leaf ⟨((-6955, -4360, 5720),
    (4840,
    -8723,
    -764), (5320, 2236, 8173)), 1, 5, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0282 : BasePool := (.node gPool8p105_pool105Part0280
    gPool8p105_pool105Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0283 : BasePool := (.node gPool8p105_pool105Part0279
    gPool8p105_pool105Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0284 : BasePool := (.node gPool8p105_pool105Part0276
    gPool8p105_pool105Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0285 : BasePool := (.node gPool8p105_pool105Part0269
    gPool8p105_pool105Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0286 : BasePool := (.leaf ⟨((-9461,
    -3248, 200), (-2960, 8845, 3620), (-1352, 3364, -9325)), 2, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0287 : BasePool := (.leaf ⟨((-7493, 6124,
    2540), (-6524, -7493, -1180), (1180, -2540, 9605)), 2, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0288 : BasePool := (.node gPool8p105_pool105Part0286
    gPool8p105_pool105Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0289 : BasePool := (.leaf ⟨((2827,
    -9400, -1936), (9160, 3245, -2380), (2864, -1100, 9523)), 4, 3, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0290 : BasePool := (.leaf ⟨((6917, 3244,
    6460), (356, -9083, 4180), (7220, -2660, -6395)), 4, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0291 : BasePool := (.node gPool8p105_pool105Part0289
    gPool8p105_pool105Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0292 : BasePool := (.node gPool8p105_pool105Part0288
    gPool8p105_pool105Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0293 : BasePool := (.leaf ⟨((6931, -7108, 1240), (580,
    -1165, -9920), (7192, 6944, -395)), 3, 4, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0294 : BasePool := (.leaf ⟨((-1165, 9820, 1520), (7588,
    -109, 6520), (6416, 1912, -7435)), 3, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0295 : BasePool := (.node gPool8p105_pool105Part0293
    gPool8p105_pool105Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0296 : BasePool := (.leaf ⟨((6917, 6460, -3244),
    (-7220,
    6395, -2660), (356, 4180, 9083)), 3, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0297 : BasePool := (.leaf ⟨((4883,
    2180, -8456), (-8380, -1555, -5240), (-2456, 9640, 1067)), 2, 2, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0298 : BasePool := (.node gPool8p105_pool105Part0296
    gPool8p105_pool105Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0299 : BasePool := (.node gPool8p105_pool105Part0295
    gPool8p105_pool105Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0300 : BasePool := (.node gPool8p105_pool105Part0292
    gPool8p105_pool105Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0301 : BasePool := (.leaf ⟨((5491, 4388, 7120), (4060,
    -8845, 2320), (7312, 1616, -6635)), 3, 1, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0302 : BasePool := (.leaf ⟨((6931, 1240, 7108), (-7192,
    395, 6944), (580, -9920, 1165)), 1, 2, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0303 : BasePool := (.node gPool8p105_pool105Part0301
    gPool8p105_pool105Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0304 : BasePool := (.leaf ⟨((-8581, -3940, -3308),
    (2092,
    3205, -9244), (4700, -8620, -1925)), 2, 2, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0305 : BasePool := (.leaf ⟨((6637, 4220, -6184),
    (-6460,
    7405, -1880), (3784, 5240, 7637)), 4, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0306 : BasePool := (.node gPool8p105_pool105Part0304
    gPool8p105_pool105Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0307 : BasePool := (.node gPool8p105_pool105Part0303
    gPool8p105_pool105Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0308 : BasePool := (.leaf ⟨((-6587, -4940, 5684),
    (2980,
    -8645, -4060), (6916, -980, 7163)), 2, 2,
    19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0309 : BasePool := (.leaf ⟨((2771, 2540, 9272), (9428,
    -2605, -2104), (1880, 9320, -3115)), 1, 3, 24,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0310 : BasePool := (.node gPool8p105_pool105Part0308
    gPool8p105_pool105Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0311 : BasePool := (.leaf ⟨((4525, -7064, -5452),
    (-8120,
    -725, -5800), (3700, 7048, -6061)), 2, 5,
    12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0312 : BasePool := (.leaf ⟨((3539, 7148, -6040), (340,
    6355, 7720), (9352, -2936, 2005)), 1, 4, 21,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0313 : BasePool := (.node gPool8p105_pool105Part0311
    gPool8p105_pool105Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0314 : BasePool := (.node gPool8p105_pool105Part0310
    gPool8p105_pool105Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0315 : BasePool := (.node gPool8p105_pool105Part0307
    gPool8p105_pool105Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0316 : BasePool := (.node gPool8p105_pool105Part0300
    gPool8p105_pool105Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0317 : BasePool := (.node gPool8p105_pool105Part0285
    gPool8p105_pool105Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0318 : BasePool := (.leaf ⟨((-8467, 3256, -4220),
    (-1256,
    -8917,
    -4360), (-5180, -3160, 7955)), 4, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0319 : BasePool := (.leaf ⟨((-557, 4376, -8980),
    (-6776,
    6443, 3560),
    (7340, 6280, 2605)), 4, 4, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0320 : BasePool := (.node gPool8p105_pool105Part0318
    gPool8p105_pool105Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0321 : BasePool := (.leaf ⟨((1805, 8284, -5312),
    (-9820,
    1165, -1520),
    (-640, 5488, 8341)), 4, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0322 : BasePool := (.leaf ⟨((6149, 7700, -1732),
    (-2332,
    -325, -9724),
    (-7540, 6380, 1595)), 1, 3, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0323 : BasePool := (.node gPool8p105_pool105Part0321
    gPool8p105_pool105Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0324 : BasePool := (.node gPool8p105_pool105Part0320
    gPool8p105_pool105Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0325 : BasePool := (.leaf ⟨((-6931, 5380, 4808), (4292,
    -2285, 8744), (5800, 8120, -725)), 3, 3, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0326 : BasePool := (.leaf ⟨((-4411, 8980, -52), (7748,
    3835,
    5036), (4540, 2180, -8645)), 3, 3, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0327 : BasePool := (.node gPool8p105_pool105Part0325
    gPool8p105_pool105Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0328 : BasePool := (.leaf ⟨((5069, -2320, -8308),
    (7792,
    5365,
    3256), (3700, -8120, 4525)), 1, 2, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0329 : BasePool := (.leaf ⟨((2603, -9304, 2600), (3896,
    -1453, -9100),
    (8840, 3380, 3245)), 1, 4, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0330 : BasePool := (.node gPool8p105_pool105Part0328
    gPool8p105_pool105Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0331 : BasePool := (.node gPool8p105_pool105Part0327
    gPool8p105_pool105Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0332 : BasePool := (.node gPool8p105_pool105Part0324
    gPool8p105_pool105Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0333 : BasePool := (.leaf ⟨((6989, 6752, -2380),
    (4640, -6805, -5680), (-5452, 2864, -7885)), 1, 1, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0334 : BasePool := (.leaf ⟨((2933, 640, -9544), (9440,
    -1805, 2780), (-1544, -9820, -1133)), 3, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0335 : BasePool := (.node gPool8p105_pool105Part0333
    gPool8p105_pool105Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0336 : BasePool := (.leaf ⟨((-1459, 9460, -2912),
    (7412, 2995, 6016), (6560, -1280, -7445)), 4, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0337 : BasePool := (.leaf ⟨((4045, 8084, -4288), (8980,
    -2605, 3560), (1760, -5288, -8309)), 4, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0338 : BasePool := (.node gPool8p105_pool105Part0336
    gPool8p105_pool105Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0339 : BasePool := (.node gPool8p105_pool105Part0335
    gPool8p105_pool105Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0340 : BasePool := (.leaf ⟨((-1019, 1100,
    9892), (508, -9925, 1156), (9940, 620, 955)), 3, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0341 : BasePool := (.leaf ⟨((-8845, -1856, 4292),
    (-1120, -8075, -5800), (4540, -5608, 6931)), 3, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0342 : BasePool := (.node gPool8p105_pool105Part0340
    gPool8p105_pool105Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0343 : BasePool := (.leaf ⟨((9005, 2632, 3476),
    (1240, 6101, -7832), (-4180, 7480, 5165)), 3, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0344 : BasePool := (.leaf ⟨((5845, -4840, 6520), (7480,
    83, -6644), (3160, 8756, 3667)), 3, 6, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0345 : BasePool := (.node gPool8p105_pool105Part0343
    gPool8p105_pool105Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0346 : BasePool := (.node gPool8p105_pool105Part0342
    gPool8p105_pool105Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0347 : BasePool := (.node gPool8p105_pool105Part0339
    gPool8p105_pool105Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0348 : BasePool := (.node gPool8p105_pool105Part0332
    gPool8p105_pool105Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0349 : BasePool := (.leaf ⟨((4915, -8704, -428), (1280,
    235, 9920), (-8620, -4928, 1229)), 3, 6, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0350 : BasePool := (.leaf ⟨((-2387, 2216, 9460),
    (-8984,
    -4213, -1280), (3700, -8800, 2995)), 3, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0351 : BasePool := (.node gPool8p105_pool105Part0349
    gPool8p105_pool105Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0352 : BasePool := (.leaf ⟨((5365, -4280, 7280),
    (-6728,
    -7379, 620), (5104, -5228, -6835)), 2, 1, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0353 : BasePool := (.leaf ⟨((-1907, 9820, -176),
    (-4700,
    -755, 8800), (8624, 1760, 4757)), 1, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0354 : BasePool := (.node gPool8p105_pool105Part0352
    gPool8p105_pool105Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0355 : BasePool := (.node gPool8p105_pool105Part0351
    gPool8p105_pool105Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0356 : BasePool := (.leaf ⟨((-3475, -7624, -5468),
    (-8120,
    5365, -2320), (4700, 3632, -8051)), 2, 6, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0357 : BasePool := (.leaf ⟨((-3917, 7756, 4960),
    (-4556,
    -6317, 6280), (8000, 200, 6005)), 1, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0358 : BasePool := (.node gPool8p105_pool105Part0356
    gPool8p105_pool105Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0359 : BasePool := (.leaf ⟨((7315, 6520, -2020), (5288,
    -3541, 7720), (4316, -6712, -6035)), 2, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0360 : BasePool := (.leaf ⟨((-6413, 4220, 6416), (7300,
    755, 6800), (2384, 9040, -3563)), 4, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0361 : BasePool := (.node gPool8p105_pool105Part0359
    gPool8p105_pool105Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0362 : BasePool := (.node gPool8p105_pool105Part0358
    gPool8p105_pool105Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0363 : BasePool := (.node gPool8p105_pool105Part0355
    gPool8p105_pool105Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0364 : BasePool := (.leaf ⟨((2677, 2464, 9320), (64,
    -9677, 2540), (9640, -620, -2605)), 2, 4, 1,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0365 : BasePool := (.leaf ⟨((6989, -2380, -6752),
    (5452,
    7885, 2864), (4640, -5680, 6805)), 2, 3, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0366 : BasePool := (.node gPool8p105_pool105Part0364
    gPool8p105_pool105Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0367 : BasePool := (.leaf ⟨((7315, 2020, -6520), (4316,
    6035, 6712), (5288, -7720, 3541)), 2, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0368 : BasePool := (.leaf ⟨((-4411, -4180, 7948),
    (7652,
    2885, 5764), (-4700, 8620, 1925)), 2, 3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0369 : BasePool := (.node gPool8p105_pool105Part0367
    gPool8p105_pool105Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0370 : BasePool := (.node gPool8p105_pool105Part0366
    gPool8p105_pool105Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0371 : BasePool := (.leaf ⟨((-7637, -6184, -1880),
    (3784,
    -6637, 6460), (-5240, 4220, 7405)), 3, 4,
    7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0372 : BasePool := (.leaf ⟨((-2555, -4060, 8780),
    (6860,
    -7163, -1316), (6820, 5684, 4613)), 4, 6, 20,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0373 : BasePool := (.node gPool8p105_pool105Part0371
    gPool8p105_pool105Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0374 : BasePool := (.leaf ⟨((2603, 2600, 9304), (8840,
    3245, -3380), (-3896, 9100, -1453)), 2, 2, 20,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0375 : BasePool := (.leaf ⟨((-2803, -3620, -8896),
    (4060,
    -8845, 2320), (-8704, -2960, 3947)), 3, 3, 7,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0376 : BasePool := (.node gPool8p105_pool105Part0374
    gPool8p105_pool105Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0377 : BasePool := (.node gPool8p105_pool105Part0373
    gPool8p105_pool105Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0378 : BasePool := (.node gPool8p105_pool105Part0370
    gPool8p105_pool105Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0379 : BasePool := (.node gPool8p105_pool105Part0363
    gPool8p105_pool105Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0380 : BasePool := (.node gPool8p105_pool105Part0348
    gPool8p105_pool105Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0381 : BasePool := (.node gPool8p105_pool105Part0317
    gPool8p105_pool105Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0382 : BasePool := (.leaf ⟨((-5243, -3700, 7676),
    (7780,
    -5755, 2540), (3476, 7300, 5893)), 4, 2, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0383 : BasePool := (.leaf ⟨((-8627, -2864, -4180),
    (-3664,
    9227, 1240), (3500, 2600, -9005)), 2, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0384 : BasePool := (.node gPool8p105_pool105Part0382
    gPool8p105_pool105Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0385 : BasePool := (.leaf ⟨((2005, -6040, -7720),
    (-200,
    7853, -6196), (9800, 1396, 1453)), 4, 5, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0386 : BasePool := (.leaf ⟨((-9395, -2540, -2320),
    (-20,
    -6707,
    7424), (-3440, 6976, 6293)), 2, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0387 : BasePool := (.node gPool8p105_pool105Part0385
    gPool8p105_pool105Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0388 : BasePool := (.node gPool8p105_pool105Part0384
    gPool8p105_pool105Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0389 : BasePool := (.leaf ⟨((-9541, 1412, 2660), (2900,
    1925, 9380), (812, 9716, -2245)), 1, 1, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0390 : BasePool := (.leaf ⟨((5741, 4388, 6920), (7580,
    365,
    -6520), (-3112, 8984, -3115)), 1, 1, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0391 : BasePool := (.node gPool8p105_pool105Part0389
    gPool8p105_pool105Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0392 : BasePool := (.leaf ⟨((-1715, -4480, -8780),
    (6272,
    6379, -4480), (7604, -6272, 1715)), 3, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0393 : BasePool := (.leaf ⟨((3563, -6800, -6416),
    (-9040,
    -755, -4220), (2384, 7300, -6413)), 4, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0394 : BasePool := (.node gPool8p105_pool105Part0392
    gPool8p105_pool105Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0395 : BasePool := (.node gPool8p105_pool105Part0391
    gPool8p105_pool105Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0396 : BasePool := (.node gPool8p105_pool105Part0388
    gPool8p105_pool105Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0397 : BasePool := (.leaf ⟨((9101,
    3632, 2020), (-1520, 7435, -6520), (-3868, 5624, 7315)), 2, 4, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0398 : BasePool := (.leaf ⟨((3347, -9404,
    680), (-6404, -2797, -7160), (6920, 1960, -6955)), 3, 1, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0399 : BasePool := (.node gPool8p105_pool105Part0397
    gPool8p105_pool105Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0400 : BasePool := (.leaf ⟨((2771,
    2540, -9272), (9428, -2605, 2104), (-1880, -9320, -3115)), 2, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0401 : BasePool := (.leaf ⟨((-9491,
    -3112, -580), (-3160, 9205, 2320), (-188, 2384, -9715)), 4, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0402 : BasePool := (.node gPool8p105_pool105Part0400
    gPool8p105_pool105Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0403 : BasePool := (.node gPool8p105_pool105Part0399
    gPool8p105_pool105Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0404 : BasePool := (.leaf ⟨((5965, -7732, 2176), (7220,
    6349, 2768), (-3520, -80, 9365)), 3, 6, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0405 : BasePool := (.leaf ⟨((493,
    -5624, 8260), (9976, 757, -80), (-580, 8240, 5645)), 1, 4, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0406 : BasePool := (.node gPool8p105_pool105Part0404
    gPool8p105_pool105Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0407 : BasePool := (.leaf ⟨((2885,
    -9404, -1828), (-20, -1915, 9820), (-9580, -2828, -571)), 3, 6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0408 : BasePool := (.leaf ⟨((-3629,
    -7160, 5972), (9272, -3445, 1504), (980, 6080, 7885)), 2, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0409 : BasePool := (.node gPool8p105_pool105Part0407
    gPool8p105_pool105Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0410 : BasePool := (.node gPool8p105_pool105Part0406
    gPool8p105_pool105Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0411 : BasePool := (.node gPool8p105_pool105Part0403
    gPool8p105_pool105Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0412 : BasePool := (.node gPool8p105_pool105Part0396
    gPool8p105_pool105Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0413 : BasePool := (.leaf ⟨((8683, 3056, 3920), (-944,
    -6733, 7340), (4880, -6740, -5555)), 4, 4, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0414 : BasePool := (.leaf ⟨((3245, 3380, -8840), (5044,
    -8525, -1408), (-8008, -4000, -4469)), 2, 2, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0415 : BasePool := (.node gPool8p105_pool105Part0413
    gPool8p105_pool105Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0416 : BasePool := (.leaf ⟨((-5683, 1760, -8044),
    (3520,
    9355, -440), (7444, -3080, -5933)), 1, 2, 21,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0417 : BasePool := (.leaf ⟨((5741, -4388, -6920),
    (-7580,
    365, -6520), (3112, 8984, -3115)), 4, 4, 19,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0418 : BasePool := (.node gPool8p105_pool105Part0416
    gPool8p105_pool105Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0419 : BasePool := (.node gPool8p105_pool105Part0415
    gPool8p105_pool105Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0420 : BasePool := (.leaf ⟨((-2411, 2960, -9248),
    (-8848,
    -4595, 836), (-4000, 8380, 3725)),
    3, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0421 : BasePool := (.leaf ⟨((6005, 6280, -4960),
    (-7624,
    2605, -5932), (-2432, 7340, 6349)), 3, 2,
    12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0422 : BasePool := (.node gPool8p105_pool105Part0420
    gPool8p105_pool105Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0423 : BasePool := (.leaf ⟨((2771, -9272, -2540),
    (-1880,
    -3115, 9320), (-9428, -2104, -2605)),
    4, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0424 : BasePool := (.leaf ⟨((-5771, 6728, -4640),
    (5240,
    7405, 4220), (6272, 4, -7795)), 3, 4, 20,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0425 : BasePool := (.node gPool8p105_pool105Part0423
    gPool8p105_pool105Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0426 : BasePool := (.node gPool8p105_pool105Part0422
    gPool8p105_pool105Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0427 : BasePool := (.node gPool8p105_pool105Part0419
    gPool8p105_pool105Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0428 : BasePool := (.leaf ⟨((4987, 8180, 2884), (-7300,
    5755, -3700), (-4684, -260,
    8837)), 3, 3, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0429 : BasePool := (.leaf ⟨((-4213, 2216, -8800),
    (8984,
    2387, -3700), (1280, -9460,
    -2995)), 1, 1, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0430 : BasePool := (.node gPool8p105_pool105Part0428
    gPool8p105_pool105Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0431 : BasePool := (.leaf ⟨((-9019, -580, -4292),
    (-3892,
    5435, 7444), (1900,
    8380, -5125)), 2, 2, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0432 : BasePool := (.leaf ⟨((9019, 1508, 4060), (2540,
    5755, -7780), (-3508, 8044,
    4805)), 3, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0433 : BasePool := (.node gPool8p105_pool105Part0431
    gPool8p105_pool105Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0434 : BasePool := (.node gPool8p105_pool105Part0430
    gPool8p105_pool105Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0435 : BasePool := (.leaf ⟨((-1363, -9716, 1960),
    (-5684,
    2387, 7880),
    (-8120, -40, -5845)), 4, 4, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0436 : BasePool := (.leaf ⟨((3781, -9020, 2108), (8908,
    4165, 1844), (-2540,
    1180, 9605)), 2, 2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0437 : BasePool := (.node gPool8p105_pool105Part0435
    gPool8p105_pool105Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0438 : BasePool := (.leaf ⟨((395, -9920, 1240), (4960,
    -883, -8644), (8680,
    956, 4883)), 4, 5, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0439 : BasePool := (.leaf ⟨((1805, 8284, 5312), (-9820,
    1165, 1520), (640, -5488,
    8341)), 3, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0440 : BasePool := (.node gPool8p105_pool105Part0438
    gPool8p105_pool105Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0441 : BasePool := (.node gPool8p105_pool105Part0437
    gPool8p105_pool105Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0442 : BasePool := (.node gPool8p105_pool105Part0434
    gPool8p105_pool105Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0443 : BasePool := (.node gPool8p105_pool105Part0427
    gPool8p105_pool105Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0444 : BasePool := (.node gPool8p105_pool105Part0412
    gPool8p105_pool105Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0445 : BasePool := (.leaf ⟨((-8627, -4180, -2864),
    (3500, -9005, 2600), (-3664, 1240, 9227)), 3, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0446 : BasePool := (.leaf ⟨((1907, -8624, 4700), (-176,
    4757, 8800), (-9820, -1760, 755)), 3, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0447 : BasePool := (.node gPool8p105_pool105Part0445
    gPool8p105_pool105Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0448 : BasePool := (.leaf ⟨((3853, 9104, -1540), (6896,
    -3947, -6080), (-6140, 1280, -7795)), 4, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0449 : BasePool := (.leaf ⟨((-4499, -8932, 280), (8540,
    -4205,
    3080), (-2632, 1624, 9515)), 3, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0450 : BasePool := (.node gPool8p105_pool105Part0448
    gPool8p105_pool105Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0451 : BasePool := (.node gPool8p105_pool105Part0447
    gPool8p105_pool105Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0452 : BasePool := (.leaf ⟨((-4987, -8540, 1516),
    (8660, -4805, 1420), (-484, 2020, 9787)), 4, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0453 : BasePool := (.leaf ⟨((-7099, 3100, 6332),
    (-2068,
    7675, -6076), (-6740, -5620, -4805)), 3, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0454 : BasePool := (.node gPool8p105_pool105Part0452
    gPool8p105_pool105Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0455 : BasePool := (.leaf ⟨((6989, -6752, -2380),
    (-4640, -6805, 5680), (-5452, -2864, -7885)), 3, 4, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0456 : BasePool := (.leaf ⟨((3347, 680, -9404),
    (6920, -6955, 1960), (-6404, -7160, -2797)), 2, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0457 : BasePool := (.node gPool8p105_pool105Part0455
    gPool8p105_pool105Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0458 : BasePool := (.node gPool8p105_pool105Part0454
    gPool8p105_pool105Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0459 : BasePool := (.node gPool8p105_pool105Part0451
    gPool8p105_pool105Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0460 : BasePool := (.leaf ⟨((-8747, 3560, 3304), (4040,
    1555, 9020), (2696, 9220, -2797)), 3, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0461 : BasePool := (.leaf ⟨((-7099, 3100, -6332),
    (-2068,
    7675, 6076), (6740, 5620, -4805)), 4, 2, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0462 : BasePool := (.node gPool8p105_pool105Part0460
    gPool8p105_pool105Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0463 : BasePool := (.leaf ⟨((-6413, -4220, 6416),
    (-7300,
    755, -6800), (2384, -9040, -3563)), 2, 2, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0464 : BasePool := (.leaf ⟨((-9989, -452, -340), (340,
    -9605, 2780), (-452, 2764, 9605)), 2, 1, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0465 : BasePool := (.node gPool8p105_pool105Part0463
    gPool8p105_pool105Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0466 : BasePool := (.node gPool8p105_pool105Part0462
    gPool8p105_pool105Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0467 : BasePool := (.leaf ⟨((-4595, 8260, 3280),
    (-8380,
    -2797, -4696), (-2960, -4904, 8203)), 1, 5, 10,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0468 : BasePool := (.leaf ⟨((7885, -4276, -4432),
    (2380,
    -4525, 8600), (-5680, -7832, -2549)), 4, 6, 15,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0469 : BasePool := (.node gPool8p105_pool105Part0467
    gPool8p105_pool105Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0470 : BasePool := (.leaf ⟨((-1285, -9716, -2012),
    (-9820,
    955, 1660), (-1420, 2188, -9659)), 4, 6,
    12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0471 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0472 : BasePool := (.node gPool8p105_pool105Part0470
    gPool8p105_pool105Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0473 : BasePool := (.node gPool8p105_pool105Part0469
    gPool8p105_pool105Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0474 : BasePool := (.node gPool8p105_pool105Part0466
    gPool8p105_pool105Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0475 : BasePool := (.node gPool8p105_pool105Part0459
    gPool8p105_pool105Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0476 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670),
    (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0477 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670),
    (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0478 : BasePool := (.node gPool8p105_pool105Part0476
    gPool8p105_pool105Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0479 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0480 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0481 : BasePool := (.node gPool8p105_pool105Part0479
    gPool8p105_pool105Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0482 : BasePool := (.node gPool8p105_pool105Part0478
    gPool8p105_pool105Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0483 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0484 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0485 : BasePool := (.node gPool8p105_pool105Part0483
    gPool8p105_pool105Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0486 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0487 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0488 : BasePool := (.node gPool8p105_pool105Part0486
    gPool8p105_pool105Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0489 : BasePool := (.node gPool8p105_pool105Part0485
    gPool8p105_pool105Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0490 : BasePool := (.node gPool8p105_pool105Part0482
    gPool8p105_pool105Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0491 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0492 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0493 : BasePool := (.node gPool8p105_pool105Part0491
    gPool8p105_pool105Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0494 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0495 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0496 : BasePool := (.node gPool8p105_pool105Part0494
    gPool8p105_pool105Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0497 : BasePool := (.node gPool8p105_pool105Part0493
    gPool8p105_pool105Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0498 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0499 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0500 : BasePool := (.node gPool8p105_pool105Part0498
    gPool8p105_pool105Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0501 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0502 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0503 : BasePool := (.node gPool8p105_pool105Part0501
    gPool8p105_pool105Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0504 : BasePool := (.node gPool8p105_pool105Part0500
    gPool8p105_pool105Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0505 : BasePool := (.node gPool8p105_pool105Part0497
    gPool8p105_pool105Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0506 : BasePool := (.node gPool8p105_pool105Part0490
    gPool8p105_pool105Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0507 : BasePool := (.node gPool8p105_pool105Part0475
    gPool8p105_pool105Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0508 : BasePool := (.node gPool8p105_pool105Part0444
    gPool8p105_pool105Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0509 : BasePool := (.node gPool8p105_pool105Part0381
    gPool8p105_pool105Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p105_pool105Part0510 : BasePool := (.node gPool8p105_pool105Part0254
    gPool8p105_pool105Part0509)

/-- Generated certificate root. -/
noncomputable def pool105 : BasePool := gPool8p105_pool105Part0510

theorem pool105_ok : poolValid 23 29 dirs23 dirs29 pool105 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
