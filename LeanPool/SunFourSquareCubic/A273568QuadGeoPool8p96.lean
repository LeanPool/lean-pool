/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p96 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool96` for the quad geo pool8p96 case. -/
noncomputable abbrev gPool8p96_pool96_part_0000 : BasePool := (.leaf ⟨((-5645, 80, 8260), (-2864,
    9365, -2048), (-7748, -3520, -5261)), 3, 3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0001 : BasePool := (.leaf ⟨((-7693, -2000, -6076),
    (-6160,
    -245, 7880), (-1724, 9800, -1043)), 3, 3, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0002 : BasePool := (.node gPool8p96_pool96_part_0000
    gPool8p96_pool96_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0003 : BasePool := (.leaf ⟨((5365, -2320, -8120),
    (7792, 5069, 3700), (3256, -8308, 4525)), 3, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0004 : BasePool := (.leaf ⟨((-1421, 6128, 7780), (2320,
    -7435, 6280), (9628, 2696, -365)), 3, 4, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0005 : BasePool := (.node gPool8p96_pool96_part_0003
    gPool8p96_pool96_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0006 : BasePool := (.node gPool8p96_pool96_part_0002
    gPool8p96_pool96_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0007 : BasePool := (.leaf ⟨((-1331, 9908, 400),
    (-1460, -595, 9880), (9808, 1256, 1525)), 3, 4, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0008 : BasePool := (.leaf ⟨((-3205, -4532, 8324), (6140,
    5701, 5468), (-7220, 6860, 955)), 3, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0009 : BasePool := (.node gPool8p96_pool96_part_0007
    gPool8p96_pool96_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0010 : BasePool := (.leaf ⟨((4915, 428, 8704), (8620,
    1229, -4928), (-1280, 9920, 235)), 3, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0011 : BasePool := (.leaf ⟨((-1805, -5380, -8240),
    (-9220,
    3853,
    -496), (3440, 7504, -5653)), 3, 5, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0012 : BasePool := (.node gPool8p96_pool96_part_0010
    gPool8p96_pool96_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0013 : BasePool := (.node gPool8p96_pool96_part_0009
    gPool8p96_pool96_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0014 : BasePool := (.node gPool8p96_pool96_part_0006
    gPool8p96_pool96_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0015 : BasePool := (.leaf ⟨((-5075, 1928,
    8404), (5800, 7979, 1672), (-6380, 5720, -5165)), 3, 5, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0016 : BasePool := (.leaf ⟨((365, -2696, -9628),
    (-6280, 7435, -2320), (7780, 6128, -1421)), 3, 5, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0017 : BasePool := (.node gPool8p96_pool96_part_0015
    gPool8p96_pool96_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0018 : BasePool := (.leaf ⟨((-8819, 4708, 400),
    (3940, 7795, -4880), (-2608, -4144, -8725)), 1, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0019 : BasePool := (.leaf ⟨((3853, 1540, -9104),
    (6140, -7795, 1280), (-6896, -6080, -3947)), 1, 3, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0020 : BasePool := (.node gPool8p96_pool96_part_0018
    gPool8p96_pool96_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0021 : BasePool := (.node gPool8p96_pool96_part_0017
    gPool8p96_pool96_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0022 : BasePool := (.leaf ⟨((6707,
    4960, -5524), (-6560, 7445, -1280), (3476, 4480, 8243)), 3, 2, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0023 : BasePool := (.leaf ⟨((-585, 1530,
    9870), (9954, 903, 450), (-822, 9846, -1575)), 0, 4, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0024 : BasePool := (.node gPool8p96_pool96_part_0022
    gPool8p96_pool96_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0025 : BasePool := (.leaf ⟨((979, -6728,
    -7340), (-7480, -5365, 3920), (-6572, 5104, -5555)), 1, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0026 : BasePool := (.leaf ⟨((2605, 7624,
    5932), (-6280, 6005, -4960), (-7340, -2432, 6349)), 1, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0027 : BasePool := (.node gPool8p96_pool96_part_0025
    gPool8p96_pool96_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0028 : BasePool := (.node gPool8p96_pool96_part_0024
    gPool8p96_pool96_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0029 : BasePool := (.node gPool8p96_pool96_part_0021
    gPool8p96_pool96_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0030 : BasePool := (.node gPool8p96_pool96_part_0014
    gPool8p96_pool96_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0031 : BasePool := (.leaf ⟨((-725, -4808, -8744), (5800,
    6931, -4292), (8120, -5380, 2285)), 1, 5, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0032 : BasePool := (.leaf ⟨((4885, 3424, 8032), (-2080,
    9395, -2740), (-8480, -332, 5299)), 1, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0033 : BasePool := (.node gPool8p96_pool96_part_0031
    gPool8p96_pool96_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0034 : BasePool := (.leaf ⟨((2765, 8320, 4820), (4672,
    3221,
    -8240), (-8404, 4528, -2995)), 3, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0035 : BasePool := (.leaf ⟨((2605, 8660, -4280), (-1492,
    -4019, -9040), (-9544, 2992, 245)), 3, 4, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0036 : BasePool := (.node gPool8p96_pool96_part_0034
    gPool8p96_pool96_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0037 : BasePool := (.node gPool8p96_pool96_part_0033
    gPool8p96_pool96_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0038 : BasePool := (.leaf ⟨((-1555, 2180, -9640), (2684,
    9485, 1712), (9512, -2320, -2059)), 1, 2,
    19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0039 : BasePool := (.leaf ⟨((-4781, -7880, 3892), (392,
    4235, 9056), (-8780, 4480, -1715)), 1, 2, 24,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0040 : BasePool := (.node gPool8p96_pool96_part_0038
    gPool8p96_pool96_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0041 : BasePool := (.leaf ⟨((5909, -5312, 6080), (6080,
    7885, 980), (-5312, 3116, 7885)), 3, 4, 9,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0042 : BasePool := (.leaf ⟨((7829, 928, -6160), (2080,
    -9715, 1180), (-5872, -2204, -7795)), 3, 4, 20,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0043 : BasePool := (.node gPool8p96_pool96_part_0041
    gPool8p96_pool96_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0044 : BasePool := (.node gPool8p96_pool96_part_0040
    gPool8p96_pool96_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0045 : BasePool := (.node gPool8p96_pool96_part_0037
    gPool8p96_pool96_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0046 : BasePool := (.leaf ⟨((-6035, 4964, -6248), (-2780,
    6035, 7480), (7480, 6248,
    -2261)), 3, 5, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0047 : BasePool := (.leaf ⟨((-133, 5644, -8260), (4156,
    -7483, -5180), (-9100, -3500,
    -2245)), 3, 4, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0048 : BasePool := (.node gPool8p96_pool96_part_0046
    gPool8p96_pool96_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0049 : BasePool := (.leaf ⟨((8247, -2754, -4950), (-1530,
    7335, -6630), (5454,
    6222, 5625)), 0, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0050 : BasePool := (.leaf ⟨((1723, 2764, 9460), (9764,
    827,
    -2020), (-1340, 9580,
    -2555)), 1, 1, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0051 : BasePool := (.node gPool8p96_pool96_part_0049
    gPool8p96_pool96_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0052 : BasePool := (.node gPool8p96_pool96_part_0048
    gPool8p96_pool96_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0053 : BasePool := (.leaf ⟨((-2933, 5056, -8120), (-9056,
    1267, 4060),
    (3080, 8540, 4205)), 1, 1, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0054 : BasePool := (.leaf ⟨((-2555, 9460, 2020), (9572,
    2171, 1940), (1396,
    2428, -9605)), 1, 1, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0055 : BasePool := (.node gPool8p96_pool96_part_0053
    gPool8p96_pool96_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0056 : BasePool := (.leaf ⟨((979, -7340, -6728), (6572,
    5555, -5104),
    (7480, -3920, 5365)), 1, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0057 : BasePool := (.leaf ⟨((1723, -620, -9836), (9820,
    955,
    1660), (836,
    -9940, 773)), 1, 2, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0058 : BasePool := (.node gPool8p96_pool96_part_0056
    gPool8p96_pool96_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0059 : BasePool := (.node gPool8p96_pool96_part_0055
    gPool8p96_pool96_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0060 : BasePool := (.node gPool8p96_pool96_part_0052
    gPool8p96_pool96_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0061 : BasePool := (.node gPool8p96_pool96_part_0045
    gPool8p96_pool96_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0062 : BasePool := (.node gPool8p96_pool96_part_0030
    gPool8p96_pool96_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0063 : BasePool := (.leaf ⟨((7853, 200,
    -6196), (6040, 2005, 7720), (1396, -9800, 1453)), 1, 2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0064 : BasePool := (.leaf ⟨((-7379, 6040, 3028),
    (-872, 3595, -9296), (-6700, -7120, -2125)), 1, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0065 : BasePool := (.node gPool8p96_pool96_part_0063
    gPool8p96_pool96_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0066 : BasePool := (.leaf ⟨((-7669, -2320,
    -5992), (-2192, 9715, -956), (6040, 580, -7955)), 1, 2, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0067 : BasePool := (.leaf ⟨((5075, 2900, 8120),
    (-5332, -6349, 5600), (6776, -7168, -1675)), 1, 4, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0068 : BasePool := (.node gPool8p96_pool96_part_0066
    gPool8p96_pool96_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0069 : BasePool := (.node gPool8p96_pool96_part_0065
    gPool8p96_pool96_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0070 : BasePool := (.leaf ⟨((7301,
    -6268, -2740), (-6380, -7685, 580), (-2468, 1324, -9605)), 1, 4, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0071 : BasePool := (.leaf ⟨((3595,
    -9104, -2072), (-4880, -3725, 7900), (-7960, -1828, -5779)), 1, 5, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0072 : BasePool := (.node gPool8p96_pool96_part_0070
    gPool8p96_pool96_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0073 : BasePool := (.leaf ⟨((-2245, 5180, -8260), (-3500,
    7483, 5644), (9100, 4156, 133)), 1, 5, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0074 : BasePool := (.leaf ⟨((-9515, 1624, 2632), (-3080,
    -4205, -8540), (-280, -8932, 4499)), 1, 5, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0075 : BasePool := (.node gPool8p96_pool96_part_0073
    gPool8p96_pool96_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0076 : BasePool := (.node gPool8p96_pool96_part_0072
    gPool8p96_pool96_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0077 : BasePool := (.node gPool8p96_pool96_part_0069
    gPool8p96_pool96_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0078 : BasePool := (.leaf ⟨((-4045, -8128, -4204),
    (-6560,
    -629, 7528), (-6380, 5800, -5075)), 1,
    5, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0079 : BasePool := (.leaf ⟨((3605, 5840, 7280), (-7280,
    6643, -1724), (-5840, -4676, 6643)), 1, 6, 1,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0080 : BasePool := (.node gPool8p96_pool96_part_0078
    gPool8p96_pool96_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0081 : BasePool := (.leaf ⟨((2605, -9320, -2540), (9640,
    2677, 64), (620, -2464, 9677)), 1, 6, 2,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0082 : BasePool := (.leaf ⟨((-2285, 1672, -9596), (-8120,
    -5771, 928), (-5380, 8000, 2675)), 1, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0083 : BasePool := (.node gPool8p96_pool96_part_0081
    gPool8p96_pool96_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0084 : BasePool := (.node gPool8p96_pool96_part_0080
    gPool8p96_pool96_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0085 : BasePool := (.leaf ⟨((-3541, 6712, -6520), (-7720,
    -6035, -2020), (-5288, 4316, 7315)), 3,
    1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0086 : BasePool := (.leaf ⟨((4147, 6380, 6496), (1940,
    6355,
    -7480), (-8896, 4360, 1397)), 3, 2, 22,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0087 : BasePool := (.node gPool8p96_pool96_part_0085
    gPool8p96_pool96_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0088 : BasePool := (.leaf ⟨((4411, 4700, -7652), (-7948,
    -1925, -5764), (-4180, 8620, 2885)), 3, 2,
    24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0089 : BasePool := (.leaf ⟨((5165, 748, -8536), (-6380,
    6989, -3248), (5720, 7120, 4085)), 3, 5, 1,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0090 : BasePool := (.node gPool8p96_pool96_part_0088
    gPool8p96_pool96_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0091 : BasePool := (.node gPool8p96_pool96_part_0087
    gPool8p96_pool96_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0092 : BasePool := (.node gPool8p96_pool96_part_0084
    gPool8p96_pool96_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0093 : BasePool := (.node gPool8p96_pool96_part_0077
    gPool8p96_pool96_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0094 : BasePool := (.leaf ⟨((-3595, 7960, 4880), (-9320,
    -3373, -1364),
    (560, -5036, 8627)), 3, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0095 : BasePool := (.leaf ⟨((245, 8848, 4664), (5840,
    3661,
    -7252), (-8120,
    2900, -5075)), 3, 5, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0096 : BasePool := (.node gPool8p96_pool96_part_0094
    gPool8p96_pool96_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0097 : BasePool := (.leaf ⟨((4165, 6356, 6508), (6820,
    2555,
    -6860), (-6020,
    7292, -3269)), 3, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0098 : BasePool := (.leaf ⟨((-5675, -5992, 5656), (-1400,
    7469, 6508), (-8120,
    2900, -5075)), 3, 6, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0099 : BasePool := (.node gPool8p96_pool96_part_0097
    gPool8p96_pool96_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0100 : BasePool := (.node gPool8p96_pool96_part_0096
    gPool8p96_pool96_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0101 : BasePool := (.leaf ⟨((8261, 3748, -4220), (-1460,
    8645,
    4820), (5452, -3364, 7685)), 4, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0102 : BasePool := (.leaf ⟨((9997, -400, -4), (400, 9995,
    200), (-4,
    -200, 10003)), 4, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0103 : BasePool := (.node gPool8p96_pool96_part_0101
    gPool8p96_pool96_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0104 : BasePool := (.leaf ⟨((-1267, -8480, -5156), (6080,
    3445, -7160),
    (7844, -4040, 4717)), 4, 2, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0105 : BasePool := (.leaf ⟨((-2933, -5056, 8120), (9056,
    1267, 4060),
    (-3080, 8540, 4205)), 4, 4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0106 : BasePool := (.node gPool8p96_pool96_part_0104
    gPool8p96_pool96_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0107 : BasePool := (.node gPool8p96_pool96_part_0103
    gPool8p96_pool96_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0108 : BasePool := (.node gPool8p96_pool96_part_0100
    gPool8p96_pool96_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0109 : BasePool := (.leaf ⟨((7955, 760, -6020),
    (-2248, 9589, -1760), (5636, 2752, 7795)), 4, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0110 : BasePool := (.leaf ⟨((5365, -7792, -3256),
    (2320, 5069, -8308), (8120, 3700, 4525)), 4, 5, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0111 : BasePool := (.node gPool8p96_pool96_part_0109
    gPool8p96_pool96_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0112 : BasePool := (.leaf ⟨((6355, -340, -7720),
    (-4820, -7987, -3616), (-6040, 6016, -5237)), 4, 5, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0113 : BasePool := (.leaf ⟨((5755, -7300, -3700),
    (2540, 5893, -7676), (7780, 3476, 5243)), 4, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0114 : BasePool := (.node gPool8p96_pool96_part_0112
    gPool8p96_pool96_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0115 : BasePool := (.node gPool8p96_pool96_part_0111
    gPool8p96_pool96_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0116 : BasePool := (.leaf ⟨((-2555,
    -4588, 8516), (-1340, 8891, 4388), (-9580, -20, -2885)), 4, 5, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0117 : BasePool := (.leaf ⟨((-755, 8912,
    4484), (-9040, 1291, -4088), (-4220, -4360, 7955)), 4, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0118 : BasePool := (.node gPool8p96_pool96_part_0116
    gPool8p96_pool96_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0119 : BasePool := (.leaf ⟨((1065,
    -8730, 4770), (-9918, -1305, -174), (774, -4710, -8793)), 0, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0120 : BasePool := (.leaf ⟨((-3949,
    -7132, -5800), (-2020, -5485, 8120), (-8968, 4376, 725)), 1, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0121 : BasePool := (.node gPool8p96_pool96_part_0119
    gPool8p96_pool96_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0122 : BasePool := (.node gPool8p96_pool96_part_0118
    gPool8p96_pool96_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0123 : BasePool := (.node gPool8p96_pool96_part_0115
    gPool8p96_pool96_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0124 : BasePool := (.node gPool8p96_pool96_part_0108
    gPool8p96_pool96_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0125 : BasePool := (.node gPool8p96_pool96_part_0093
    gPool8p96_pool96_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0126 : BasePool := (.node gPool8p96_pool96_part_0062
    gPool8p96_pool96_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0127 : BasePool := (.leaf ⟨((-5587, 1880, 8084), (1880,
    -9205, 3440), (8084, 3440,
    4787)), 1, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0128 : BasePool := (.leaf ⟨((8437, -5320, -784), (-5320,
    -8045, -2660), (784, 2660, -9613)),
    4, 2, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0129 : BasePool := (.node gPool8p96_pool96_part_0127
    gPool8p96_pool96_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0130 : BasePool := (.leaf ⟨((-6587, 1684, -7340), (5884,
    7237, -3620), (4700, -6700,
    -5755)), 1, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0131 : BasePool := (.leaf ⟨((-4805, -7916, -3788), (2020,
    3205, -9260), (8540, -5212, 59)),
    1, 5, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0132 : BasePool := (.node gPool8p96_pool96_part_0130
    gPool8p96_pool96_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0133 : BasePool := (.node gPool8p96_pool96_part_0129
    gPool8p96_pool96_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0134 : BasePool := (.leaf ⟨((2885, 4388, 8516), (20,
    8891,
    -4588), (-9580, 1340,
    2555)), 1, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0135 : BasePool := (.leaf ⟨((-9275, 2588, 2716), (2900,
    9541, 812), (-2380, 1540, -9595)),
    3, 6, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0136 : BasePool := (.node gPool8p96_pool96_part_0134
    gPool8p96_pool96_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0137 : BasePool := (.leaf ⟨((-3115, 1880, 9320), (9272,
    2771, 2540), (-2104, 9428, -2605)),
    1, 1, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0138 : BasePool := (.leaf ⟨((-685, -9976, 332), (-9880,
    725,
    1400), (-1420, -232, -9901)), 1, 5,
    8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0139 : BasePool := (.node gPool8p96_pool96_part_0137
    gPool8p96_pool96_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0140 : BasePool := (.node gPool8p96_pool96_part_0136
    gPool8p96_pool96_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0141 : BasePool := (.node gPool8p96_pool96_part_0133
    gPool8p96_pool96_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0142 : BasePool := (.leaf ⟨((979, 7340, -6728), (-6572,
    5555, 5104), (7480, 3920,
    5365)), 3, 2, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0143 : BasePool := (.leaf ⟨((8645, -4060, -2980), (980,
    7163, -6916), (4940, 5684, 6587)),
    1, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0144 : BasePool := (.node gPool8p96_pool96_part_0142
    gPool8p96_pool96_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0145 : BasePool := (.leaf ⟨((-9877, -1136, -1120),
    (-1136,
    77, 9940), (-1120, 9940, -205)),
    3, 1, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0146 : BasePool := (.leaf ⟨((-245, -2992, 9544), (9040,
    4019, 1492), (-4280, 8660, 2605)), 3, 5,
    21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0147 : BasePool := (.node gPool8p96_pool96_part_0145
    gPool8p96_pool96_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0148 : BasePool := (.node gPool8p96_pool96_part_0144
    gPool8p96_pool96_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0149 : BasePool := (.leaf ⟨((3205, -5212, -7916), (-9260,
    59, -3788), (2020, 8540,
    -4805)), 3, 5, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0150 : BasePool := (.leaf ⟨((4147, -6380, 6496), (-1940,
    6355, 7480), (-8896, -4360,
    1397)), 1, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0151 : BasePool := (.node gPool8p96_pool96_part_0149
    gPool8p96_pool96_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0152 : BasePool := (.leaf ⟨((-13, 7484, -6640), (-316,
    -6637, -7480), (-10000, 200,
    245)), 1, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0153 : BasePool := (.leaf ⟨((6355, 4360, -6380), (-232,
    -8149, -5800), (-7724, 3832,
    -5075)), 1, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0154 : BasePool := (.node gPool8p96_pool96_part_0152
    gPool8p96_pool96_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0155 : BasePool := (.node gPool8p96_pool96_part_0151
    gPool8p96_pool96_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0156 : BasePool := (.node gPool8p96_pool96_part_0148
    gPool8p96_pool96_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0157 : BasePool := (.node gPool8p96_pool96_part_0141
    gPool8p96_pool96_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0158 : BasePool := (.leaf ⟨((-755, 9040, -4220), (-8912,
    1291, 4360), (4484, 4088, 7955)), 1, 4, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0159 : BasePool := (.leaf ⟨((-1525, -9808, 1256), (400,
    -1331,
    -9908), (9880, -1460, 595)), 1, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0160 : BasePool := (.node gPool8p96_pool96_part_0158
    gPool8p96_pool96_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0161 : BasePool := (.leaf ⟨((-6805, -304, 7328), (7120,
    2125,
    6700), (-1760, 9772, -1229)), 1, 5, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0162 : BasePool := (.leaf ⟨((1555, -5240, 8380), (-9640,
    1067, 2456),
    (-2180, -8456, -4883)), 1, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0163 : BasePool := (.node gPool8p96_pool96_part_0161
    gPool8p96_pool96_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0164 : BasePool := (.node gPool8p96_pool96_part_0160
    gPool8p96_pool96_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0165 : BasePool := (.leaf ⟨((-7955, 3004, 5272), (5180,
    -1165, 8480), (3160, 9472, -629)), 1, 5, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0166 : BasePool := (.leaf ⟨((1715, -1684, -9712), (-9580,
    -2605,
    -1240), (-2320, 9512, -2059)), 1, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0167 : BasePool := (.node gPool8p96_pool96_part_0165
    gPool8p96_pool96_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0168 : BasePool := (.leaf ⟨((-5675, 5992, 5656), (1400,
    7469, -6508), (-8120, -2900, -5075)), 1, 5, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0169 : BasePool := (.leaf ⟨((4165, -6356, 6508), (-6820,
    2555, 6860), (-6020, -7292, -3269)), 1, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0170 : BasePool := (.node gPool8p96_pool96_part_0168
    gPool8p96_pool96_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0171 : BasePool := (.node gPool8p96_pool96_part_0167
    gPool8p96_pool96_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0172 : BasePool := (.node gPool8p96_pool96_part_0164
    gPool8p96_pool96_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0173 : BasePool := (.leaf ⟨((245,
    -8848, 4664), (-5840, 3661, 7252), (-8120, -2900, -5075)), 1, 6, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0174 : BasePool := (.leaf ⟨((-1267,
    8480, -5156), (-6080, 3445, 7160), (7844, 4040, 4717)), 2, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0175 : BasePool := (.node gPool8p96_pool96_part_0173
    gPool8p96_pool96_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0176 : BasePool := (.leaf ⟨((9997,
    400, -4), (-400, 9995, -200), (-4, 200, 10003)), 2, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0177 : BasePool := (.leaf ⟨((-251, 1180, 9932),
    (-9068, 4165, -724), (-4220, -9020, 965)), 2, 2, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0178 : BasePool := (.node gPool8p96_pool96_part_0176
    gPool8p96_pool96_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0179 : BasePool := (.node gPool8p96_pool96_part_0175
    gPool8p96_pool96_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0180 : BasePool := (.leaf ⟨((4147, 304,
    -9100), (5104, 8203, 2600), (7540, -5720, 3245)), 2, 4, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0181 : BasePool := (.leaf ⟨((2885, -1828,
    -9404), (-9580, -571, -2828), (-20, 9820, -1915)), 2, 5, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0182 : BasePool := (.node gPool8p96_pool96_part_0180
    gPool8p96_pool96_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0183 : BasePool := (.leaf ⟨((5845, 40,
    8120), (-7880, -2387, 5684), (1960, -9716, -1363)), 2, 5, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0184 : BasePool := (.leaf ⟨((-2555, 4588,
    8516), (1340, 8891, -4388), (-9580, 20, -2885)), 2, 6, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0185 : BasePool := (.node gPool8p96_pool96_part_0183
    gPool8p96_pool96_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0186 : BasePool := (.node gPool8p96_pool96_part_0182
    gPool8p96_pool96_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0187 : BasePool := (.node gPool8p96_pool96_part_0179
    gPool8p96_pool96_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0188 : BasePool := (.node gPool8p96_pool96_part_0172
    gPool8p96_pool96_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0189 : BasePool := (.node gPool8p96_pool96_part_0157
    gPool8p96_pool96_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0190 : BasePool := (.leaf ⟨((5755, 7300, -3700), (-2540,
    5893, 7676), (7780, -3476, 5243)), 2, 6,
    9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0191 : BasePool := (.leaf ⟨((595, -2312, 9716), (-4760,
    8491, 2312), (-8780, -4760, -595)), 2, 6, 13,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0192 : BasePool := (.node gPool8p96_pool96_part_0190
    gPool8p96_pool96_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0193 : BasePool := (.leaf ⟨((5365, 7792, -3256), (-2320,
    5069, 8308), (8120, -3700, 4525)), 2, 6,
    24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0194 : BasePool := (.leaf ⟨((4987, -2884, -8180), (4684,
    8837, -260), (7300, -3700, 5755)), 3, 1, 1,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0195 : BasePool := (.node gPool8p96_pool96_part_0193
    gPool8p96_pool96_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0196 : BasePool := (.node gPool8p96_pool96_part_0192
    gPool8p96_pool96_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0197 : BasePool := (.leaf ⟨((-7379, -6040, 3028), (872,
    3595, 9296), (-6700, 7120, -2125)),
    3, 2, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0198 : BasePool := (.leaf ⟨((-365, -6280, 7780), (2696,
    7435, 6128), (-9628, 2320, 1421)), 3, 2, 8,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0199 : BasePool := (.node gPool8p96_pool96_part_0197
    gPool8p96_pool96_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0200 : BasePool := (.leaf ⟨((6989, 2380, 6752), (-5452,
    7885, 2864), (-4640, -5680, 6805)), 3, 2,
    11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0201 : BasePool := (.leaf ⟨((5677, 200, 8236), (-6520,
    -6005, 4640), (5036, -8000, -3277)), 3, 2, 16,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0202 : BasePool := (.node gPool8p96_pool96_part_0200
    gPool8p96_pool96_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0203 : BasePool := (.node gPool8p96_pool96_part_0199
    gPool8p96_pool96_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0204 : BasePool := (.node gPool8p96_pool96_part_0196
    gPool8p96_pool96_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0205 : BasePool := (.leaf ⟨((-6635, -2320, 7120), (-1616,
    -8845, -4388), (7312,
    -4060, 5491)), 3, 2, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0206 : BasePool := (.leaf ⟨((-1165, -8480, 5180), (9472,
    629, 3160), (-3004, 5272,
    7955)), 3, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0207 : BasePool := (.node gPool8p96_pool96_part_0205
    gPool8p96_pool96_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0208 : BasePool := (.leaf ⟨((-2555, -9460, 2020), (-9572,
    2171, -1940), (1396,
    -2428, -9605)), 3, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0209 : BasePool := (.leaf ⟨((1555, 3560, 9220), (-7528,
    -5621, 3440), (6404, -7472,
    1805)), 3, 4, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0210 : BasePool := (.node gPool8p96_pool96_part_0208
    gPool8p96_pool96_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0211 : BasePool := (.node gPool8p96_pool96_part_0207
    gPool8p96_pool96_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0212 : BasePool := (.leaf ⟨((2995, 1420, -9440), (3700,
    -9293, -224),
    (-8800, -3424, -3307)), 1, 5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0213 : BasePool := (.leaf ⟨((-3475, -200, 9380), (8632,
    3851, 3280),
    (-3676, 9232, -1165)), 3, 1, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0214 : BasePool := (.node gPool8p96_pool96_part_0212
    gPool8p96_pool96_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0215 : BasePool := (.leaf ⟨((2885, -4388, 8516), (-20,
    8891,
    4588),
    (-9580, -1340, 2555)), 3, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0216 : BasePool := (.leaf ⟨((-4411, 4180, -7948), (-7652,
    2885, 5764),
    (4700, 8620, 1925)), 3, 2, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0217 : BasePool := (.node gPool8p96_pool96_part_0215
    gPool8p96_pool96_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0218 : BasePool := (.node gPool8p96_pool96_part_0214
    gPool8p96_pool96_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0219 : BasePool := (.node gPool8p96_pool96_part_0211
    gPool8p96_pool96_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0220 : BasePool := (.node gPool8p96_pool96_part_0204
    gPool8p96_pool96_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0221 : BasePool := (.leaf ⟨((-3115, -1880,
    9320), (-9272, 2771, -2540), (-2104, -9428, -2605)), 3, 4, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0222 : BasePool := (.leaf ⟨((-4435, -2584,
    8588), (-5320, -6955, -4840), (7220, -6712, 1709)), 1, 5, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0223 : BasePool := (.node gPool8p96_pool96_part_0221
    gPool8p96_pool96_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0224 : BasePool := (.leaf ⟨((-5587,
    -1880, 8084), (-1880, -9205, -3440), (8084, -3440, 4787)), 3, 2, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0225 : BasePool := (.leaf ⟨((-9989, 340,
    -452), (-452, -9605, 2764), (-340, 2780, 9605)), 1, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0226 : BasePool := (.node gPool8p96_pool96_part_0224
    gPool8p96_pool96_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0227 : BasePool := (.node gPool8p96_pool96_part_0223
    gPool8p96_pool96_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0228 : BasePool := (.leaf ⟨((-9595, 2660, 980), (-2828,
    -9221, -2660), (196, -2828, 9595)), 1, 4, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0229 : BasePool := (.leaf ⟨((-6469, -7340, -2092),
    (-7108,
    4795, 5156), (-2780, 4820, -8315)), 3, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0230 : BasePool := (.node gPool8p96_pool96_part_0228
    gPool8p96_pool96_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0231 : BasePool := (.leaf ⟨((-6085, 6020, 5180), (-7924,
    -4165, -4468), (-532, -6820, 7301)), 1, 3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0232 : BasePool := (.leaf ⟨((-6635, -4880, 5680), (4304,
    3725, 8228), (-6128, 7900, -371)), 1, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0233 : BasePool := (.node gPool8p96_pool96_part_0231
    gPool8p96_pool96_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0234 : BasePool := (.node gPool8p96_pool96_part_0230
    gPool8p96_pool96_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0235 : BasePool := (.node gPool8p96_pool96_part_0227
    gPool8p96_pool96_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0236 : BasePool := (.leaf ⟨((-725, 8968, -4376), (-5800,
    -3949, -7132), (-8120, 2020,
    5485)), 1, 5, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0237 : BasePool := (.leaf ⟨((-755, -2048, -9764), (1760,
    9611, -2152), (9820, -1880,
    -365)), 1, 5, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0238 : BasePool := (.node gPool8p96_pool96_part_0236
    gPool8p96_pool96_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0239 : BasePool := (.leaf ⟨((-3725, 8644, -3392), (-8380,
    -1555, 5240), (4000,
    4792, 7819)), 1, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0240 : BasePool := (.leaf ⟨((-1595, -6380, 7540), (9860,
    -1477, 836), (580, 7564,
    6523)), 1, 6, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0241 : BasePool := (.node gPool8p96_pool96_part_0239
    gPool8p96_pool96_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0242 : BasePool := (.node gPool8p96_pool96_part_0238
    gPool8p96_pool96_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0243 : BasePool := (.leaf ⟨((2939, -6460, -7052), (8852,
    -955, 4564),
    (-3620, -7580, 5435)), 2, 3, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0244 : BasePool := (.leaf ⟨((965, 9020, -4220), (-724,
    -4165, -9068),
    (-9932, 1180, 251)), 2, 3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0245 : BasePool := (.node gPool8p96_pool96_part_0243
    gPool8p96_pool96_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0246 : BasePool := (.leaf ⟨((5611, 5200, -6448), (-3952,
    8525, 3436),
    (7280, 620, 6835)), 2, 3, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0247 : BasePool := (.leaf ⟨((3149, -832, 9460), (1760,
    9845,
    280), (-9332,
    1576, 3245)), 2, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0248 : BasePool := (.node gPool8p96_pool96_part_0246
    gPool8p96_pool96_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0249 : BasePool := (.node gPool8p96_pool96_part_0245
    gPool8p96_pool96_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0250 : BasePool := (.node gPool8p96_pool96_part_0242
    gPool8p96_pool96_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0251 : BasePool := (.node gPool8p96_pool96_part_0235
    gPool8p96_pool96_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0252 : BasePool := (.node gPool8p96_pool96_part_0220
    gPool8p96_pool96_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0253 : BasePool := (.node gPool8p96_pool96_part_0189
    gPool8p96_pool96_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0254 : BasePool := (.node gPool8p96_pool96_part_0126
    gPool8p96_pool96_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0255 : BasePool := (.leaf ⟨((-5125, 6500, 5620), (-8588,
    -4091, -3100), (284, -6412, 7675)), 2, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0256 : BasePool := (.leaf ⟨((1067, -3256, 9400), (-9944,
    -83, 1100), (-280, -9460, -3245)), 2, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0257 : BasePool := (.node gPool8p96_pool96_part_0255
    gPool8p96_pool96_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0258 : BasePool := (.leaf ⟨((461, -2848, 9580), (4640,
    8555,
    2320), (-8852, 4336, 1715)), 2, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0259 : BasePool := (.leaf ⟨((-8525, -5228, -304), (-1900,
    3629, -9128), (4880, -7720, -4085)), 2, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0260 : BasePool := (.node gPool8p96_pool96_part_0258
    gPool8p96_pool96_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0261 : BasePool := (.node gPool8p96_pool96_part_0257
    gPool8p96_pool96_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0262 : BasePool := (.leaf ⟨((395, -1240, -9920), (-8680,
    4883, -956), (4960, 8644, -883)), 2, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0263 : BasePool := (.leaf ⟨((-1595, 1060, -9820), (-6380,
    7483, 1844), (7540, 6556, -517)), 2, 5, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0264 : BasePool := (.node gPool8p96_pool96_part_0262
    gPool8p96_pool96_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0265 : BasePool := (.leaf ⟨((-8645, 4540, 2180), (4820,
    6203, 6196), (1460, 6404, -7547)), 2, 6, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0266 : BasePool := (.leaf ⟨((-9605, 1324, 2468), (580,
    -7685, 6380), (2740, 6268, 7301)), 2, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0267 : BasePool := (.node gPool8p96_pool96_part_0265
    gPool8p96_pool96_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0268 : BasePool := (.node gPool8p96_pool96_part_0264
    gPool8p96_pool96_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0269 : BasePool := (.node gPool8p96_pool96_part_0261
    gPool8p96_pool96_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0270 : BasePool := (.leaf ⟨((-2285, 568, -9724), (8680,
    4651, -1768), (4420, -8840, -1555)),
    2, 6, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0271 : BasePool := (.leaf ⟨((8557, 2780, -4376), (4060,
    -8845, 2320), (-3224, -3760, -8693)), 3,
    3, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0272 : BasePool := (.node gPool8p96_pool96_part_0270
    gPool8p96_pool96_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0273 : BasePool := (.leaf ⟨((661, -3760, -9248), (-3248,
    -8845, 3364), (-9440, 2780, -1805)),
    3, 3, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0274 : BasePool := (.leaf ⟨((6835, -4864, 5452), (1120,
    8075, 5800), (-7220, -3352, 6061)), 3, 6,
    2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0275 : BasePool := (.node gPool8p96_pool96_part_0273
    gPool8p96_pool96_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0276 : BasePool := (.node gPool8p96_pool96_part_0272
    gPool8p96_pool96_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0277 : BasePool := (.leaf ⟨((-6635, -496, -7472), (-7120,
    -2675, 6500), (-2320, 9628,
    1421)), 3, 6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0278 : BasePool := (.leaf ⟨((6805, -1312, 7216), (-6560,
    -5491, 5188), (3280, -8260,
    -4595)), 3, 6, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0279 : BasePool := (.node gPool8p96_pool96_part_0277
    gPool8p96_pool96_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0280 : BasePool := (.leaf ⟨((-5165, 6380, 5720), (-8404,
    -5075, -1928), (1672,
    -5800, 7979)), 4, 3, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0281 : BasePool := (.leaf ⟨((-5845, 3160, 7480), (6472,
    7379, 1940), (-4904, 5972,
    -6355)), 4, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0282 : BasePool := (.node gPool8p96_pool96_part_0280
    gPool8p96_pool96_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0283 : BasePool := (.node gPool8p96_pool96_part_0279
    gPool8p96_pool96_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0284 : BasePool := (.node gPool8p96_pool96_part_0276
    gPool8p96_pool96_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0285 : BasePool := (.node gPool8p96_pool96_part_0269
    gPool8p96_pool96_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0286 : BasePool := (.leaf ⟨((-7955, -4360, 4220), (-3160,
    8917, 3256), (-5180, 1256, -8467)), 4, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0287 : BasePool := (.leaf ⟨((3595, 2072, 9104), (7960,
    -5779,
    -1828), (4880, 7900, -3725)), 4, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0288 : BasePool := (.node gPool8p96_pool96_part_0286
    gPool8p96_pool96_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0289 : BasePool := (.leaf ⟨((-4045, 1420, 9040), (3980,
    -8627, 3136), (8240, 4864, 2923)), 4, 6, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0290 : BasePool := (.leaf ⟨((-9225, -3006, 2442), (1350,
    3417,
    9306), (-3630, 8910, -2745)), 0, 5, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0291 : BasePool := (.node gPool8p96_pool96_part_0289
    gPool8p96_pool96_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0292 : BasePool := (.node gPool8p96_pool96_part_0288
    gPool8p96_pool96_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0293 : BasePool := (.leaf ⟨((8845, 3364, 3248),
    (-3620, 9325, 200), (-2960, -1352, 9461)), 2, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0294 : BasePool := (.leaf ⟨((-4619, 2192, -8600),
    (-5200, -8525, 620), (-7192, 4756, 5075)), 3, 4, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0295 : BasePool := (.node gPool8p96_pool96_part_0293
    gPool8p96_pool96_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0296 : BasePool := (.leaf ⟨((-9989, -340, 452),
    (452, -9605, 2764), (340, 2780, 9605)), 4, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0297 : BasePool := (.leaf ⟨((-2765, 3920, -8780), (-8848,
    2539, 3920), (3764, 8848, 2765)), 3, 4, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0298 : BasePool := (.node gPool8p96_pool96_part_0296
    gPool8p96_pool96_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0299 : BasePool := (.node gPool8p96_pool96_part_0295
    gPool8p96_pool96_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0300 : BasePool := (.node gPool8p96_pool96_part_0292
    gPool8p96_pool96_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0301 : BasePool := (.leaf ⟨((-5491,
    -6560, 5188), (-1312, 6805, 7216), (-8260, 3280, -4595)), 4, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0302 : BasePool := (.leaf ⟨((2675, 496,
    9628), (-7120, -6635, 2320), (6500, -7472, -1421)), 4, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0303 : BasePool := (.node gPool8p96_pool96_part_0301
    gPool8p96_pool96_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0304 : BasePool := (.leaf ⟨((629, -3160,
    -9472), (-5272, 7955, -3004), (8480, 5180, -1165)), 1, 3, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0305 : BasePool := (.leaf ⟨((-6061, -5800,
    -5452), (3352, -8075, 4864), (-7220, 1120, 6835)), 1, 3, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0306 : BasePool := (.node gPool8p96_pool96_part_0304
    gPool8p96_pool96_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0307 : BasePool := (.node gPool8p96_pool96_part_0303
    gPool8p96_pool96_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0308 : BasePool := (.leaf ⟨((-7403, -6560, 1504), (1760,
    -4045, -8980), (6496, -6380, 4147)), 1, 3, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0309 : BasePool := (.leaf ⟨((-6005, -2048, -7736), (4640,
    6989, -5452), (6520, -6860, -3245)), 1, 6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0310 : BasePool := (.node gPool8p96_pool96_part_0308
    gPool8p96_pool96_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0311 : BasePool := (.leaf ⟨((8635, -3476, 3668), (4220,
    965,
    -9020), (2780, 9332, 2299)), 2, 6, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0312 : BasePool := (.leaf ⟨((7685, -1324, -6268), (580,
    -9605, 2740), (-6380, -2468, -7301)), 1, 6, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0313 : BasePool := (.node gPool8p96_pool96_part_0311
    gPool8p96_pool96_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0314 : BasePool := (.node gPool8p96_pool96_part_0310
    gPool8p96_pool96_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0315 : BasePool := (.node gPool8p96_pool96_part_0307
    gPool8p96_pool96_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0316 : BasePool := (.node gPool8p96_pool96_part_0300
    gPool8p96_pool96_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0317 : BasePool := (.node gPool8p96_pool96_part_0285
    gPool8p96_pool96_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0318 : BasePool := (.leaf ⟨((5555, 140, -8320), (-7540,
    -4147, -5104), (-3520, 9104,
    -2197)), 1, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0319 : BasePool := (.leaf ⟨((8557, -4376, 2780), (-3224,
    -8693, -3760), (4060, 2320,
    -8845)), 2, 4, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0320 : BasePool := (.node gPool8p96_pool96_part_0318
    gPool8p96_pool96_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0321 : BasePool := (.leaf ⟨((7685, -6268, 1324), (-6380,
    -7301, 2468), (-580,
    -2740, -9605)), 2, 6, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0322 : BasePool := (.leaf ⟨((-1285, 9820, -1420), (-9716,
    -955, 2188), (2012,
    1660, 9659)), 3, 3, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0323 : BasePool := (.node gPool8p96_pool96_part_0321
    gPool8p96_pool96_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0324 : BasePool := (.node gPool8p96_pool96_part_0320
    gPool8p96_pool96_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0325 : BasePool := (.leaf ⟨((2677, -8536, 4480), (-7064,
    1427, 6940),
    (-6560, -5020, -5645)), 3, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0326 : BasePool := (.leaf ⟨((-1363, -9716, -1960),
    (-5684,
    2387, -7880),
    (8120, 40, -5845)), 3, 4, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0327 : BasePool := (.node gPool8p96_pool96_part_0325
    gPool8p96_pool96_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0328 : BasePool := (.leaf ⟨((-5365, -7624, 3632), (-8120,
    3475,
    -4700), (2320, -5468, -8051)), 1, 6, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0329 : BasePool := (.leaf ⟨((235, -1280, 9920), (8704,
    4915,
    428),
    (-4928, 8620, 1229)), 2, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0330 : BasePool := (.node gPool8p96_pool96_part_0328
    gPool8p96_pool96_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0331 : BasePool := (.node gPool8p96_pool96_part_0327
    gPool8p96_pool96_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0332 : BasePool := (.node gPool8p96_pool96_part_0324
    gPool8p96_pool96_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0333 : BasePool := (.leaf ⟨((3653, -1004, 9260),
    (-7004, -6853, 2020), (6140, -7220, -3205)), 3, 4, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0334 : BasePool := (.leaf ⟨((-6061, -2552, 7540),
    (-7960, 2005, -5720), (-52, -9464, -3245)), 4, 4, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0335 : BasePool := (.node gPool8p96_pool96_part_0333
    gPool8p96_pool96_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0336 : BasePool := (.leaf ⟨((9925, 508, 1156),
    (1100, 1019, -9892), (-620, 9940, 955)), 1, 6, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0337 : BasePool := (.leaf ⟨((-3445, -2080, -9160), (8320,
    3853, -4004), (4360, -8996, 403)), 1, 6, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0338 : BasePool := (.node gPool8p96_pool96_part_0336
    gPool8p96_pool96_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0339 : BasePool := (.node gPool8p96_pool96_part_0335
    gPool8p96_pool96_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0340 : BasePool := (.leaf ⟨((-3595, -6040,
    7120), (872, 7379, 6700), (-9296, 3028, -2125)), 2, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0341 : BasePool := (.leaf ⟨((-9293, 224, -3700),
    (-3424, 3307, 8800), (1420, 9440, -2995)), 4, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0342 : BasePool := (.node gPool8p96_pool96_part_0340
    gPool8p96_pool96_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0343 : BasePool := (.leaf ⟨((6931, 580, 7192),
    (-4292, -7685, 4756), (5800, -6380, -5075)), 1, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0344 : BasePool := (.leaf ⟨((5845, 1960, -7880), (2312,
    -9709, -700), (-7784, -1412, -6125)), 1, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0345 : BasePool := (.node gPool8p96_pool96_part_0343
    gPool8p96_pool96_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0346 : BasePool := (.node gPool8p96_pool96_part_0342
    gPool8p96_pool96_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0347 : BasePool := (.node gPool8p96_pool96_part_0339
    gPool8p96_pool96_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0348 : BasePool := (.node gPool8p96_pool96_part_0332
    gPool8p96_pool96_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0349 : BasePool := (.leaf ⟨((3475, -200, -9380), (-1112,
    -9941, -200), (-9316, 1112, -3475)), 1, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0350 : BasePool := (.leaf ⟨((7547, 2180, -6196), (1460,
    8645, 4820), (6404, -4540, 6203)), 1, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0351 : BasePool := (.node gPool8p96_pool96_part_0349
    gPool8p96_pool96_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0352 : BasePool := (.leaf ⟨((-365, -4388, -8984), (-7580,
    -5741, 3112), (-6520, 6920, -3115)), 1, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0353 : BasePool := (.leaf ⟨((245, 2000, 9800), (-5840,
    7987,
    -1484), (-8120, -5684, 1363)), 1, 5, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0354 : BasePool := (.node gPool8p96_pool96_part_0352
    gPool8p96_pool96_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0355 : BasePool := (.node gPool8p96_pool96_part_0351
    gPool8p96_pool96_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0356 : BasePool := (.leaf ⟨((2995, -9440, 1420), (-8800,
    -3307, -3424), (3700, -224, -9293)), 1, 6, 22,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0357 : BasePool := (.leaf ⟨((517, -1844, -9820), (6556,
    7483, -1060), (7540, -6380, 1595)), 2, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0358 : BasePool := (.node gPool8p96_pool96_part_0356
    gPool8p96_pool96_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0359 : BasePool := (.leaf ⟨((-1747, -2296, 9580), (4696,
    -8747, -1240), (8660, 4280, 2605)), 2, 1, 13,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0360 : BasePool := (.leaf ⟨((2797, 8260, 4904), (-8380,
    4595, -2960), (-4696, -3280, 8203)), 2, 3, 8,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0361 : BasePool := (.node gPool8p96_pool96_part_0359
    gPool8p96_pool96_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0362 : BasePool := (.node gPool8p96_pool96_part_0358
    gPool8p96_pool96_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0363 : BasePool := (.node gPool8p96_pool96_part_0355
    gPool8p96_pool96_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0364 : BasePool := (.leaf ⟨((-4525, -4276, -7832), (2380,
    7885, -5680), (8600,
    -4432, -2549)), 2, 6, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0365 : BasePool := (.leaf ⟨((245, 4664, 8848), (-8120,
    -5075, 2900), (5840, -7252,
    3661)), 2, 6, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0366 : BasePool := (.node gPool8p96_pool96_part_0364
    gPool8p96_pool96_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0367 : BasePool := (.leaf ⟨((-9715, 2320, -580), (-2384,
    -9205, 3112), (188, 3160,
    9491)), 3, 3, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0368 : BasePool := (.leaf ⟨((8747, -4280, -2296), (-1240,
    2605, -9580), (4696, 8660,
    1747)), 3, 3, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0369 : BasePool := (.node gPool8p96_pool96_part_0367
    gPool8p96_pool96_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0370 : BasePool := (.node gPool8p96_pool96_part_0366
    gPool8p96_pool96_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0371 : BasePool := (.leaf ⟨((5515, -1432, 8224), (680,
    9901,
    1268),
    (-8320, -140, 5555)), 3, 5, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0372 : BasePool := (.leaf ⟨((5365, 944, 8392), (2320,
    9395,
    -2540), (-8120,
    3308, 4819)), 3, 5, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0373 : BasePool := (.node gPool8p96_pool96_part_0371
    gPool8p96_pool96_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0374 : BasePool := (.leaf ⟨((4805, -6740, -5620), (-4060,
    3973, -8236),
    (7780, 6236, -827)), 3, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0375 : BasePool := (.leaf ⟨((-13, -7484, 6640), (316,
    -6637,
    -7480), (10000,
    200, 245)), 4, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0376 : BasePool := (.node gPool8p96_pool96_part_0374
    gPool8p96_pool96_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0377 : BasePool := (.node gPool8p96_pool96_part_0373
    gPool8p96_pool96_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0378 : BasePool := (.node gPool8p96_pool96_part_0370
    gPool8p96_pool96_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0379 : BasePool := (.node gPool8p96_pool96_part_0363
    gPool8p96_pool96_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0380 : BasePool := (.node gPool8p96_pool96_part_0348
    gPool8p96_pool96_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0381 : BasePool := (.node gPool8p96_pool96_part_0317
    gPool8p96_pool96_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0382 : BasePool := (.leaf ⟨((1067,
    3256, 9400), (9944, -83, -1100), (-280, 9460, -3245)), 4, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0383 : BasePool := (.leaf ⟨((-4987, 4684,
    7300), (2884, 8837, -3700), (-8180, 260, -5755)), 4, 1, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0384 : BasePool := (.node gPool8p96_pool96_part_0382
    gPool8p96_pool96_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0385 : BasePool := (.leaf ⟨((-4091,
    -3100, 8588), (6412, -7675, 284), (6500, 5620, 5125)), 4, 3, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0386 : BasePool := (.leaf ⟨((8845, -4540,
    -1120), (580, 3443, -9376), (4640, 8224, 3307)), 4, 5, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0387 : BasePool := (.node gPool8p96_pool96_part_0385
    gPool8p96_pool96_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0388 : BasePool := (.node gPool8p96_pool96_part_0384
    gPool8p96_pool96_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0389 : BasePool := (.leaf ⟨((-2285, -1672, 9596), (8120,
    -5771, 928), (5380, 8000, 2675)), 4, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0390 : BasePool := (.leaf ⟨((-8525, 5228, -304), (1900,
    3629, 9128), (4880, 7720, -4085)), 4, 6, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0391 : BasePool := (.node gPool8p96_pool96_part_0389
    gPool8p96_pool96_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0392 : BasePool := (.leaf ⟨((-133, -2660, 9644), (980,
    9595,
    2660), (-9956, 980, 133)), 3, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0393 : BasePool := (.leaf ⟨((-9605,
    2780, 340), (-340, -2363, 9716), (2780, 9316, 2363)), 3, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0394 : BasePool := (.node gPool8p96_pool96_part_0392
    gPool8p96_pool96_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0395 : BasePool := (.node gPool8p96_pool96_part_0391
    gPool8p96_pool96_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0396 : BasePool := (.node gPool8p96_pool96_part_0388
    gPool8p96_pool96_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0397 : BasePool := (.leaf ⟨((3445, 9160, 2080), (9208,
    -3731, 1180), (1856, 1508, -9715)), 1, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0398 : BasePool := (.leaf ⟨((-4525, 8716, -1912), (-2380,
    -3245, -9160), (-8600, -3688, 3541)), 3, 5, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0399 : BasePool := (.node gPool8p96_pool96_part_0397
    gPool8p96_pool96_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0400 : BasePool := (.leaf ⟨((-2957, -6020, -7424),
    (-4220,
    7795, -4640), (8576, 1760, -4843)), 1, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0401 : BasePool := (.leaf ⟨((-5365, -4280, -7280),
    (-8120,
    245, 5840), (-2320, 9040, -3605)), 4, 0, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0402 : BasePool := (.node gPool8p96_pool96_part_0400
    gPool8p96_pool96_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0403 : BasePool := (.node gPool8p96_pool96_part_0399
    gPool8p96_pool96_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0404 : BasePool := (.leaf ⟨((2125, -8000, 5620), (-1088,
    -5909, -8000), (9716, 1088, -2125)), 1, 1,
    2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0405 : BasePool := (.leaf ⟨((-4205, -8680, -2660),
    (-1624,
    -2165, 9632), (-8932, 4480, -499)), 3, 3, 8,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0406 : BasePool := (.node gPool8p96_pool96_part_0404
    gPool8p96_pool96_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0407 : BasePool := (.leaf ⟨((-7685, -4756, -4292), (5020,
    -8635, 580), (-3980, -1708, 9019)), 3, 6,
    6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0408 : BasePool := (.leaf ⟨((9715, -580, -2320), (956,
    -7955, 5992), (-2192, -6040, -7669)), 4, 3, 5,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0409 : BasePool := (.node gPool8p96_pool96_part_0407
    gPool8p96_pool96_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0410 : BasePool := (.node gPool8p96_pool96_part_0406
    gPool8p96_pool96_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0411 : BasePool := (.node gPool8p96_pool96_part_0403
    gPool8p96_pool96_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0412 : BasePool := (.node gPool8p96_pool96_part_0396
    gPool8p96_pool96_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0413 : BasePool := (.leaf ⟨((1595, 1060, 9820), (5452,
    -8389, 20), (8236,
    5348, -1915)), 4, 1, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0414 : BasePool := (.leaf ⟨((9715, -2236, -848), (-580,
    -5645, 8240), (-2320, -7952,
    -5611)), 3, 5, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0415 : BasePool := (.node gPool8p96_pool96_part_0413
    gPool8p96_pool96_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0416 : BasePool := (.leaf ⟨((-3539, 8120, 4652), (-1352,
    -5365, 8336), (9260,
    2320, 2995)), 4, 3, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0417 : BasePool := (.leaf ⟨((-3259, 3500, -8788), (4388,
    -7675, -4684), (-8380,
    -5380, 965)), 1, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0418 : BasePool := (.node gPool8p96_pool96_part_0416
    gPool8p96_pool96_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0419 : BasePool := (.node gPool8p96_pool96_part_0415
    gPool8p96_pool96_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0420 : BasePool := (.leaf ⟨((-1363, 9716, -1960), (5684,
    2387, 7880),
    (8120, -40, -5845)), 1, 1, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0421 : BasePool := (.leaf ⟨((7685, 1324, -6268), (-580,
    -9605, -2740), (-6380,
    2468, -7301)), 3, 5, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0422 : BasePool := (.node gPool8p96_pool96_part_0420
    gPool8p96_pool96_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0423 : BasePool := (.leaf ⟨((4235, -2912, -8584), (-4480,
    -8909, 812),
    (-7880, 3500, -5075)), 3, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0424 : BasePool := (.leaf ⟨((7445, 4480, 4960), (1280,
    -8243, 5524), (6560,
    -3476, -6707)), 4, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0425 : BasePool := (.node gPool8p96_pool96_part_0423
    gPool8p96_pool96_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0426 : BasePool := (.node gPool8p96_pool96_part_0422
    gPool8p96_pool96_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0427 : BasePool := (.node gPool8p96_pool96_part_0419
    gPool8p96_pool96_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0428 : BasePool := (.leaf ⟨((-2583, 3510, 9006), (7506,
    -5145, 4158), (6090, 7830, -1305)), 0, 2, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0429 : BasePool := (.leaf ⟨((4595, 2960, -8380), (-8848,
    2411,
    -4000), (836, 9248, 3725)), 1, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0430 : BasePool := (.node gPool8p96_pool96_part_0428
    gPool8p96_pool96_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0431 : BasePool := (.leaf ⟨((-3955, 1760, 9020), (-9152,
    139,
    -4040), (-836, -9848, 1555)), 1, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0432 : BasePool := (.leaf ⟨((1709, 3212, 9320), (-5300,
    8275,
    -1880), (-8312, -4616, 3115)), 1, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0433 : BasePool := (.node gPool8p96_pool96_part_0431
    gPool8p96_pool96_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0434 : BasePool := (.node gPool8p96_pool96_part_0430
    gPool8p96_pool96_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0435 : BasePool := (.leaf ⟨((-9107, -2660, -3176),
    (4060, -4205, -8120), (824, -8680, 4907)), 1, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0436 : BasePool := (.leaf ⟨((4973, 2660, 8264), (-3940,
    -7795, 4880), (7736, -5680, -2827)), 1, 2, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0437 : BasePool := (.node gPool8p96_pool96_part_0435
    gPool8p96_pool96_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0438 : BasePool := (.leaf ⟨((-9205, 3920, -40),
    (-1136, -2765, -9548), (-3752, -8780, 2989)), 1, 2, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0439 : BasePool := (.leaf ⟨((5845, -7880, 1960),
    (7784, 6125, 1412), (-2312, 700, 9709)), 1, 2, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0440 : BasePool := (.node gPool8p96_pool96_part_0438
    gPool8p96_pool96_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0441 : BasePool := (.node gPool8p96_pool96_part_0437
    gPool8p96_pool96_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0442 : BasePool := (.node gPool8p96_pool96_part_0434
    gPool8p96_pool96_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0443 : BasePool := (.node gPool8p96_pool96_part_0427
    gPool8p96_pool96_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0444 : BasePool := (.node gPool8p96_pool96_part_0412
    gPool8p96_pool96_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0445 : BasePool := (.leaf ⟨((8261, -3748, 4220), (1460,
    8645, 4820), (-5452, -3364, 7685)), 1, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0446 : BasePool := (.leaf ⟨((725, -5800, 8120), (7048,
    6061,
    3700), (-7064, 5452, 4525)), 1, 4, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0447 : BasePool := (.node gPool8p96_pool96_part_0445
    gPool8p96_pool96_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0448 : BasePool := (.leaf ⟨((5933, -7444, 3080), (-8044,
    -5683, 1760), (440, -3520, -9355)), 1, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0449 : BasePool := (.leaf ⟨((-6805, 4640, -5680), (6752,
    6989, -2380), (2864, -5452, -7885)), 1, 4, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0450 : BasePool := (.node gPool8p96_pool96_part_0448
    gPool8p96_pool96_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0451 : BasePool := (.node gPool8p96_pool96_part_0447
    gPool8p96_pool96_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0452 : BasePool := (.leaf ⟨((-365, -6728, 7396), (-6520,
    5771, 4928), (-7580, -4640, -4595)), 1, 5, 10,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0453 : BasePool := (.leaf ⟨((1595, -9628, 2204), (7540,
    2629, 6028), (-6380, 700, 7675)), 1, 6, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0454 : BasePool := (.node gPool8p96_pool96_part_0452
    gPool8p96_pool96_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0455 : BasePool := (.leaf ⟨((-9395, -944, -3308), (2320,
    5365, -8120), (2540, -8392, -4819)), 1, 6, 22,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0456 : BasePool := (.leaf ⟨((-1925, -4700, -8620), (3308,
    -8581, 3940), (-9244, -2092, 3205)), 2, 1, 12,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0457 : BasePool := (.node gPool8p96_pool96_part_0455
    gPool8p96_pool96_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0458 : BasePool := (.node gPool8p96_pool96_part_0454
    gPool8p96_pool96_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0459 : BasePool := (.node gPool8p96_pool96_part_0451
    gPool8p96_pool96_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0460 : BasePool := (.leaf ⟨((3853, 1540, 9104), (6140,
    -7795, -1280), (6896, 6080,
    -3947)), 2, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0461 : BasePool := (.leaf ⟨((-3763, -4480, 8116), (-8000,
    5995, -400), (-4684, -6640,
    -5837)), 2, 2, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0462 : BasePool := (.node gPool8p96_pool96_part_0460
    gPool8p96_pool96_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0463 : BasePool := (.leaf ⟨((4309, -3080, -8488), (6488,
    -5485, 5284), (-6280,
    -7780, -365)), 2, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0464 : BasePool := (.leaf ⟨((5771, -928, -8120), (1280,
    -9715, 2020), (-8072, -2204,
    -5485)), 2, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0465 : BasePool := (.node gPool8p96_pool96_part_0463
    gPool8p96_pool96_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0466 : BasePool := (.node gPool8p96_pool96_part_0462
    gPool8p96_pool96_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0467 : BasePool := (.leaf ⟨((-773, -836, -9940), (-9836,
    1723, 620),
    (1660, 9820, -955)), 2, 4, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0468 : BasePool := (.leaf ⟨((5995, -2624, 7568), (5120,
    8525, -1100), (-6160,
    4532, 6451)), 2, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0469 : BasePool := (.node gPool8p96_pool96_part_0467
    gPool8p96_pool96_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0470 : BasePool := (.leaf ⟨((9205, -1136, 3752), (3920,
    2765, -8780), (-40,
    9548, 2989)), 2, 5, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0471 : BasePool := (.leaf ⟨((-7405, -2584, -6212),
    (-1880,
    -8075, 5600), (-6460,
    5312, 5491)), 2, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0472 : BasePool := (.node gPool8p96_pool96_part_0470
    gPool8p96_pool96_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0473 : BasePool := (.node gPool8p96_pool96_part_0469
    gPool8p96_pool96_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0474 : BasePool := (.node gPool8p96_pool96_part_0466
    gPool8p96_pool96_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0475 : BasePool := (.node gPool8p96_pool96_part_0459
    gPool8p96_pool96_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0476 : BasePool := (.leaf ⟨((4595, 2960, 8380),
    (3280, 8203, -4696), (-8260, 4904, 2797)), 2, 5, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0477 : BasePool := (.leaf ⟨((-755, 5104, -8572), (1520,
    8555, 4960), (9860, -928, -1421)), 2, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0478 : BasePool := (.node gPool8p96_pool96_part_0476
    gPool8p96_pool96_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0479 : BasePool := (.leaf ⟨((5075, -1624, -8468), (3880,
    9205, 560), (7700, -3568, 5299)), 2, 6, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0480 : BasePool := (.leaf ⟨((5845, 6472, 4904), (3160,
    -7379,
    5972), (7480, -1940, -6355)), 2, 6, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0481 : BasePool := (.node gPool8p96_pool96_part_0479
    gPool8p96_pool96_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0482 : BasePool := (.node gPool8p96_pool96_part_0478
    gPool8p96_pool96_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0483 : BasePool := (.leaf ⟨((-2299, -9332, 2780),
    (-9020, 965, -4220), (3668, -3476, -8635)), 3, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0484 : BasePool := (.leaf ⟨((4987, -484, -8660), (1516,
    -9787, 1420), (-8540, -2020, -4805)), 3, 1, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0485 : BasePool := (.node gPool8p96_pool96_part_0483
    gPool8p96_pool96_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0486 : BasePool := (.leaf ⟨((-1267, -8480, 5156),
    (6080, 3445, 7160), (-7844, 4040, 4717)), 3, 3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0487 : BasePool := (.leaf ⟨((8635, -580, 5020), (5044,
    1595, -8492), (-308, 9860, 1669)), 3, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0488 : BasePool := (.node gPool8p96_pool96_part_0486
    gPool8p96_pool96_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0489 : BasePool := (.node gPool8p96_pool96_part_0485
    gPool8p96_pool96_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0490 : BasePool := (.node gPool8p96_pool96_part_0482
    gPool8p96_pool96_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0491 : BasePool := (.leaf ⟨((9461, -2960,
    1352), (-3248, -8845, 3364), (200, -3620, -9325)), 3, 3, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0492 : BasePool := (.leaf ⟨((8341, -5488, 640),
    (-1520, -1165, 9820), (-5312, -8284, -1805)), 3, 4, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0493 : BasePool := (.node gPool8p96_pool96_part_0491
    gPool8p96_pool96_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0494 : BasePool := (.leaf ⟨((-2411, 9248,
    -2960), (-4000, -3725, -8380), (-8848, -836, 4595)), 3, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0495 : BasePool := (.leaf ⟨((1285, -4756,
    -8708), (4220, -7685, 4820), (-8980, -4292, 1019)), 3, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0496 : BasePool := (.node gPool8p96_pool96_part_0494
    gPool8p96_pool96_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0497 : BasePool := (.node gPool8p96_pool96_part_0493
    gPool8p96_pool96_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0498 : BasePool := (.leaf ⟨((5965, -7888, 1516), (4880,
    2059, -8488), (6380, 5800, 5075)), 3, 5, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0499 : BasePool := (.leaf ⟨((-5075, -6508, 5656), (2900,
    -7469, -5992), (8120, -1400, 5675)), 3, 5, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0500 : BasePool := (.node gPool8p96_pool96_part_0498
    gPool8p96_pool96_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0501 : BasePool := (.leaf ⟨((365, 2152, 9764), (-1880,
    9611,
    -2048), (-9820, -1760, 755)), 3, 6, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0502 : BasePool := (.leaf ⟨((-9485, 2684, -1712), (2180,
    1555, -9640), (-2320, -9512, -2059)), 3, 6, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0503 : BasePool := (.node gPool8p96_pool96_part_0501
    gPool8p96_pool96_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0504 : BasePool := (.node gPool8p96_pool96_part_0500
    gPool8p96_pool96_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0505 : BasePool := (.node gPool8p96_pool96_part_0497
    gPool8p96_pool96_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0506 : BasePool := (.node gPool8p96_pool96_part_0490
    gPool8p96_pool96_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0507 : BasePool := (.node gPool8p96_pool96_part_0475
    gPool8p96_pool96_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0508 : BasePool := (.node gPool8p96_pool96_part_0444
    gPool8p96_pool96_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0509 : BasePool := (.node gPool8p96_pool96_part_0381
    gPool8p96_pool96_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p96_pool96_part_0510 : BasePool := (.node gPool8p96_pool96_part_0254
    gPool8p96_pool96_part_0509)

/-- Generated certificate root. -/
noncomputable def pool96 : BasePool := gPool8p96_pool96_part_0510

theorem pool96_ok : poolValid 23 29 dirs23 dirs29 pool96 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
