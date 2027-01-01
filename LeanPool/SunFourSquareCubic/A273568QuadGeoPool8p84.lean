/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p84 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool84` for the quad geo pool8p84 case. -/
noncomputable abbrev gPool8p84_pool84_part_0000 : BasePool := (.leaf ⟨((7641, 2862, -5790), (6138,
    -6009, 5130), (-2010, -7470, -6345)), 0, 4, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0001 : BasePool := (.leaf ⟨((4617, -8406, 2850), (-7470,
    -5415, -3870), (4794, -342, -8775)), 0, 4, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0002 : BasePool := (.node gPool8p84_pool84_part_0000
    gPool8p84_pool84_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0003 : BasePool := (.leaf ⟨((5485, 7780, 3080),
    (-2020, 4805, -8540), (-8120, 4060, 4205)), 2, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0004 : BasePool := (.leaf ⟨((6615, -6030, -4470),
    (-3078, 3255, -8946), (6846, 7290, 297)), 0, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0005 : BasePool := (.node gPool8p84_pool84_part_0003
    gPool8p84_pool84_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0006 : BasePool := (.node gPool8p84_pool84_part_0002
    gPool8p84_pool84_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0007 : BasePool := (.leaf ⟨((-1959,
    -9810, 162), (3510, -855, -9330), (9162, -1770, 3609)), 0, 3, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0008 : BasePool := (.leaf ⟨((-5337, -8334,
    -1470), (6570, -2985, -6930), (5334, -4662, 7065)), 0, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0009 : BasePool := (.node gPool8p84_pool84_part_0007
    gPool8p84_pool84_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0010 : BasePool := (.leaf ⟨((-2871,
    4878, 8250), (522, 8679, -4950), (-9570, -990, -2745)), 0, 4, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0011 : BasePool := (.leaf ⟨((5145, 8370,
    -1890), (-7830, 5481, 2958), (3510, -42, 9369)), 0, 5, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0012 : BasePool := (.node gPool8p84_pool84_part_0010
    gPool8p84_pool84_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0013 : BasePool := (.node gPool8p84_pool84_part_0009
    gPool8p84_pool84_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0014 : BasePool := (.node gPool8p84_pool84_part_0006
    gPool8p84_pool84_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0015 : BasePool := (.leaf ⟨((-1065, 9738, 2034), (4770,
    2295, -8490), (-8730, 66, -4887)), 0, 5, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0016 : BasePool := (.leaf ⟨((5645, -6940, -4480), (8260,
    4795, 2980), (80, -5380, 8435)), 1, 0, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0017 : BasePool := (.node gPool8p84_pool84_part_0015
    gPool8p84_pool84_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0018 : BasePool := (.leaf ⟨((1525, -8600, 4880), (-9880,
    -1525, 400), (400, -4880, -8725)), 2, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0019 : BasePool := (.leaf ⟨((-1431, 8358, -5310), (-2958,
    -5481, -7830), (-9450, 450, 3255)), 0, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0020 : BasePool := (.node gPool8p84_pool84_part_0018
    gPool8p84_pool84_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0021 : BasePool := (.node gPool8p84_pool84_part_0017
    gPool8p84_pool84_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0022 : BasePool := (.leaf ⟨((1575, 5250, 8370), (8166,
    -5463, 1890), (5562, 6534, -5145)), 0, 4, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0023 : BasePool := (.leaf ⟨((2675, 7120, 6500), (-8000,
    -2125, 5620), (5380, -6700, 5125)), 3, 0, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0024 : BasePool := (.node gPool8p84_pool84_part_0022
    gPool8p84_pool84_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0025 : BasePool := (.leaf ⟨((-4411, -4180, -7948), (7652,
    2885, -5764), (4700, -8620, 1925)), 1, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0026 : BasePool := (.leaf ⟨((1067, -9640, 2456), (-5240,
    1555, 8380), (-8456, -2180, -4883)), 1, 2, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0027 : BasePool := (.node gPool8p84_pool84_part_0025
    gPool8p84_pool84_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0028 : BasePool := (.node gPool8p84_pool84_part_0024
    gPool8p84_pool84_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0029 : BasePool := (.node gPool8p84_pool84_part_0021
    gPool8p84_pool84_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0030 : BasePool := (.node gPool8p84_pool84_part_0014
    gPool8p84_pool84_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0031 : BasePool := (.leaf ⟨((-3923, -5900, -7064),
    (-6860,
    -3245, 6520), (-6136,
    7400, -2773)), 1, 2, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0032 : BasePool := (.leaf ⟨((-1331, 400, -9908), (-9808,
    -1525, 1256), (-1460,
    9880, 595)), 1, 2, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0033 : BasePool := (.node gPool8p84_pool84_part_0031
    gPool8p84_pool84_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0034 : BasePool := (.leaf ⟨((-5683, 5900, 5744), (8180,
    3245, 4760), (944,
    7400, -6667)), 1, 3, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0035 : BasePool := (.leaf ⟨((3149, -9460, -832), (9332,
    3245, -1576), (1760, -280,
    9845)), 1, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0036 : BasePool := (.node gPool8p84_pool84_part_0034
    gPool8p84_pool84_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0037 : BasePool := (.node gPool8p84_pool84_part_0033
    gPool8p84_pool84_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0038 : BasePool := (.leaf ⟨((7979, 5720, 1928), (-1672,
    5165, -8404),
    (-5800, 6380, 5075)), 1, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0039 : BasePool := (.leaf ⟨((-763, 7220, 6884), (-9860,
    -1595, 580), (1516,
    -6740, 7237)), 1, 3, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0040 : BasePool := (.node gPool8p84_pool84_part_0038
    gPool8p84_pool84_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0041 : BasePool := (.leaf ⟨((3277, -8000, -5036), (4640,
    6005, -6520),
    (8236, -200, 5677)), 1, 3, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0042 : BasePool := (.leaf ⟨((-1163, 8800, -4616), (9920,
    755, -1060), (-584,
    -4700, -8813)), 1, 3, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0043 : BasePool := (.node gPool8p84_pool84_part_0041
    gPool8p84_pool84_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0044 : BasePool := (.node gPool8p84_pool84_part_0040
    gPool8p84_pool84_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0045 : BasePool := (.node gPool8p84_pool84_part_0037
    gPool8p84_pool84_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0046 : BasePool := (.leaf ⟨((-3347, -6920, -6404), (-680,
    6955, -7160), (9404, -1960, -2797)), 1, 3, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0047 : BasePool := (.leaf ⟨((5261, 5180, 6752), (8252,
    -1165,
    -5536), (-2080, 8480, -4885)), 1, 3, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0048 : BasePool := (.node gPool8p84_pool84_part_0046
    gPool8p84_pool84_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0049 : BasePool := (.leaf ⟨((-8149, -4168, 4040), (-5800,
    6125, -5380), (-232, -6724, -7405)), 1, 4, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0050 : BasePool := (.leaf ⟨((-725, -9800, -1880), (-232,
    1901, -9820), (9976, -668, -365)), 1, 4, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0051 : BasePool := (.node gPool8p84_pool84_part_0049
    gPool8p84_pool84_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0052 : BasePool := (.node gPool8p84_pool84_part_0048
    gPool8p84_pool84_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0053 : BasePool := (.leaf ⟨((8939, 4448, -640),
    (4000, -8525, -3380), (-2048, 2764, -9395)), 1, 4, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0054 : BasePool := (.leaf ⟨((1715, 8780, -4480),
    (3892, -4781, -7880), (-9056, -392, -4235)), 1, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0055 : BasePool := (.node gPool8p84_pool84_part_0053
    gPool8p84_pool84_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0056 : BasePool := (.leaf ⟨((6541, -7088,
    -2660), (4880, 6635, -5680), (5788, 2416, 7795)), 1, 4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0057 : BasePool := (.leaf ⟨((3245, -9160,
    -2380), (3688, 3541, -8600), (8716, 1912, 4525)), 1, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0058 : BasePool := (.node gPool8p84_pool84_part_0056
    gPool8p84_pool84_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0059 : BasePool := (.node gPool8p84_pool84_part_0055
    gPool8p84_pool84_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0060 : BasePool := (.node gPool8p84_pool84_part_0052
    gPool8p84_pool84_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0061 : BasePool := (.node gPool8p84_pool84_part_0045
    gPool8p84_pool84_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0062 : BasePool := (.node gPool8p84_pool84_part_0030
    gPool8p84_pool84_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0063 : BasePool := (.leaf ⟨((6293, 3776, 6800), (-7424,
    307,
    6700), (2320, -9260, 2995)), 1, 4, 17,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0064 : BasePool := (.leaf ⟨((-7693, -6076, 2000), (-1724,
    -1043, -9800), (6160, -7880, -245)), 1, 4, 18,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0065 : BasePool := (.node gPool8p84_pool84_part_0063
    gPool8p84_pool84_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0066 : BasePool := (.leaf ⟨((-251, -9932, 1180), (4220,
    965,
    9020), (-9068, 724, 4165)), 1, 4, 19,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0067 : BasePool := (.leaf ⟨((2059, 7888, 5800), (4880,
    -5965, 6380), (8488, 1516, -5075)), 1, 4, 22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0068 : BasePool := (.node gPool8p84_pool84_part_0066
    gPool8p84_pool84_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0069 : BasePool := (.node gPool8p84_pool84_part_0065
    gPool8p84_pool84_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0070 : BasePool := (.leaf ⟨((-2699, 8032, 5320), (-3520,
    -5965, 7220), (8968, 76, 4435)), 1, 4, 23,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0071 : BasePool := (.leaf ⟨((1525, -8144, 5608), (-4880,
    -5555, -6740), (8600, -1708, -4819)), 1, 5, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0072 : BasePool := (.node gPool8p84_pool84_part_0070
    gPool8p84_pool84_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0073 : BasePool := (.leaf ⟨((8845, 4672, 196), (-4640,
    8821,
    -872), (-580, 680, 9965)), 1, 5, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0074 : BasePool := (.leaf ⟨((4805, -3508, -8044), (4060,
    9019, -1508), (7780, -2540, 5755)), 1, 5, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0075 : BasePool := (.node gPool8p84_pool84_part_0073
    gPool8p84_pool84_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0076 : BasePool := (.node gPool8p84_pool84_part_0072
    gPool8p84_pool84_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0077 : BasePool := (.node gPool8p84_pool84_part_0069
    gPool8p84_pool84_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0078 : BasePool := (.leaf ⟨((-3205, 8324, 4532), (-7220,
    955, -6860), (-6140, -5468, 5701)),
    1, 5, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0079 : BasePool := (.leaf ⟨((2555, -1396, 9572), (2020,
    -9605, -1940), (9460, 2428, -2171)), 1, 5,
    8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0080 : BasePool := (.node gPool8p84_pool84_part_0078
    gPool8p84_pool84_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0081 : BasePool := (.leaf ⟨((6955, -56, 7192), (-680,
    -9965,
    580), (7160, -892, -6931)), 1, 5,
    13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0082 : BasePool := (.leaf ⟨((-4435, -76, -8968), (7220,
    -5965, -3520), (-5320, -8032, 2699)), 1, 5, 13,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0083 : BasePool := (.node gPool8p84_pool84_part_0081
    gPool8p84_pool84_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0084 : BasePool := (.node gPool8p84_pool84_part_0080
    gPool8p84_pool84_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0085 : BasePool := (.leaf ⟨((-3725, -836, -9248), (-8380,
    4595, 2960), (4000, 8848, -2411)),
    1, 5, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0086 : BasePool := (.leaf ⟨((2885, 9404, -1828), (20,
    -1915,
    -9820), (-9580, 2828, -571)), 1, 5,
    19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0087 : BasePool := (.node gPool8p84_pool84_part_0085
    gPool8p84_pool84_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0088 : BasePool := (.leaf ⟨((-4795, 7340, 4820), (6940,
    -197, 7204), (5380, 6796, -4997)), 1, 5,
    20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0089 : BasePool := (.leaf ⟨((-9365, -2048, -2864), (3520,
    -5261, -7748), (80, -8260, 5645)), 1, 5, 20,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0090 : BasePool := (.node gPool8p84_pool84_part_0088
    gPool8p84_pool84_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0091 : BasePool := (.node gPool8p84_pool84_part_0087
    gPool8p84_pool84_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0092 : BasePool := (.node gPool8p84_pool84_part_0084
    gPool8p84_pool84_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0093 : BasePool := (.node gPool8p84_pool84_part_0077
    gPool8p84_pool84_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0094 : BasePool := (.leaf ⟨((-3115, 8312, 4616), (9320,
    1709, 3212), (1880,
    5300, -8275)), 1, 5, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0095 : BasePool := (.leaf ⟨((4165, 6820, 6020), (6356,
    2555,
    -7292), (-6508, 6860,
    -3269)), 2, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0096 : BasePool := (.node gPool8p84_pool84_part_0094
    gPool8p84_pool84_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0097 : BasePool := (.leaf ⟨((-1525, -9880, 400), (9064,
    -1235, 4052), (-3952, 980,
    9139)), 2, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0098 : BasePool := (.leaf ⟨((4907, -8680, -824), (8120,
    4205, 4060), (-3176, -2660, 9107)),
    2, 2, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0099 : BasePool := (.node gPool8p84_pool84_part_0097
    gPool8p84_pool84_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0100 : BasePool := (.node gPool8p84_pool84_part_0096
    gPool8p84_pool84_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0101 : BasePool := (.leaf ⟨((2773, -7400, -6136), (-6520,
    3245, -6860), (7064,
    5900, -3923)), 2, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0102 : BasePool := (.leaf ⟨((7795, 5680, 2660), (-2416,
    6635, -7088), (-5788, 4880,
    6541)), 2, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0103 : BasePool := (.node gPool8p84_pool84_part_0101
    gPool8p84_pool84_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0104 : BasePool := (.leaf ⟨((1069, 9940, 392), (-1708,
    -205,
    9856), (9800, -1120,
    1675)), 2, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0105 : BasePool := (.leaf ⟨((-5653, 8240, 496), (3440,
    1805,
    9220), (7504, 5380, -3853)),
    2, 2, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0106 : BasePool := (.node gPool8p84_pool84_part_0104
    gPool8p84_pool84_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0107 : BasePool := (.node gPool8p84_pool84_part_0103
    gPool8p84_pool84_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0108 : BasePool := (.node gPool8p84_pool84_part_0100
    gPool8p84_pool84_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0109 : BasePool := (.leaf ⟨((-5909, -8000, 1088), (1088,
    -2125, -9716),
    (8000, -5620, 2125)), 2, 2, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0110 : BasePool := (.leaf ⟨((1421, 9860, 928), (-5372,
    1555,
    -8296), (-8320,
    680, 5515)), 2, 2, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0111 : BasePool := (.node gPool8p84_pool84_part_0109
    gPool8p84_pool84_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0112 : BasePool := (.leaf ⟨((-4651, 8840, 568), (-1768,
    -1555, 9724), (8680,
    4420, 2285)), 2, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0113 : BasePool := (.leaf ⟨((-725, -8120, -5800), (-8744,
    -2285, 4292), (-4808, 5380,
    -6931)), 2, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0114 : BasePool := (.node gPool8p84_pool84_part_0112
    gPool8p84_pool84_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0115 : BasePool := (.node gPool8p84_pool84_part_0111
    gPool8p84_pool84_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0116 : BasePool := (.leaf ⟨((4435, 5320, 7220), (-2584,
    -6955, 6712),
    (8588, -4840, -1709)), 2, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0117 : BasePool := (.leaf ⟨((2299, -9020, 3668), (9332,
    965,
    -3476), (2780,
    4220, 8635)), 2, 3, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0118 : BasePool := (.node gPool8p84_pool84_part_0116
    gPool8p84_pool84_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0119 : BasePool := (.leaf ⟨((4469, 8840, 1408), (-8008,
    3245, 5044), (4000,
    -3380, 8525)), 2, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0120 : BasePool := (.leaf ⟨((-9485, -2180, -2320),
    (-2684,
    1555, 9512), (-1712,
    9640, -2059)), 2, 3, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0121 : BasePool := (.node gPool8p84_pool84_part_0119
    gPool8p84_pool84_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0122 : BasePool := (.node gPool8p84_pool84_part_0118
    gPool8p84_pool84_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0123 : BasePool := (.node gPool8p84_pool84_part_0115
    gPool8p84_pool84_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0124 : BasePool := (.node gPool8p84_pool84_part_0108
    gPool8p84_pool84_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0125 : BasePool := (.node gPool8p84_pool84_part_0093
    gPool8p84_pool84_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0126 : BasePool := (.node gPool8p84_pool84_part_0062
    gPool8p84_pool84_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0127 : BasePool := (.leaf ⟨((-1043,
    -9800, 1724), (7880, 245, 6160), (-6076, 2000, 7693)), 2, 3, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0128 : BasePool := (.leaf ⟨((6469, -7580,
    -892), (5492, 5435, -6356), (5300, 3620, 7675)), 2, 3, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0129 : BasePool := (.node gPool8p84_pool84_part_0127
    gPool8p84_pool84_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0130 : BasePool := (.leaf ⟨((307, 6700,
    7424), (9260, -2995, 2320), (3776, 6800, -6293)), 2, 3, 22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0131 : BasePool := (.leaf ⟨((7099, 2068, 6740),
    (3100, 7675, -5620), (-6332, 6076, 4805)), 2, 4, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0132 : BasePool := (.node gPool8p84_pool84_part_0130
    gPool8p84_pool84_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0133 : BasePool := (.node gPool8p84_pool84_part_0129
    gPool8p84_pool84_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0134 : BasePool := (.leaf ⟨((-3973,
    -8236, 4060), (6236, 827, 7780), (-6740, 5620, 4805)), 2, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0135 : BasePool := (.leaf ⟨((-9901, -1432,
    -140), (-680, 5515, -8320), (1268, -8224, -5555)), 2, 4, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0136 : BasePool := (.node gPool8p84_pool84_part_0134
    gPool8p84_pool84_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0137 : BasePool := (.leaf ⟨((-9043, -76,
    -4280), (-4276, -307, 9040), (-200, 10000, 245)), 2, 4, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0138 : BasePool := (.leaf ⟨((3221, 5072, -8000),
    (80, 8435, 5380), (9472, -1796, 2675)), 2, 4, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0139 : BasePool := (.node gPool8p84_pool84_part_0137
    gPool8p84_pool84_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0140 : BasePool := (.node gPool8p84_pool84_part_0136
    gPool8p84_pool84_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0141 : BasePool := (.node gPool8p84_pool84_part_0133
    gPool8p84_pool84_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0142 : BasePool := (.leaf ⟨((9589,
    2848, 200), (-1280, 4915, -8620), (-2552, 8236, 5075)), 2, 4, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0143 : BasePool := (.leaf ⟨((-1291, 4088,
    9040), (-4360, 7955, -4220), (-8912, -4484, 755)), 2, 4, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0144 : BasePool := (.node gPool8p84_pool84_part_0142
    gPool8p84_pool84_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0145 : BasePool := (.leaf ⟨((-7493,
    -4676, 4700), (-6476, 3643, -6700), (1420, -8060, -5755)), 2, 4, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0146 : BasePool := (.leaf ⟨((-7405,
    -6460, -1880), (4220, -6637, 6184), (-5240, 3784, 7637)), 2, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0147 : BasePool := (.node gPool8p84_pool84_part_0145
    gPool8p84_pool84_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0148 : BasePool := (.node gPool8p84_pool84_part_0144
    gPool8p84_pool84_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0149 : BasePool := (.leaf ⟨((-755, 8800, 4700), (1760,
    4757,
    -8624), (-9820, 176, -1907)), 2, 5, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0150 : BasePool := (.leaf ⟨((6355,
    7720, -340), (6040, -5237, -6016), (-4820, 3616, -7987)), 2, 5, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0151 : BasePool := (.node gPool8p84_pool84_part_0149
    gPool8p84_pool84_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0152 : BasePool := (.leaf ⟨((-3245, -8840, 3380), (-2600,
    -2603, -9304), (9100, -3896, -1453)), 2, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0153 : BasePool := (.leaf ⟨((-4045, -6796, -6128), (1420,
    -7085, 6920), (-9040, 1928, 3829)), 2, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0154 : BasePool := (.node gPool8p84_pool84_part_0152
    gPool8p84_pool84_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0155 : BasePool := (.node gPool8p84_pool84_part_0151
    gPool8p84_pool84_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0156 : BasePool := (.node gPool8p84_pool84_part_0148
    gPool8p84_pool84_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0157 : BasePool := (.node gPool8p84_pool84_part_0141
    gPool8p84_pool84_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0158 : BasePool := (.leaf ⟨((8635, 2548, 4364), (4220,
    -8389, -3452), (2780, 4820, -8315)),
    2, 5, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0159 : BasePool := (.leaf ⟨((1715, -9712, 1684), (-2320,
    -2059, -9512), (9580, 1240, -2605)), 2,
    5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0160 : BasePool := (.node gPool8p84_pool84_part_0158
    gPool8p84_pool84_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0161 : BasePool := (.leaf ⟨((-8005, 596, -5972), (5380,
    5125, -6700), (2660, -8572, -4421)),
    2, 5, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0162 : BasePool := (.leaf ⟨((-8635, -4220, 2780), (3476,
    -965, 9332), (-3668, 9020, 2299)), 3, 3,
    1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0163 : BasePool := (.node gPool8p84_pool84_part_0161
    gPool8p84_pool84_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0164 : BasePool := (.node gPool8p84_pool84_part_0160
    gPool8p84_pool84_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0165 : BasePool := (.leaf ⟨((-3451, -2900, -8932),
    (-3332,
    9275, -1724), (8780, 2380,
    -4165)), 3, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0166 : BasePool := (.leaf ⟨((-9365, -3520, -80), (2176,
    -5965, 7732), (-2768, 7220, 6349)),
    3, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0167 : BasePool := (.node gPool8p84_pool84_part_0165
    gPool8p84_pool84_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0168 : BasePool := (.leaf ⟨((-3443, 6560, 6724), (-6560,
    -6805, 3280), (6724, -3280,
    6643)), 3, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0169 : BasePool := (.leaf ⟨((-1915, 9820, 20), (8236,
    1595,
    5452), (5348, 1060, -8389)), 3,
    3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0170 : BasePool := (.node gPool8p84_pool84_part_0168
    gPool8p84_pool84_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0171 : BasePool := (.node gPool8p84_pool84_part_0167
    gPool8p84_pool84_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0172 : BasePool := (.node gPool8p84_pool84_part_0164
    gPool8p84_pool84_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0173 : BasePool := (.leaf ⟨((1331, 8992, -4180), (5120,
    -4235, -7480),
    (-8492, -1144, -5165)), 3, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0174 : BasePool := (.leaf ⟨((7435, 1520, 6520), (-3632,
    9101, 2020),
    (-5624, -3868, 7315)), 3, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0175 : BasePool := (.node gPool8p84_pool84_part_0173
    gPool8p84_pool84_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0176 : BasePool := (.leaf ⟨((3307, -9376, 1120), (8224,
    3443, 4540),
    (-4640, -580, 8845)), 3, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0177 : BasePool := (.leaf ⟨((-6139, -6548, -4420),
    (-7900,
    5125, 3380), (52,
    5564, -8315)), 3, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0178 : BasePool := (.node gPool8p84_pool84_part_0176
    gPool8p84_pool84_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0179 : BasePool := (.node gPool8p84_pool84_part_0175
    gPool8p84_pool84_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0180 : BasePool := (.leaf ⟨((-4781, -3892, -7880),
    (-8780,
    1715,
    4480), (-392, 9056, -4235)), 3, 4, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0181 : BasePool := (.leaf ⟨((-4205, -8932, 1624), (-8540,
    4499,
    2632), (-3080, -280, -9515)), 3, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0182 : BasePool := (.node gPool8p84_pool84_part_0180
    gPool8p84_pool84_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0183 : BasePool := (.leaf ⟨((8645, 4468, 2324), (4060,
    -3451,
    -8468), (-2980, 8260, -4795)), 3, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0184 : BasePool := (.leaf ⟨((1555, 2180, 9640), (8380,
    4883,
    -2456),
    (-5240, 8456, -1067)), 3, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0185 : BasePool := (.node gPool8p84_pool84_part_0183
    gPool8p84_pool84_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0186 : BasePool := (.node gPool8p84_pool84_part_0182
    gPool8p84_pool84_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0187 : BasePool := (.node gPool8p84_pool84_part_0179
    gPool8p84_pool84_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0188 : BasePool := (.node gPool8p84_pool84_part_0172
    gPool8p84_pool84_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0189 : BasePool := (.node gPool8p84_pool84_part_0157
    gPool8p84_pool84_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0190 : BasePool := (.leaf ⟨((4235,
    -9056, 392), (-4480, -1715, 8780), (-7880, -3892, -4781)), 3, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0191 : BasePool := (.leaf ⟨((-2555,
    -4060, -8780), (6860, -7163, 1316), (-6820, -5684, 4613)), 3, 5, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0192 : BasePool := (.node gPool8p84_pool84_part_0190
    gPool8p84_pool84_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0193 : BasePool := (.leaf ⟨((-4235, -8992, 1144), (-5120,
    1331, -8492), (7480, -4180, -5165)), 3, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0194 : BasePool := (.leaf ⟨((-595, -9908, 1256), (-1460,
    1331, 9808), (-9880, 400, -1525)), 3, 5, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0195 : BasePool := (.node gPool8p84_pool84_part_0193
    gPool8p84_pool84_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0196 : BasePool := (.node gPool8p84_pool84_part_0192
    gPool8p84_pool84_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0197 : BasePool := (.leaf ⟨((4987, 8180, -2884), (-7300,
    5755, 3700), (4684, 260, 8837)), 4, 2, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0198 : BasePool := (.leaf ⟨((-6349, -6860, 3568), (-5068,
    205, -8624), (5840, -7280, -3605)), 4, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0199 : BasePool := (.node gPool8p84_pool84_part_0197
    gPool8p84_pool84_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0200 : BasePool := (.leaf ⟨((4421, 6700, -5972), (8572,
    -5125, 596), (-2660, -5380, -8005)), 4, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0201 : BasePool := (.leaf ⟨((-1915, 9820, -20), (8236,
    1595,
    -5452), (-5348, -1060, -8389)), 4, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0202 : BasePool := (.node gPool8p84_pool84_part_0200
    gPool8p84_pool84_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0203 : BasePool := (.node gPool8p84_pool84_part_0199
    gPool8p84_pool84_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0204 : BasePool := (.node gPool8p84_pool84_part_0196
    gPool8p84_pool84_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0205 : BasePool := (.leaf ⟨((3221, -8000, -5072), (9472,
    2675, 1796), (-80, -5380, 8435)),
    4, 2, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0206 : BasePool := (.leaf ⟨((827, 5620, 8236), (7780,
    4805,
    -4060), (-6236, 6740, -3973)), 4, 2,
    18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0207 : BasePool := (.node gPool8p84_pool84_part_0205
    gPool8p84_pool84_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0208 : BasePool := (.leaf ⟨((4909, -8680, 812), (4088,
    3115,
    8584), (-7700, -3880, 5075)), 4, 2,
    20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0209 : BasePool := (.leaf ⟨((-3541, 9160, 1912), (3688,
    3245, -8716), (-8600, -2380, -4525)), 4, 2, 20,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0210 : BasePool := (.node gPool8p84_pool84_part_0208
    gPool8p84_pool84_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0211 : BasePool := (.node gPool8p84_pool84_part_0207
    gPool8p84_pool84_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0212 : BasePool := (.leaf ⟨((1939, -2980, -9352), (548,
    -9485, 3136), (-9800, -1120,
    -1675)), 4, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0213 : BasePool := (.leaf ⟨((-365, -7780, -6280), (-5284,
    5485, -6488), (8488, 3080,
    -4309)), 4, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0214 : BasePool := (.node gPool8p84_pool84_part_0212
    gPool8p84_pool84_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0215 : BasePool := (.leaf ⟨((1555, -9880, 260), (-3016,
    -725, -9512), (9412, 1400,
    -3091)), 4, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0216 : BasePool := (.leaf ⟨((5165, 4180, 7480), (-3476,
    9005, -2632), (-7832, -1240,
    6101)), 4, 3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0217 : BasePool := (.node gPool8p84_pool84_part_0215
    gPool8p84_pool84_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0218 : BasePool := (.node gPool8p84_pool84_part_0214
    gPool8p84_pool84_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0219 : BasePool := (.node gPool8p84_pool84_part_0211
    gPool8p84_pool84_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0220 : BasePool := (.node gPool8p84_pool84_part_0204
    gPool8p84_pool84_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0221 : BasePool := (.leaf ⟨((755, -9920, 1060), (-6976,
    235, 7168), (-7132, -1280, -6899)), 4, 3, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0222 : BasePool := (.leaf ⟨((-3973, -6740, -6236),
    (-4060,
    -4805, 7780), (-8236, 5620, -827)), 4, 3, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0223 : BasePool := (.node gPool8p84_pool84_part_0221
    gPool8p84_pool84_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0224 : BasePool := (.leaf ⟨((-6317, -6280, 4556),
    (200, -6005, -8000), (7756, -4960, 3917)), 4, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0225 : BasePool := (.leaf ⟨((-6133, -5720, -5456),
    (-5720, -1555, 8060), (-5456, 8060, -2317)), 4, 3, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0226 : BasePool := (.node gPool8p84_pool84_part_0224
    gPool8p84_pool84_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0227 : BasePool := (.node gPool8p84_pool84_part_0223
    gPool8p84_pool84_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0228 : BasePool := (.leaf ⟨((-5621,
    -280, -8272), (5528, 7315, -4004), (6160, -6820, -3955)), 4, 3, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0229 : BasePool := (.leaf ⟨((-9019,
    -2708, -3380), (-4060, 8005, 4420), (1508, 5356, -8315)), 4, 4, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0230 : BasePool := (.node gPool8p84_pool84_part_0228
    gPool8p84_pool84_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0231 : BasePool := (.leaf ⟨((-5459, 8312, 1100), (-7480,
    -4235, -5120), (-3788, -3616, 8525)), 4, 4, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0232 : BasePool := (.leaf ⟨((-1747, 2296, 9580), (-4696,
    -8747, 1240), (8660, -4280, 2605)), 4, 4, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0233 : BasePool := (.node gPool8p84_pool84_part_0231
    gPool8p84_pool84_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0234 : BasePool := (.node gPool8p84_pool84_part_0230
    gPool8p84_pool84_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0235 : BasePool := (.node gPool8p84_pool84_part_0227
    gPool8p84_pool84_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0236 : BasePool := (.leaf ⟨((3221, 9472, -80), (-8000,
    2675,
    -5380), (-5072, 1796, 8435)), 4, 4,
    10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0237 : BasePool := (.leaf ⟨((-6635, -7120, -2320), (7312,
    -5491, -4060), (1616, -4388, 8845)), 4, 4, 17,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0238 : BasePool := (.node gPool8p84_pool84_part_0236
    gPool8p84_pool84_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0239 : BasePool := (.leaf ⟨((5755, 260, 8180), (-5972,
    6971,
    3980), (-5596, -7172, 4165)), 4, 4, 20,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0240 : BasePool := (.leaf ⟨((-4411, 7948, 4180), (4700,
    -1925, 8620), (7652, 5764, -2885)), 4, 4, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0241 : BasePool := (.node gPool8p84_pool84_part_0239
    gPool8p84_pool84_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0242 : BasePool := (.node gPool8p84_pool84_part_0238
    gPool8p84_pool84_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0243 : BasePool := (.leaf ⟨((7065, -1470, -6930), (2982,
    9495, 1026), (6426, -2790, 7143)), 0, 2,
    12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0244 : BasePool := (.leaf ⟨((5625, -6222, 5454), (-6630,
    -7335, -1530), (4950, -2754, -8247)), 0, 5, 8,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0245 : BasePool := (.node gPool8p84_pool84_part_0243
    gPool8p84_pool84_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0246 : BasePool := (.leaf ⟨((7099, -6740, -2068), (6332,
    4805, 6076), (-3100, -5620, 7675)), 2, 2,
    24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0247 : BasePool := (.leaf ⟨((-6637, -7480, 316), (-200,
    -245, -10000), (7484, -6640, 13)), 2, 3, 15,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0248 : BasePool := (.node gPool8p84_pool84_part_0246
    gPool8p84_pool84_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0249 : BasePool := (.node gPool8p84_pool84_part_0245
    gPool8p84_pool84_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0250 : BasePool := (.node gPool8p84_pool84_part_0242
    gPool8p84_pool84_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0251 : BasePool := (.node gPool8p84_pool84_part_0235
    gPool8p84_pool84_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0252 : BasePool := (.node gPool8p84_pool84_part_0220
    gPool8p84_pool84_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0253 : BasePool := (.node gPool8p84_pool84_part_0189
    gPool8p84_pool84_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0254 : BasePool := (.node gPool8p84_pool84_part_0126
    gPool8p84_pool84_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0255 : BasePool := (.leaf ⟨((2197, 3520, 9104),
    (8320, -5555, 140), (5104, 7540, -4147)), 2, 3, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0256 : BasePool := (.leaf ⟨((-6635, -4304, 6128), (-4880,
    -3725, -7900), (5680, -8228, 371)), 2, 5, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0257 : BasePool := (.node gPool8p84_pool84_part_0255
    gPool8p84_pool84_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0258 : BasePool := (.leaf ⟨((-6005, 8000, -200),
    (4960, 3917, 7756), (6280, 4556, -6317)), 3, 5, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0259 : BasePool := (.leaf ⟨((-8315, -2188, 5116), (5380,
    -5509, 6388), (1420, 8060, 5755)), 3, 5, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0260 : BasePool := (.node gPool8p84_pool84_part_0258
    gPool8p84_pool84_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0261 : BasePool := (.node gPool8p84_pool84_part_0257
    gPool8p84_pool84_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0262 : BasePool := (.leaf ⟨((2605, -1240,
    9580), (-4360, -9005, 20), (8620, -4180, -2885)), 3, 0, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0263 : BasePool := (.leaf ⟨((-4045, 1420,
    -9040), (6796, 7085, -1928), (6128, -6920, -3829)), 3, 3, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0264 : BasePool := (.node gPool8p84_pool84_part_0262
    gPool8p84_pool84_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0265 : BasePool := (.leaf ⟨((-9715,
    2080, -1180), (-1856, -3445, 9208), (1508, 9160, 3731)), 3, 3, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0266 : BasePool := (.leaf ⟨((-5365,
    -3920, -7480), (-5104, -5555, 6572), (-6728, 7340, 979)), 3, 3, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0267 : BasePool := (.node gPool8p84_pool84_part_0265
    gPool8p84_pool84_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0268 : BasePool := (.node gPool8p84_pool84_part_0264
    gPool8p84_pool84_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0269 : BasePool := (.node gPool8p84_pool84_part_0261
    gPool8p84_pool84_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0270 : BasePool := (.leaf ⟨((-5365, -2320, -8120),
    (-7280,
    -3605, 5840), (-4280, 9040, 245)), 2, 0, 15,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0271 : BasePool := (.leaf ⟨((2169, -2010, -9558), (2850,
    9495, -1350), (9342, -2430, 2631)), 0, 2, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0272 : BasePool := (.node gPool8p84_pool84_part_0270
    gPool8p84_pool84_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0273 : BasePool := (.leaf ⟨((-4455, -3630, -8190),
    (-6090,
    -5481, 5742), (-6570, 7542, 231)), 0, 5, 3,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0274 : BasePool := (.leaf ⟨((-3255, -2214, 9198), (5310,
    7623, 3714), (-7830, 6090, -1305)), 0, 5, 12,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0275 : BasePool := (.node gPool8p84_pool84_part_0273
    gPool8p84_pool84_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0276 : BasePool := (.node gPool8p84_pool84_part_0272
    gPool8p84_pool84_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0277 : BasePool := (.leaf ⟨((4085, -7120, -5720), (-9104,
    -2675, -3172), (728, 6500,
    -7571)), 2, 2, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0278 : BasePool := (.leaf ⟨((4421, -6700, -5972), (-8572,
    -5125, -596), (-2660, 5380,
    -8005)), 2, 2, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0279 : BasePool := (.node gPool8p84_pool84_part_0277
    gPool8p84_pool84_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0280 : BasePool := (.leaf ⟨((-1555, 2180, 9640), (2684,
    9485, -1712), (-9512,
    2320, -2059)), 2, 3, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0281 : BasePool := (.leaf ⟨((7853, 200, 6196), (6040,
    2005,
    -7720), (-1396, 9800,
    1453)), 2, 3, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0282 : BasePool := (.node gPool8p84_pool84_part_0280
    gPool8p84_pool84_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0283 : BasePool := (.node gPool8p84_pool84_part_0279
    gPool8p84_pool84_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0284 : BasePool := (.node gPool8p84_pool84_part_0276
    gPool8p84_pool84_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0285 : BasePool := (.node gPool8p84_pool84_part_0269
    gPool8p84_pool84_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0286 : BasePool := (.leaf ⟨((3835, -2180, -8980), (-5036,
    -8645, -52), (-7748, 4540, -4411)), 2, 3, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0287 : BasePool := (.leaf ⟨((4595, -2332, -8576), (-2660,
    8851, -3832), (8480, 4040, 3445)), 2, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0288 : BasePool := (.node gPool8p84_pool84_part_0286
    gPool8p84_pool84_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0289 : BasePool := (.leaf ⟨((2245, -3500, -9100),
    (-5180, 7483, -4156), (8260, 5644, -133)), 2, 5, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0290 : BasePool := (.leaf ⟨((3245, -2600, -9100),
    (-8840, 2603, -3896), (3380, 9304, -1453)), 3, 5, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0291 : BasePool := (.node gPool8p84_pool84_part_0289
    gPool8p84_pool84_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0292 : BasePool := (.node gPool8p84_pool84_part_0288
    gPool8p84_pool84_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0293 : BasePool := (.leaf ⟨((-6955,
    5320, 4840), (2584, -4435, 8588), (6712, 7220, 1709)), 4, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0294 : BasePool := (.leaf ⟨((-5845, 6296,
    5128), (-6520, -7405, 1660), (4840, -2372, 8429)), 2, 5, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0295 : BasePool := (.node gPool8p84_pool84_part_0293
    gPool8p84_pool84_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0296 : BasePool := (.leaf ⟨((4915,
    -7664, 4148), (-4880, 1525, 8600), (-7220, -6248, -2989)), 2, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0297 : BasePool := (.leaf ⟨((-5995,
    -5120, 6160), (2624, -8525, -4532), (7568, -1100, 6451)), 4, 3, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0298 : BasePool := (.node gPool8p84_pool84_part_0296
    gPool8p84_pool84_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0299 : BasePool := (.node gPool8p84_pool84_part_0295
    gPool8p84_pool84_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0300 : BasePool := (.node gPool8p84_pool84_part_0292
    gPool8p84_pool84_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0301 : BasePool := (.leaf ⟨((7885, 2380, -5680), (-4276,
    -4525, -7832), (-4432, 8600, -2549)), 2, 3, 24,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0302 : BasePool := (.leaf ⟨((-3443, 2624, -9020), (-2624,
    -9493, -1760), (-9020, 1760, 3955)), 3, 4, 17,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0303 : BasePool := (.node gPool8p84_pool84_part_0301
    gPool8p84_pool84_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0304 : BasePool := (.leaf ⟨((7795, 5020, -3760), (4220,
    -8635, -2780), (-4640, 580, -8845)), 2, 0,
    7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0305 : BasePool := (.leaf ⟨((3321, 4122, -8490), (-1422,
    -8679, -4770), (-9330, 2790, -2295)), 0, 4, 4,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0306 : BasePool := (.node gPool8p84_pool84_part_0304
    gPool8p84_pool84_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0307 : BasePool := (.node gPool8p84_pool84_part_0303
    gPool8p84_pool84_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0308 : BasePool := (.leaf ⟨((-7955, -5180, -3160), (3004,
    1165, -9472), (5272, -8480, 629)),
    2, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0309 : BasePool := (.leaf ⟨((8435, 80, 5380), (304,
    -9995,
    -328), (5372, 440, -8429)), 2, 2, 5,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0310 : BasePool := (.node gPool8p84_pool84_part_0308
    gPool8p84_pool84_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0311 : BasePool := (.leaf ⟨((-7955, -3160, -5180),
    (-5272,
    -629, 8480), (-3004, 9472, -1165)), 3, 4,
    17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0312 : BasePool := (.leaf ⟨((-6085, 532, -7924), (5180,
    -7301, -4468), (-6020, -6820, 4165)), 3, 5, 22,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0313 : BasePool := (.node gPool8p84_pool84_part_0311
    gPool8p84_pool84_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0314 : BasePool := (.node gPool8p84_pool84_part_0310
    gPool8p84_pool84_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0315 : BasePool := (.node gPool8p84_pool84_part_0307
    gPool8p84_pool84_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0316 : BasePool := (.node gPool8p84_pool84_part_0300
    gPool8p84_pool84_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0317 : BasePool := (.node gPool8p84_pool84_part_0285
    gPool8p84_pool84_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0318 : BasePool := (.leaf ⟨((-2059, -1240, 9712), (9512,
    -2605,
    1684), (2320, 9580, 1715)), 2, 3, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0319 : BasePool := (.leaf ⟨((6733, -6740, 3056), (7340,
    5555, -3920),
    (944, 4880, 8683)), 2, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0320 : BasePool := (.node gPool8p84_pool84_part_0318
    gPool8p84_pool84_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0321 : BasePool := (.leaf ⟨((-6061, 440, 7948), (-2552,
    9355, -2464),
    (-7540, -3520, -5555)), 2, 3, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0322 : BasePool := (.leaf ⟨((1595, -5452, 8236), (7540,
    6061, 2552),
    (-6380, 5800, 5075)), 2, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0323 : BasePool := (.node gPool8p84_pool84_part_0321
    gPool8p84_pool84_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0324 : BasePool := (.node gPool8p84_pool84_part_0320
    gPool8p84_pool84_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0325 : BasePool := (.leaf ⟨((6989, 3248, -6380), (4640,
    -8845, 580), (-5452, -3364, -7685)), 2, 4, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0326 : BasePool := (.leaf ⟨((7315, 6820, -280), (-2020,
    2555,
    9460), (6520, -6860, 3245)), 2, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0327 : BasePool := (.node gPool8p84_pool84_part_0325
    gPool8p84_pool84_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0328 : BasePool := (.leaf ⟨((3445, -7160, 6080), (-4360,
    -6955, -5720), (8320, -680, -5515)), 2, 0, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0329 : BasePool := (.leaf ⟨((231, -7542, -6570), (5742,
    5481,
    -6090), (8190, -3630, 4455)), 0, 1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0330 : BasePool := (.node gPool8p84_pool84_part_0328
    gPool8p84_pool84_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0331 : BasePool := (.node gPool8p84_pool84_part_0327
    gPool8p84_pool84_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0332 : BasePool := (.node gPool8p84_pool84_part_0324
    gPool8p84_pool84_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0333 : BasePool := (.leaf ⟨((-2313, 9450,
    2334), (-5166, -3225, 7938), (8250, 630, 5625)), 0, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0334 : BasePool := (.leaf ⟨((7977, -1350, -5886),
    (-3186, -9225, -2202), (-5130, 3630, -7785)), 0, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0335 : BasePool := (.node gPool8p84_pool84_part_0333
    gPool8p84_pool84_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0336 : BasePool := (.leaf ⟨((-855, 7974,
    -5982), (-9810, 393, 1926), (1770, 6030, 7785)), 0, 6, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0337 : BasePool := (.leaf ⟨((2745, -9306, -2442),
    (8910, 3417, -3006), (3630, -1350, 9225)), 0, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0338 : BasePool := (.node gPool8p84_pool84_part_0336
    gPool8p84_pool84_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0339 : BasePool := (.node gPool8p84_pool84_part_0335
    gPool8p84_pool84_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0340 : BasePool := (.leaf ⟨((5655,
    1278, -8154), (7830, 2295, 5790), (2610, -9654, 297)), 0, 6, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0341 : BasePool := (.leaf ⟨((-5491, -5188,
    -6560), (-8260, 4595, 3280), (1312, 7216, -6805)), 2, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0342 : BasePool := (.node gPool8p84_pool84_part_0340
    gPool8p84_pool84_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0343 : BasePool := (.leaf ⟨((-6349,
    -7732, -80), (7220, -5965, 3520), (-2768, 2176, 9365)), 2, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0344 : BasePool := (.leaf ⟨((-5645, -6560,
    -5020), (5408, -7531, 3760), (-6244, -592, 7795)), 2, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0345 : BasePool := (.node gPool8p84_pool84_part_0343
    gPool8p84_pool84_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0346 : BasePool := (.node gPool8p84_pool84_part_0342
    gPool8p84_pool84_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0347 : BasePool := (.node gPool8p84_pool84_part_0339
    gPool8p84_pool84_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0348 : BasePool := (.node gPool8p84_pool84_part_0332
    gPool8p84_pool84_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0349 : BasePool := (.leaf ⟨((-2933, -1544, 9440), (-9544,
    1133, -2780), (-640, -9820, -1805)), 2, 1, 20,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0350 : BasePool := (.leaf ⟨((-8525, -5120, 1100), (2624,
    -5995, -7568), (4532, -6160, 6451)), 2, 2, 11,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0351 : BasePool := (.node gPool8p84_pool84_part_0349
    gPool8p84_pool84_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0352 : BasePool := (.leaf ⟨((9019, 4060, 1508), (-2708,
    8005, -5356), (-3380, 4420, 8315)), 2, 3,
    13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0353 : BasePool := (.leaf ⟨((-9275, -2900, -2380),
    (-3332,
    3451, 8780), (-1724, 8932, -4165)), 2, 4, 1,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0354 : BasePool := (.node gPool8p84_pool84_part_0352
    gPool8p84_pool84_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0355 : BasePool := (.node gPool8p84_pool84_part_0351
    gPool8p84_pool84_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0356 : BasePool := (.leaf ⟨((-2699, 8032, -5320), (-3520,
    -5965, -7220), (-8968, -76, 4435)),
    2, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0357 : BasePool := (.leaf ⟨((-5909, -1088, 8000), (-8000,
    2125, -5620), (-1088, -9716, -2125)), 2,
    4, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0358 : BasePool := (.node gPool8p84_pool84_part_0356
    gPool8p84_pool84_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0359 : BasePool := (.leaf ⟨((7979, 1928, -5720), (-5800,
    5075, -6380), (1672, 8404, 5165)), 2,
    4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0360 : BasePool := (.leaf ⟨((8939, 4448, 640), (4000,
    -8525,
    3380), (2048, -2764, -9395)), 2, 4, 10,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0361 : BasePool := (.node gPool8p84_pool84_part_0359
    gPool8p84_pool84_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0362 : BasePool := (.node gPool8p84_pool84_part_0358
    gPool8p84_pool84_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0363 : BasePool := (.node gPool8p84_pool84_part_0355
    gPool8p84_pool84_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0364 : BasePool := (.leaf ⟨((-7379, -5228, 4280), (-620,
    6835, 7280), (-6728, 5104,
    -5365)), 2, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0365 : BasePool := (.leaf ⟨((-1555, 4040, -9020), (-9848,
    139, 1760), (836, 9152, 3955)),
    2, 4, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0366 : BasePool := (.node gPool8p84_pool84_part_0364
    gPool8p84_pool84_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0367 : BasePool := (.leaf ⟨((5555, -7540, 3520), (-7948,
    -6061, -440), (2464, -2552,
    -9355)), 2, 4, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0368 : BasePool := (.leaf ⟨((-4085, 8536, 3248), (5720,
    5165, -6380), (-7120, -748,
    -6989)), 2, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0369 : BasePool := (.node gPool8p84_pool84_part_0367
    gPool8p84_pool84_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0370 : BasePool := (.node gPool8p84_pool84_part_0366
    gPool8p84_pool84_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0371 : BasePool := (.leaf ⟨((-1555, 2108, -9656), (-6460,
    7181, 2608),
    (7480, 6640, 245)), 2, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0372 : BasePool := (.leaf ⟨((-3725, -4304, 8228), (4880,
    6635, 5680), (-7900,
    6128, -371)), 2, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0373 : BasePool := (.node gPool8p84_pool84_part_0371
    gPool8p84_pool84_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0374 : BasePool := (.leaf ⟨((-1805, 5884, -7888), (-5380,
    6125, 5800), (8240,
    5288, 2059)), 2, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0375 : BasePool := (.leaf ⟨((1925, -8932, -4076), (-2900,
    3451, -8932), (9380, 2900,
    -1925)), 2, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0376 : BasePool := (.node gPool8p84_pool84_part_0374
    gPool8p84_pool84_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0377 : BasePool := (.node gPool8p84_pool84_part_0373
    gPool8p84_pool84_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0378 : BasePool := (.node gPool8p84_pool84_part_0370
    gPool8p84_pool84_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0379 : BasePool := (.node gPool8p84_pool84_part_0363
    gPool8p84_pool84_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0380 : BasePool := (.node gPool8p84_pool84_part_0348
    gPool8p84_pool84_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0381 : BasePool := (.node gPool8p84_pool84_part_0317
    gPool8p84_pool84_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0382 : BasePool := (.leaf ⟨((-8435, -5372,
    -304), (5380, -8429, -328), (-80, -440, 9995)), 2, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0383 : BasePool := (.leaf ⟨((7445, 6656, -608),
    (-4480, 5645, 6940), (4960, -4892, 7181)), 2, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0384 : BasePool := (.node gPool8p84_pool84_part_0382
    gPool8p84_pool84_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0385 : BasePool := (.leaf ⟨((965, -8788, 4684),
    (-8380, -3259, -4388), (5380, -3500, -7675)), 2, 6, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0386 : BasePool := (.leaf ⟨((-4085, -728, 9104),
    (5720, 7571, 3172), (-7120, 6500, -2675)), 2, 6, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0387 : BasePool := (.node gPool8p84_pool84_part_0385
    gPool8p84_pool84_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0388 : BasePool := (.node gPool8p84_pool84_part_0384
    gPool8p84_pool84_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0389 : BasePool := (.leaf ⟨((-4795,
    7340, -4820), (6940, -197, -7204), (-5380, -6796, -4997)), 2, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0390 : BasePool := (.leaf ⟨((-755,
    -4484, 8912), (4220, 7955, 4360), (-9040, 4088, 1291)), 2, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0391 : BasePool := (.node gPool8p84_pool84_part_0389
    gPool8p84_pool84_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0392 : BasePool := (.leaf ⟨((6395,
    -7372, -2204), (2660, -571, 9628), (-7220, -6740, 1595)), 2, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0393 : BasePool := (.leaf ⟨((-685, 7064,
    -7052), (-5720, 5515, 6080), (8180, 4448, 3661)), 2, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0394 : BasePool := (.node gPool8p84_pool84_part_0392
    gPool8p84_pool84_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0395 : BasePool := (.node gPool8p84_pool84_part_0391
    gPool8p84_pool84_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0396 : BasePool := (.node gPool8p84_pool84_part_0388
    gPool8p84_pool84_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0397 : BasePool := (.leaf ⟨((-8635, -5044, -308), (580,
    -1595, 9860), (-5020, 8492, 1669)), 2, 6, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0398 : BasePool := (.leaf ⟨((563, -9716, -2320), (-8716,
    -1613, 4640), (-4880, 1760, -8555)), 3, 1, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0399 : BasePool := (.node gPool8p84_pool84_part_0397
    gPool8p84_pool84_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0400 : BasePool := (.leaf ⟨((1421, -7472, 6500), (-2320,
    -6635, -7120), (9628, -496, -2675)), 3, 1, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0401 : BasePool := (.leaf ⟨((2171, 2428, -9460), (1940,
    -9605, -2020), (-9572, -1396, -2555)), 3, 1, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0402 : BasePool := (.node gPool8p84_pool84_part_0400
    gPool8p84_pool84_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0403 : BasePool := (.node gPool8p84_pool84_part_0399
    gPool8p84_pool84_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0404 : BasePool := (.leaf ⟨((1669, -3508, 9220), (-7900,
    5125, 3380), (-5908, -7844, -1915)), 3, 1,
    18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0405 : BasePool := (.leaf ⟨((-5845, 40, 8120), (4088,
    8659,
    2900), (-7016, 5012, -5075)), 3, 1, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0406 : BasePool := (.node gPool8p84_pool84_part_0404
    gPool8p84_pool84_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0407 : BasePool := (.leaf ⟨((-8525, -4000, -3380), (1408,
    4469, -8840), (5044, -8008, -3245)), 3, 1, 20,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0408 : BasePool := (.leaf ⟨((-3115, -6920, -6520), (9496,
    -2605, -1772), (-472, -6740, 7379)), 3, 2, 5,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0409 : BasePool := (.node gPool8p84_pool84_part_0407
    gPool8p84_pool84_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0410 : BasePool := (.node gPool8p84_pool84_part_0406
    gPool8p84_pool84_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0411 : BasePool := (.node gPool8p84_pool84_part_0403
    gPool8p84_pool84_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0412 : BasePool := (.node gPool8p84_pool84_part_0396
    gPool8p84_pool84_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0413 : BasePool := (.leaf ⟨((9349, 3500, -668), (-3268,
    7675, -5524),
    (-1420, 5380, 8315)), 3, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0414 : BasePool := (.leaf ⟨((9659, 1660, 2012), (-2188,
    955,
    9716), (1420,
    -9820, 1285)), 3, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0415 : BasePool := (.node gPool8p84_pool84_part_0413
    gPool8p84_pool84_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0416 : BasePool := (.leaf ⟨((7379, 6700, 872), (-3028,
    2125,
    9296), (6040,
    -7120, 3595)), 3, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0417 : BasePool := (.leaf ⟨((-2261, -7480, -6248), (6248,
    -6035, 4964), (-7480,
    -2780, 6035)), 3, 2, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0418 : BasePool := (.node gPool8p84_pool84_part_0416
    gPool8p84_pool84_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0419 : BasePool := (.node gPool8p84_pool84_part_0415
    gPool8p84_pool84_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0420 : BasePool := (.leaf ⟨((493, 9860, 1624), (6460,
    -1555,
    7480),
    (7624, 680, -6443)), 3, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0421 : BasePool := (.leaf ⟨((1723, -9460, 2764), (-1340,
    2555, 9580), (-9764,
    -2020, -827)), 3, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0422 : BasePool := (.node gPool8p84_pool84_part_0420
    gPool8p84_pool84_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0423 : BasePool := (.leaf ⟨((5701, 6860, -4532), (-5468,
    -955, -8324),
    (-6140, 7220, 3205)), 3, 2, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0424 : BasePool := (.leaf ⟨((77, 5680, -8236), (5680,
    -6805,
    -4640), (-8236,
    -4640, -3277)), 3, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0425 : BasePool := (.node gPool8p84_pool84_part_0423
    gPool8p84_pool84_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0426 : BasePool := (.node gPool8p84_pool84_part_0422
    gPool8p84_pool84_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0427 : BasePool := (.node gPool8p84_pool84_part_0419
    gPool8p84_pool84_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0428 : BasePool := (.leaf ⟨((3563, -6800, 6416), (-9040,
    -755, 4220), (-2384, -7300, -6413)), 3, 3, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0429 : BasePool := (.leaf ⟨((-763, -7220, 6884), (9860,
    -1595, -580), (1516, 6740, 7237)), 3, 3, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0430 : BasePool := (.node gPool8p84_pool84_part_0428
    gPool8p84_pool84_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0431 : BasePool := (.leaf ⟨((-1331, 5120, -8492),
    (8992, 4235, 1144), (4180, -7480, -5165)), 3, 3, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0432 : BasePool := (.leaf ⟨((6317, -200, -7756), (6280,
    6005, 4960), (4556, -8000, 3917)), 3, 3, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0433 : BasePool := (.node gPool8p84_pool84_part_0431
    gPool8p84_pool84_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0434 : BasePool := (.node gPool8p84_pool84_part_0430
    gPool8p84_pool84_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0435 : BasePool := (.leaf ⟨((-5243, -7780,
    -3476), (3700, -5755, 7300), (-7676, 2540, 5893)), 3, 3, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0436 : BasePool := (.leaf ⟨((8459, 3088,
    -4360), (3440, -9395, 20), (-4088, -1516, -9005)), 3, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0437 : BasePool := (.node gPool8p84_pool84_part_0435
    gPool8p84_pool84_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0438 : BasePool := (.leaf ⟨((2245,
    -8260, -5180), (5908, 5381, -6020), (7756, -1708, 6085)), 3, 4, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0439 : BasePool := (.leaf ⟨((-2165,
    -4480, 8680), (9632, 499, 2660), (-1624, 8932, 4205)), 3, 4, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0440 : BasePool := (.node gPool8p84_pool84_part_0438
    gPool8p84_pool84_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0441 : BasePool := (.node gPool8p84_pool84_part_0437
    gPool8p84_pool84_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0442 : BasePool := (.node gPool8p84_pool84_part_0434
    gPool8p84_pool84_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0443 : BasePool := (.node gPool8p84_pool84_part_0427
    gPool8p84_pool84_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0444 : BasePool := (.node gPool8p84_pool84_part_0412
    gPool8p84_pool84_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0445 : BasePool := (.leaf ⟨((1165, 9380, 3280), (-9892,
    781,
    1280), (944, -3392, 9365)), 3, 4, 12,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0446 : BasePool := (.leaf ⟨((8813, 2716, -3880), (-2716,
    9613, 560), (3880, 560, 9205)), 3, 4, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0447 : BasePool := (.node gPool8p84_pool84_part_0445
    gPool8p84_pool84_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0448 : BasePool := (.leaf ⟨((5555, 3520, -7540), (-8320,
    2197, -5104), (-140, 9104, 4147)), 3, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0449 : BasePool := (.leaf ⟨((-1555, 7480, -6460), (680,
    -6443, -7624), (-9860, -1624, 493)), 3, 5, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0450 : BasePool := (.node gPool8p84_pool84_part_0448
    gPool8p84_pool84_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0451 : BasePool := (.node gPool8p84_pool84_part_0447
    gPool8p84_pool84_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0452 : BasePool := (.leaf ⟨((2165, -9632, -1624), (4480,
    -499, 8932), (-8680, -2660, 4205)), 3, 6,
    3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0453 : BasePool := (.leaf ⟨((1555, -8644, 4792), (8380,
    3725, 4000), (-5240, 3392, 7819)), 3, 6, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0454 : BasePool := (.node gPool8p84_pool84_part_0452
    gPool8p84_pool84_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0455 : BasePool := (.leaf ⟨((-2605, 9496, 1772), (-6920,
    -3115, 6520), (6740, 472, 7379)), 3, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0456 : BasePool := (.leaf ⟨((2885, -5732, 7676), (8620,
    5051, 532), (-4180, 6460, 6395)), 3, 6, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0457 : BasePool := (.node gPool8p84_pool84_part_0455
    gPool8p84_pool84_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0458 : BasePool := (.node gPool8p84_pool84_part_0454
    gPool8p84_pool84_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0459 : BasePool := (.node gPool8p84_pool84_part_0451
    gPool8p84_pool84_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0460 : BasePool := (.leaf ⟨((-1555, 1768, -9724), (-8840,
    -4651, 568), (-4420, 8680, 2285)),
    3, 6, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0461 : BasePool := (.leaf ⟨((1555, 4040, -9020), (3560,
    -8747, -3304), (-9220, -2696, -2797)), 3,
    6, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0462 : BasePool := (.node gPool8p84_pool84_part_0460
    gPool8p84_pool84_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0463 : BasePool := (.leaf ⟨((2165, -8792, 4256), (8680,
    3731, 3292), (-4480, 2980, 8435)), 3,
    6, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0464 : BasePool := (.leaf ⟨((-5075, -7192, 4756), (-200,
    -5419, -8408), (8620, -4360, 2605)), 3, 6,
    22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0465 : BasePool := (.node gPool8p84_pool84_part_0463
    gPool8p84_pool84_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0466 : BasePool := (.node gPool8p84_pool84_part_0462
    gPool8p84_pool84_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0467 : BasePool := (.leaf ⟨((-4281, 2610, -8658), (-8730,
    1305, 4710), (2358, 9570,
    1719)), 0, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0468 : BasePool := (.leaf ⟨((855, -9810, -1770), (-3510,
    -1959, 9162), (-9330, -162,
    -3609)), 0, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0469 : BasePool := (.node gPool8p84_pool84_part_0467
    gPool8p84_pool84_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0470 : BasePool := (.leaf ⟨((3443, -580, 9376), (4540,
    8845,
    -1120), (-8224,
    4640, 3307)), 2, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0471 : BasePool := (.leaf ⟨((1675, -8120, 5600), (6776,
    5075, 5332), (-7168, 2900,
    6349)), 2, 3, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0472 : BasePool := (.node gPool8p84_pool84_part_0470
    gPool8p84_pool84_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0473 : BasePool := (.node gPool8p84_pool84_part_0469
    gPool8p84_pool84_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0474 : BasePool := (.node gPool8p84_pool84_part_0466
    gPool8p84_pool84_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0475 : BasePool := (.node gPool8p84_pool84_part_0459
    gPool8p84_pool84_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0476 : BasePool := (.leaf ⟨((-4805, 1420, 8660), (2020,
    9787, -484), (-8540, 1516, -4987)), 2, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0477 : BasePool := (.leaf ⟨((-6085, -7924, 532), (-6020,
    4165,
    -6820), (5180, -4468, -7301)), 2, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0478 : BasePool := (.node gPool8p84_pool84_part_0476
    gPool8p84_pool84_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0479 : BasePool := (.leaf ⟨((3475, 8632, -3676), (200,
    3851,
    9232), (9380, -3280, 1165)), 2, 6, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0480 : BasePool := (.leaf ⟨((3475, 9316, 1112), (-9380,
    3475, 200),
    (-200, -1112, 9941)), 2, 6, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0481 : BasePool := (.node gPool8p84_pool84_part_0479
    gPool8p84_pool84_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0482 : BasePool := (.node gPool8p84_pool84_part_0478
    gPool8p84_pool84_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0483 : BasePool := (.leaf ⟨((1555, 680, -9860), (-8296,
    5515, -928), (5372, 8320, 1421)), 3, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0484 : BasePool := (.leaf ⟨((-3973, -6740, 6236), (-4060,
    -4805,
    -7780), (8236, -5620, -827)), 3, 2, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0485 : BasePool := (.node gPool8p84_pool84_part_0483
    gPool8p84_pool84_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0486 : BasePool := (.leaf ⟨((7699, -1240, 6268), (1768,
    9845, -224), (-6140, 1280, 7795)), 3, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0487 : BasePool := (.leaf ⟨((9325, 3364, 1352), (3620,
    -8845,
    -2960), (200, 3248, -9461)), 2, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0488 : BasePool := (.node gPool8p84_pool84_part_0486
    gPool8p84_pool84_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0489 : BasePool := (.node gPool8p84_pool84_part_0485
    gPool8p84_pool84_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0490 : BasePool := (.node gPool8p84_pool84_part_0482
    gPool8p84_pool84_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0491 : BasePool := (.leaf ⟨((-5645, -6940,
    4480), (-5020, -1427, -8536), (6560, -7064, -2677)), 3, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0492 : BasePool := (.leaf ⟨((395, 8680,
    -4960), (-1240, -4883, -8644), (-9920, 956, 883)), 3, 5, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0493 : BasePool := (.node gPool8p84_pool84_part_0491
    gPool8p84_pool84_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0494 : BasePool := (.leaf ⟨((-1767,
    -5130, -8406), (-4194, -7335, 5358), (-8910, 4470, -855)), 0, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0495 : BasePool := (.leaf ⟨((-5491,
    -8260, 1312), (5188, -4595, -7216), (6560, -3280, 6805)), 2, 2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0496 : BasePool := (.node gPool8p84_pool84_part_0494
    gPool8p84_pool84_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0497 : BasePool := (.node gPool8p84_pool84_part_0493
    gPool8p84_pool84_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0498 : BasePool := (.leaf ⟨((-8845, -1828, -4304), (4060,
    -7571, -5128), (-2320, -6280, 7435)), 2, 5, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0499 : BasePool := (.leaf ⟨((8339, 4060, 3752), (5348,
    -4205, -7336), (-1400, 8120, -5675)), 3, 2, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0500 : BasePool := (.node gPool8p84_pool84_part_0498
    gPool8p84_pool84_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0501 : BasePool := (.leaf ⟨((-8775, -1014, -4698), (2850,
    6777, -6786), (3870, -7290, -5655)), 0, 6, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0502 : BasePool := (.leaf ⟨((-5895, -4710, -6570),
    (-3090,
    -6201, 7218), (-7470, 6282, 2199)), 0, 6, 10,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0503 : BasePool := (.node gPool8p84_pool84_part_0501
    gPool8p84_pool84_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0504 : BasePool := (.node gPool8p84_pool84_part_0500
    gPool8p84_pool84_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0505 : BasePool := (.node gPool8p84_pool84_part_0497
    gPool8p84_pool84_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0506 : BasePool := (.node gPool8p84_pool84_part_0490
    gPool8p84_pool84_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0507 : BasePool := (.node gPool8p84_pool84_part_0475
    gPool8p84_pool84_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0508 : BasePool := (.node gPool8p84_pool84_part_0444
    gPool8p84_pool84_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0509 : BasePool := (.node gPool8p84_pool84_part_0381
    gPool8p84_pool84_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p84_pool84_part_0510 : BasePool := (.node gPool8p84_pool84_part_0254
    gPool8p84_pool84_part_0509)

/-- Generated certificate root. -/
noncomputable def pool84 : BasePool := gPool8p84_pool84_part_0510

theorem pool84_ok : poolValid 23 29 dirs23 dirs29 pool84 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
