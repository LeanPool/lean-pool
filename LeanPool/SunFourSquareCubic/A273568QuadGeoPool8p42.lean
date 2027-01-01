/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p42 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool42` for the quad geo pool8p42 case. -/
noncomputable abbrev gPool8p42_pool42_part_0000 : BasePool := (.leaf ⟨((1235, -9064, 4052), (9880,
    1525, 400), (-980, 3952, 9139)), 1, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0001 : BasePool := (.leaf ⟨((-6805, 7328, -304), (-1760,
    -1229,
    9772), (7120, 6700, 2125)), 1, 6, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0002 : BasePool := (.node gPool8p42_pool42_part_0000
    gPool8p42_pool42_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0003 : BasePool := (.leaf ⟨((5075, 7016, 5012), (-8120,
    5845,
    40), (-2900, -4088, 8659)), 1, 6, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0004 : BasePool := (.leaf ⟨((8315, -5356, 1508), (-4420,
    -8005,
    -4060), (3380, 2708, -9019)), 1, 6, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0005 : BasePool := (.node gPool8p42_pool42_part_0003
    gPool8p42_pool42_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0006 : BasePool := (.node gPool8p42_pool42_part_0002
    gPool8p42_pool42_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0007 : BasePool := (.leaf ⟨((-205, 7280, 6860),
    (-7280, 4597, -5096), (-6860, -5096, 5203)), 1, 6, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0008 : BasePool := (.leaf ⟨((1675, 3136, 9352),
    (-1120, 9485, -2980), (-9800, -548, 1939)), 1, 6, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0009 : BasePool := (.node gPool8p42_pool42_part_0007
    gPool8p42_pool42_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0010 : BasePool := (.leaf ⟨((-4085, 8536,
    -3248), (5720, 5165, 6380), (7120, 748, -6989)), 1, 6, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0011 : BasePool := (.leaf ⟨((395, 3968, 9176),
    (-4960, 8051, -3268), (-8680, -4420, 2285)), 1, 6, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0012 : BasePool := (.node gPool8p42_pool42_part_0010
    gPool8p42_pool42_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0013 : BasePool := (.node gPool8p42_pool42_part_0009
    gPool8p42_pool42_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0014 : BasePool := (.node gPool8p42_pool42_part_0006
    gPool8p42_pool42_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0015 : BasePool := (.leaf ⟨((-725, -9512, 3016), (-1400,
    3091, 9412), (-9880, 260, -1555)), 1, 6, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0016 : BasePool := (.leaf ⟨((4411, -7652, 4700), (4180,
    -2885, -8620), (7948, 5764, 1925)), 2, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0017 : BasePool := (.node gPool8p42_pool42_part_0015
    gPool8p42_pool42_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0018 : BasePool := (.leaf ⟨((9019, -1508, -4060), (3380,
    8315, 4420), (2708, -5356, 8005)), 2, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0019 : BasePool := (.leaf ⟨((6643,
    -4676, 5840), (1724, -6643, -7280), (7280, 5840, -3605)), 2, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0020 : BasePool := (.node gPool8p42_pool42_part_0018
    gPool8p42_pool42_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0021 : BasePool := (.node gPool8p42_pool42_part_0017
    gPool8p42_pool42_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0022 : BasePool := (.leaf ⟨((773, 3164, 9460), (9164,
    -3973,
    580), (3940, 8620, -3205)), 2, 1, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0023 : BasePool := (.leaf ⟨((1675, -9800, -1120), (-392,
    1069, -9940), (9856, 1708, -205)), 2, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0024 : BasePool := (.node gPool8p42_pool42_part_0022
    gPool8p42_pool42_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0025 : BasePool := (.leaf ⟨((8837, -2884, 3700), (-4684,
    -4987, 7300), (-260, -8180, -5755)), 2, 1, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0026 : BasePool := (.leaf ⟨((-5261, -7748, -3520), (8260,
    -5645, 80), (-2048, -2864, 9365)), 2, 1, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0027 : BasePool := (.node gPool8p42_pool42_part_0025
    gPool8p42_pool42_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0028 : BasePool := (.node gPool8p42_pool42_part_0024
    gPool8p42_pool42_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0029 : BasePool := (.node gPool8p42_pool42_part_0021
    gPool8p42_pool42_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0030 : BasePool := (.node gPool8p42_pool42_part_0014
    gPool8p42_pool42_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0031 : BasePool := (.leaf ⟨((-883, -8644, 4960), (-956,
    -4883, -8680), (9920, -1240, -395)),
    2, 1, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0032 : BasePool := (.leaf ⟨((-9491, 3112, -580), (3160,
    9205, -2320), (-188, -2384, -9715)), 2, 1,
    22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0033 : BasePool := (.node gPool8p42_pool42_part_0031
    gPool8p42_pool42_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0034 : BasePool := (.leaf ⟨((-5653, -7504, -3440), (-496,
    -3853, 9220), (-8240, 5380, 1805)), 2,
    1, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0035 : BasePool := (.leaf ⟨((-133, -9100, 4156), (8260,
    2245, 5180), (-5644, 3500, 7483)), 2, 2, 7,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0036 : BasePool := (.node gPool8p42_pool42_part_0034
    gPool8p42_pool42_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0037 : BasePool := (.node gPool8p42_pool42_part_0033
    gPool8p42_pool42_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0038 : BasePool := (.leaf ⟨((-979, -7480, -6572), (6728,
    -5365, 5104), (-7340, -3920, 5555)),
    2, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0039 : BasePool := (.leaf ⟨((5771, 8120, 928), (-1672,
    2285,
    -9596), (-8000, 5380, 2675)), 2, 2, 9,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0040 : BasePool := (.node gPool8p42_pool42_part_0038
    gPool8p42_pool42_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0041 : BasePool := (.leaf ⟨((-9043, 200, 4276), (4280,
    245,
    9040), (76, 10000, -307)), 2, 2, 10,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0042 : BasePool := (.leaf ⟨((2171, -9460, 2428), (-9572,
    -2555, -1396), (1940, -2020, -9605)), 2, 2, 12,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0043 : BasePool := (.node gPool8p42_pool42_part_0041
    gPool8p42_pool42_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0044 : BasePool := (.node gPool8p42_pool42_part_0040
    gPool8p42_pool42_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0045 : BasePool := (.node gPool8p42_pool42_part_0037
    gPool8p42_pool42_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0046 : BasePool := (.leaf ⟨((13, 10000, -316), (-6640,
    245,
    7480), (7484, 200,
    6637)), 2, 2, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0047 : BasePool := (.leaf ⟨((-1069, 9800, 1708), (392,
    -1675, 9856), (9940, 1120, -205)),
    2, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0048 : BasePool := (.node gPool8p42_pool42_part_0046
    gPool8p42_pool42_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0049 : BasePool := (.leaf ⟨((-4589, 4360, 7748), (3752,
    -6955, 6136), (8060, 5720, 1555)),
    2, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0050 : BasePool := (.leaf ⟨((-3259, 3500, 8788), (4388,
    -7675, 4684), (8380, 5380, 965)), 2, 2,
    21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0051 : BasePool := (.node gPool8p42_pool42_part_0049
    gPool8p42_pool42_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0052 : BasePool := (.node gPool8p42_pool42_part_0048
    gPool8p42_pool42_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0053 : BasePool := (.leaf ⟨((6971, -6940, 1828), (2572,
    4795, 8396), (-6700, -5380,
    5125)), 2, 2, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0054 : BasePool := (.leaf ⟨((-6587, -7340, -1684),
    (-4700,
    5755, -6700), (5884, -3620,
    -7237)), 2, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0055 : BasePool := (.node gPool8p42_pool42_part_0053
    gPool8p42_pool42_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0056 : BasePool := (.leaf ⟨((-773, 3940, 9164), (-9460,
    -3205, 580), (3164, -8620,
    3973)), 2, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0057 : BasePool := (.leaf ⟨((3923, 6860, 6136), (-5900,
    -3245, 7400), (7064, -6520, 2773)),
    2, 3, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0058 : BasePool := (.node gPool8p42_pool42_part_0056
    gPool8p42_pool42_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0059 : BasePool := (.node gPool8p42_pool42_part_0055
    gPool8p42_pool42_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0060 : BasePool := (.node gPool8p42_pool42_part_0052
    gPool8p42_pool42_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0061 : BasePool := (.node gPool8p42_pool42_part_0045
    gPool8p42_pool42_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0062 : BasePool := (.node gPool8p42_pool42_part_0030
    gPool8p42_pool42_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0063 : BasePool := (.leaf ⟨((-4165, 8180, -3980), (-5596,
    -5755, -5972), (-7172, -260, 6971)), 2, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0064 : BasePool := (.leaf ⟨((811, 9640, 2552), (-5048,
    2605,
    -8236), (-8600, -620, 5075)), 2, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0065 : BasePool := (.node gPool8p42_pool42_part_0063
    gPool8p42_pool42_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0066 : BasePool := (.leaf ⟨((-3277, 4640, 8236), (-8000,
    -6005, 200), (5036, -6520, 5677)), 2, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0067 : BasePool := (.leaf ⟨((3853, 2080, 8996), (8320,
    3445,
    -4360), (-4004, 9160, -403)), 2, 3, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0068 : BasePool := (.node gPool8p42_pool42_part_0066
    gPool8p42_pool42_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0069 : BasePool := (.node gPool8p42_pool42_part_0065
    gPool8p42_pool42_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0070 : BasePool := (.leaf ⟨((517, 9820, 1844),
    (7540, -1595, 6380), (6556, 1060, -7483)), 2, 3, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0071 : BasePool := (.leaf ⟨((811, 9880, 1352), (1352,
    1235, -9836), (-9880, 980, -1235)), 2, 3, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0072 : BasePool := (.node gPool8p42_pool42_part_0070
    gPool8p42_pool42_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0073 : BasePool := (.leaf ⟨((371, -5680, -8228),
    (-6128, -6635, 4304), (-7900, 4880, -3725)), 2, 3, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0074 : BasePool := (.leaf ⟨((-5075, -620, 8600),
    (-4756, 8525, -2192), (-7192, -5200, -4619)), 2, 3, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0075 : BasePool := (.node gPool8p42_pool42_part_0073
    gPool8p42_pool42_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0076 : BasePool := (.node gPool8p42_pool42_part_0072
    gPool8p42_pool42_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0077 : BasePool := (.node gPool8p42_pool42_part_0069
    gPool8p42_pool42_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0078 : BasePool := (.leaf ⟨((-133, 9644, -2660), (-9956,
    133, 980), (980, 2660, 9595)), 2, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0079 : BasePool := (.leaf ⟨((-4717,
    7256, 5020), (-8744, -3083, -3760), (-1180, -6160, 7795)), 2, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0080 : BasePool := (.node gPool8p42_pool42_part_0078
    gPool8p42_pool42_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0081 : BasePool := (.leaf ⟨((-6469, 5492, -5300), (7580,
    5435, -3620), (892, -6356, -7675)), 2, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0082 : BasePool := (.leaf ⟨((1235, -9880, -980), (-1352,
    811, -9880), (9836, 1352, -1235)), 2, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0083 : BasePool := (.node gPool8p42_pool42_part_0081
    gPool8p42_pool42_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0084 : BasePool := (.node gPool8p42_pool42_part_0080
    gPool8p42_pool42_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0085 : BasePool := (.leaf ⟨((-4045, 1760, 8980), (4288,
    -8309, 3560), (8084, 5288, 2605)), 2, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0086 : BasePool := (.leaf ⟨((-3835, -9220, -620), (8492,
    -3781, 3700), (-3644, 892, 9275)), 2, 4, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0087 : BasePool := (.node gPool8p42_pool42_part_0085
    gPool8p42_pool42_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0088 : BasePool := (.leaf ⟨((629, -9472, 3160), (8480,
    -1165, -5180), (5272, 3004, 7955)), 2, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0089 : BasePool := (.leaf ⟨((139, -9152, 4040), (1760,
    -3955, -9020), (9848, 836, 1555)), 2, 4, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0090 : BasePool := (.node gPool8p42_pool42_part_0088
    gPool8p42_pool42_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0091 : BasePool := (.node gPool8p42_pool42_part_0087
    gPool8p42_pool42_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0092 : BasePool := (.node gPool8p42_pool42_part_0084
    gPool8p42_pool42_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0093 : BasePool := (.node gPool8p42_pool42_part_0077
    gPool8p42_pool42_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0094 : BasePool := (.leaf ⟨((301, -8468, -5320), (3500,
    5075, -7880), (9368, -1624, 3115)),
    2, 4, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0095 : BasePool := (.leaf ⟨((-5701, 5468, -6140), (-6860,
    955, 7220), (4532, 8324, 3205)), 2, 4,
    22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0096 : BasePool := (.node gPool8p42_pool42_part_0094
    gPool8p42_pool42_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0097 : BasePool := (.leaf ⟨((-4411, -52, 8980), (4540,
    -8645, 2180), (7748, 5036, 3835)), 2, 4,
    23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0098 : BasePool := (.leaf ⟨((3947, 9104, -1280), (6896,
    -3853, -6140), (-6080, 1540, -7795)), 2, 4, 24,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0099 : BasePool := (.node gPool8p42_pool42_part_0097
    gPool8p42_pool42_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0100 : BasePool := (.node gPool8p42_pool42_part_0096
    gPool8p42_pool42_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0101 : BasePool := (.leaf ⟨((1397, -8896, 4360), (6496,
    4147, 6380), (-7480, 1940, 6355)),
    2, 4, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0102 : BasePool := (.leaf ⟨((7675, -6404, 428), (6380,
    7685,
    580), (-700, -172, 9979)), 2, 5, 1,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0103 : BasePool := (.node gPool8p42_pool42_part_0101
    gPool8p42_pool42_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0104 : BasePool := (.leaf ⟨((-9205, 560, 3880), (560,
    -9613,
    2716), (3880, 2716, 8813)), 2, 5, 2,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0105 : BasePool := (.leaf ⟨((5515, 5536, 6248), (6080,
    -7795, 1540), (5720, 2948, -7661)), 2, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0106 : BasePool := (.node gPool8p42_pool42_part_0104
    gPool8p42_pool42_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0107 : BasePool := (.node gPool8p42_pool42_part_0103
    gPool8p42_pool42_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0108 : BasePool := (.node gPool8p42_pool42_part_0100
    gPool8p42_pool42_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0109 : BasePool := (.leaf ⟨((4805, -8044, 3508), (7780,
    5755, 2540), (-4060, 1508, 9019)),
    2, 5, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0110 : BasePool := (.leaf ⟨((-7685, 5452, -3364), (-5020,
    -1861, 8452), (3980, 8180, 4165)), 2, 5,
    8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0111 : BasePool := (.node gPool8p42_pool42_part_0109
    gPool8p42_pool42_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0112 : BasePool := (.leaf ⟨((-9365, 2992, 1856), (3280,
    9331, 1508), (-1280, 2020, -9715)), 2, 5,
    9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0113 : BasePool := (.leaf ⟨((2995, 8404, -4528), (-4820,
    -2765, -8320), (-8240, 4672, 3221)), 2, 5, 9,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0114 : BasePool := (.node gPool8p42_pool42_part_0112
    gPool8p42_pool42_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0115 : BasePool := (.node gPool8p42_pool42_part_0111
    gPool8p42_pool42_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0116 : BasePool := (.leaf ⟨((-205, -5068, -8624), (-6860,
    6349, -3568), (7280, 5840,
    -3605)), 2, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0117 : BasePool := (.leaf ⟨((1235, 8492, -5144), (4820,
    4019, 7792), (8680, -3440,
    -3595)), 2, 5, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0118 : BasePool := (.node gPool8p42_pool42_part_0116
    gPool8p42_pool42_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0119 : BasePool := (.leaf ⟨((-725, 9976, -232), (9880,
    685,
    -1420), (-1400, -332,
    -9901)), 2, 5, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0120 : BasePool := (.leaf ⟨((8525, -3436, 3952), (-620,
    6835, 7280), (-5200, -6448,
    5611)), 2, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0121 : BasePool := (.node gPool8p42_pool42_part_0119
    gPool8p42_pool42_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0122 : BasePool := (.node gPool8p42_pool42_part_0118
    gPool8p42_pool42_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0123 : BasePool := (.node gPool8p42_pool42_part_0115
    gPool8p42_pool42_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0124 : BasePool := (.node gPool8p42_pool42_part_0108
    gPool8p42_pool42_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0125 : BasePool := (.node gPool8p42_pool42_part_0093
    gPool8p42_pool42_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0126 : BasePool := (.node gPool8p42_pool42_part_0062
    gPool8p42_pool42_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0127 : BasePool := (.leaf ⟨((-1555, 5372,
    8296), (-9860, -1421, -928), (680, -8320, 5515)), 2, 5, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0128 : BasePool := (.leaf ⟨((-5995, 8000, 400),
    (4480, 3763, -8116), (-6640, -4684, -5837)), 2, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0129 : BasePool := (.node gPool8p42_pool42_part_0127
    gPool8p42_pool42_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0130 : BasePool := (.leaf ⟨((5075, 8468,
    1624), (-3500, 301, 9368), (7880, -5320, 3115)), 2, 5, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0131 : BasePool := (.leaf ⟨((2555, -9580, -1340),
    (2020, -827, 9764), (-9460, -2764, 1723)), 2, 5, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0132 : BasePool := (.node gPool8p42_pool42_part_0130
    gPool8p42_pool42_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0133 : BasePool := (.node gPool8p42_pool42_part_0129
    gPool8p42_pool42_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0134 : BasePool := (.leaf ⟨((365,
    -9976, -668), (1880, 725, -9800), (9820, 232, 1901)), 2, 5, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0135 : BasePool := (.leaf ⟨((5365, -6728,
    -5104), (4280, 7379, -5228), (7280, 620, 6835)), 2, 5, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0136 : BasePool := (.node gPool8p42_pool42_part_0134
    gPool8p42_pool42_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0137 : BasePool := (.leaf ⟨((1715, 8852,
    4336), (-9580, 461, 2848), (2320, -4640, 8555)), 2, 5, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0138 : BasePool := (.leaf ⟨((-4085, -9104, 728),
    (7120, -2675, 6500), (-5720, 3172, 7571)), 2, 5, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0139 : BasePool := (.node gPool8p42_pool42_part_0137
    gPool8p42_pool42_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0140 : BasePool := (.node gPool8p42_pool42_part_0136
    gPool8p42_pool42_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0141 : BasePool := (.node gPool8p42_pool42_part_0133
    gPool8p42_pool42_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0142 : BasePool := (.leaf ⟨((-4235, -8312, -3616), (7480,
    -5459, 3788), (-5120, -1100, 8525)), 2, 5, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0143 : BasePool := (.leaf ⟨((2605, 8980, 3560), (-7340,
    -557, 6776), (6280, -4376, 6443)), 2, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0144 : BasePool := (.node gPool8p42_pool42_part_0142
    gPool8p42_pool42_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0145 : BasePool := (.leaf ⟨((-5125, 8324, -2132), (5620,
    5125, 6500), (6500, 2132, -7301)), 2, 6, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0146 : BasePool := (.leaf ⟨((5645, -2236, -7952), (580,
    9715, -2320), (8240, 848, 5611)), 2, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0147 : BasePool := (.node gPool8p42_pool42_part_0145
    gPool8p42_pool42_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0148 : BasePool := (.node gPool8p42_pool42_part_0144
    gPool8p42_pool42_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0149 : BasePool := (.leaf ⟨((-2605, -9544, 1492), (-4280,
    -245, -9040), (8660, -2992, -4019)), 2, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0150 : BasePool := (.leaf ⟨((8645, -4060, 2980), (980,
    7163,
    6916), (-4940, -5684, 6587)), 2, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0151 : BasePool := (.node gPool8p42_pool42_part_0149
    gPool8p42_pool42_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0152 : BasePool := (.leaf ⟨((2245, 7756, -5908), (-5180,
    6085, 6020), (8260, 1708, 5381)), 2, 6, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0153 : BasePool := (.leaf ⟨((-3725, -8228, 4304), (7900,
    -371, 6128), (-4880, 5680, 6635)), 2, 6, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0154 : BasePool := (.node gPool8p42_pool42_part_0152
    gPool8p42_pool42_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0155 : BasePool := (.node gPool8p42_pool42_part_0151
    gPool8p42_pool42_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0156 : BasePool := (.node gPool8p42_pool42_part_0148
    gPool8p42_pool42_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0157 : BasePool := (.node gPool8p42_pool42_part_0141
    gPool8p42_pool42_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0158 : BasePool := (.leaf ⟨((965, 9332, -3476), (-9020,
    2299, 3668), (4220, 2780, 8635)), 2,
    6, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0159 : BasePool := (.leaf ⟨((-5755, -5596, -5972), (8180,
    -4165, -3980), (-260, -7172, 6971)), 2, 6,
    20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0160 : BasePool := (.node gPool8p42_pool42_part_0158
    gPool8p42_pool42_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0161 : BasePool := (.leaf ⟨((-1805, 7888, -5884), (-8240,
    2059, 5288), (5380, 5800, 6125)), 2,
    6, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0162 : BasePool := (.leaf ⟨((-2605, 8660, -4280), (-9580,
    -1747, 2296), (1240, 4696, 8747)), 2, 6, 22,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0163 : BasePool := (.node gPool8p42_pool42_part_0161
    gPool8p42_pool42_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0164 : BasePool := (.node gPool8p42_pool42_part_0160
    gPool8p42_pool42_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0165 : BasePool := (.leaf ⟨((-7885, 5972, 1504), (980,
    3629,
    -9272), (-6080, -7160, -3445)),
    2, 6, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0166 : BasePool := (.leaf ⟨((-3539, -9352, 340), (-6040,
    2005, -7720), (7148, -2936, -6355)), 3,
    1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0167 : BasePool := (.node gPool8p42_pool42_part_0165
    gPool8p42_pool42_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0168 : BasePool := (.leaf ⟨((-6443, 4376, 6280), (6776,
    -557, 7340), (3560, 8980, -2605)), 3,
    1, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0169 : BasePool := (.leaf ⟨((-251, 9932, 1180), (-4220,
    965,
    -9020), (-9068, -724, 4165)), 3, 1, 4,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0170 : BasePool := (.node gPool8p42_pool42_part_0168
    gPool8p42_pool42_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0171 : BasePool := (.node gPool8p42_pool42_part_0167
    gPool8p42_pool42_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0172 : BasePool := (.node gPool8p42_pool42_part_0164
    gPool8p42_pool42_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0173 : BasePool := (.leaf ⟨((-1235, -8680, -4820),
    (-6712,
    4309, -6040), (7316,
    2488, -6355)), 3, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0174 : BasePool := (.leaf ⟨((8939, 352, -4480), (1120,
    9485,
    2980), (4352, -3164,
    8435)), 3, 1, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0175 : BasePool := (.node gPool8p42_pool42_part_0173
    gPool8p42_pool42_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0176 : BasePool := (.leaf ⟨((-3115, 8680, -3880), (4088,
    4909, 7700), (8584, 812,
    -5075)), 3, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0177 : BasePool := (.leaf ⟨((-6349, 5068, 5840), (6860,
    205,
    7280), (3568, 8624, -3605)),
    3, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0178 : BasePool := (.node gPool8p42_pool42_part_0176
    gPool8p42_pool42_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0179 : BasePool := (.node gPool8p42_pool42_part_0175
    gPool8p42_pool42_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0180 : BasePool := (.leaf ⟨((9107, -824, -4060), (3176,
    -4907, 8120), (-2660,
    -8680, -4205)), 3, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0181 : BasePool := (.leaf ⟨((-4045, -1760, -8980),
    (-4288,
    -8309, 3560), (-8084,
    5288, 2605)), 3, 1, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0182 : BasePool := (.node gPool8p42_pool42_part_0180
    gPool8p42_pool42_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0183 : BasePool := (.leaf ⟨((-3443, -6724, -6560),
    (-6724,
    6643, -3280),
    (6560, 3280, -6805)), 3, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0184 : BasePool := (.leaf ⟨((-8581, 2092, 4700), (3940,
    -3205, 8620), (3308,
    9244, 1925)), 3, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0185 : BasePool := (.node gPool8p42_pool42_part_0183
    gPool8p42_pool42_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0186 : BasePool := (.node gPool8p42_pool42_part_0182
    gPool8p42_pool42_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0187 : BasePool := (.node gPool8p42_pool42_part_0179
    gPool8p42_pool42_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0188 : BasePool := (.node gPool8p42_pool42_part_0172
    gPool8p42_pool42_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0189 : BasePool := (.node gPool8p42_pool42_part_0157
    gPool8p42_pool42_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0190 : BasePool := (.leaf ⟨((3851, 4168,
    8240), (-9160, 595, 3980), (1168, -9076, 4045)), 3, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0191 : BasePool := (.leaf ⟨((365, -7580, -6520),
    (-4388, 5741, -6920), (8984, 3112, -3115)), 3, 1, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0192 : BasePool := (.node gPool8p42_pool42_part_0190
    gPool8p42_pool42_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0193 : BasePool := (.leaf ⟨((2171, -9572,
    1940), (-9460, -2555, -2020), (2428, -1396, -9605)), 3, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0194 : BasePool := (.leaf ⟨((-4165, 2380,
    8780), (8092, 5381, 2380), (-4156, 8092, -4165)), 3, 1, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0195 : BasePool := (.node gPool8p42_pool42_part_0193
    gPool8p42_pool42_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0196 : BasePool := (.node gPool8p42_pool42_part_0192
    gPool8p42_pool42_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0197 : BasePool := (.leaf ⟨((-6101, 7832, 1240), (7480,
    5165, 4180), (2632, 3476, -9005)), 3, 1, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0198 : BasePool := (.leaf ⟨((3949, -8968, 2020), (-5800,
    -725, 8120), (-7132, -4376, -5485)), 3, 1, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0199 : BasePool := (.node gPool8p42_pool42_part_0197
    gPool8p42_pool42_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0200 : BasePool := (.leaf ⟨((-3347, 6404, -6920), (-9404,
    -2797, 1960), (-680, 7160, 6955)), 3, 1, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0201 : BasePool := (.leaf ⟨((-6349, 4960, -5932), (2432,
    -6005, -7624), (-7340, -6280, 2605)), 3, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0202 : BasePool := (.node gPool8p42_pool42_part_0200
    gPool8p42_pool42_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0203 : BasePool := (.node gPool8p42_pool42_part_0199
    gPool8p42_pool42_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0204 : BasePool := (.node gPool8p42_pool42_part_0196
    gPool8p42_pool42_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0205 : BasePool := (.leaf ⟨((1163, -9920, 584), (-8800,
    -755, 4700), (-4616, -1060, -8813)),
    3, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0206 : BasePool := (.leaf ⟨((-2675, -5380, -8000),
    (-9596,
    2285, 1672), (928, 8120, -5771)), 3, 2,
    2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0207 : BasePool := (.node gPool8p42_pool42_part_0205
    gPool8p42_pool42_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0208 : BasePool := (.leaf ⟨((-9715, 2020, 1280), (2204,
    5485, 8072), (928, 8120, -5771)), 3, 2,
    2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0209 : BasePool := (.leaf ⟨((-2797, 1960, 9404), (-7160,
    -6955, -680), (6404, -6920, 3347)), 3, 2, 4,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0210 : BasePool := (.node gPool8p42_pool42_part_0208
    gPool8p42_pool42_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0211 : BasePool := (.node gPool8p42_pool42_part_0207
    gPool8p42_pool42_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0212 : BasePool := (.leaf ⟨((3443, -5120, -7876), (8000,
    5995, -400), (4924, -6160, 6157)),
    3, 2, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0213 : BasePool := (.leaf ⟨((4973, 8680, 164), (6040,
    -3595,
    7120), (6236, -3440, -7027)), 3, 2, 9,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0214 : BasePool := (.node gPool8p42_pool42_part_0212
    gPool8p42_pool42_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0215 : BasePool := (.leaf ⟨((-8909, 3500, -2912), (-812,
    5075, 8584), (4480, 7880, -4235)), 3, 2, 9,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0216 : BasePool := (.leaf ⟨((-9979, 700, -172), (-428,
    -7675, -6404), (-580, -6380, 7685)), 3, 2, 15,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0217 : BasePool := (.node gPool8p42_pool42_part_0215
    gPool8p42_pool42_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0218 : BasePool := (.node gPool8p42_pool42_part_0214
    gPool8p42_pool42_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0219 : BasePool := (.node gPool8p42_pool42_part_0211
    gPool8p42_pool42_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0220 : BasePool := (.node gPool8p42_pool42_part_0204
    gPool8p42_pool42_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0221 : BasePool := (.leaf ⟨((-4165, -8180, 3980), (5596,
    -5755, -5972),
    (7172, -260, 6971)), 3, 2, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0222 : BasePool := (.leaf ⟨((3923, -6860, -6136), (5900,
    -3245, 7400),
    (-7064, -6520, 2773)), 3, 2, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0223 : BasePool := (.node gPool8p42_pool42_part_0221
    gPool8p42_pool42_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0224 : BasePool := (.leaf ⟨((5621, 6160, 5528), (8272,
    -3955,
    -4004), (-280, 6820, -7315)), 3, 2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0225 : BasePool := (.leaf ⟨((517, -9820, -1844), (-7540,
    -1595,
    6380), (-6556, 1060, -7483)), 3, 2, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0226 : BasePool := (.node gPool8p42_pool42_part_0224
    gPool8p42_pool42_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0227 : BasePool := (.node gPool8p42_pool42_part_0223
    gPool8p42_pool42_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0228 : BasePool := (.leaf ⟨((-6061, 7540, 2552),
    (-52, -3245, 9464), (7960, 5720, 2005)), 3, 2, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0229 : BasePool := (.leaf ⟨((-3781, 3700, 8492), (-892,
    -9275, 3644), (9220, 620, 3835)), 3, 2, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0230 : BasePool := (.node gPool8p42_pool42_part_0228
    gPool8p42_pool42_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0231 : BasePool := (.leaf ⟨((-5845, -8120, -40), (7016,
    -5075, 5012), (-4088, 2900, 8659)), 3, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0232 : BasePool := (.leaf ⟨((-6989, 6380, -3248), (-748,
    -5165,
    -8536), (-7120, -5720, 4085)), 3, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0233 : BasePool := (.node gPool8p42_pool42_part_0231
    gPool8p42_pool42_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0234 : BasePool := (.node gPool8p42_pool42_part_0230
    gPool8p42_pool42_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0235 : BasePool := (.node gPool8p42_pool42_part_0227
    gPool8p42_pool42_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0236 : BasePool := (.leaf ⟨((-1555, -9020,
    4040), (836, 3955, 9152), (-9848, 1760, 139)), 3, 3, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0237 : BasePool := (.leaf ⟨((-1421, -8320, -5372),
    (928, -5515, 8296), (-9860, 680, 1555)), 3, 3, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0238 : BasePool := (.node gPool8p42_pool42_part_0236
    gPool8p42_pool42_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0239 : BasePool := (.leaf ⟨((13, -10000, 316),
    (6640, 245, 7480), (-7484, 200, 6637)), 3, 3, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0240 : BasePool := (.leaf ⟨((365, 6520, 7580), (-8984,
    -3115, 3112), (4388, -6920, 5741)), 3, 3, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0241 : BasePool := (.node gPool8p42_pool42_part_0239
    gPool8p42_pool42_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0242 : BasePool := (.node gPool8p42_pool42_part_0238
    gPool8p42_pool42_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0243 : BasePool := (.leaf ⟨((2387, -7880,
    5684), (40, -5845, -8120), (9716, 1960, -1363)), 3, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0244 : BasePool := (.leaf ⟨((7315, -6820, 280),
    (4004, 3955, -8272), (5528, 6160, 5621)), 3, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0245 : BasePool := (.node gPool8p42_pool42_part_0243
    gPool8p42_pool42_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0246 : BasePool := (.leaf ⟨((-5125, 5620, 6500),
    (284, 7675, -6412), (-8588, -3100, -4091)), 3, 3, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0247 : BasePool := (.leaf ⟨((-6443, -6280, -4376),
    (-3560, -2605, 8980), (-6776, 7340, -557)), 3, 3, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0248 : BasePool := (.node gPool8p42_pool42_part_0246
    gPool8p42_pool42_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0249 : BasePool := (.node gPool8p42_pool42_part_0245
    gPool8p42_pool42_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0250 : BasePool := (.node gPool8p42_pool42_part_0242
    gPool8p42_pool42_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0251 : BasePool := (.node gPool8p42_pool42_part_0235
    gPool8p42_pool42_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0252 : BasePool := (.node gPool8p42_pool42_part_0220
    gPool8p42_pool42_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0253 : BasePool := (.node gPool8p42_pool42_part_0189
    gPool8p42_pool42_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0254 : BasePool := (.node gPool8p42_pool42_part_0126
    gPool8p42_pool42_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0255 : BasePool := (.leaf ⟨((5075, -8120, 2900), (6776,
    1675, -7168), (5332, 5600, 6349)),
    3, 3, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0256 : BasePool := (.leaf ⟨((307, 7424, 6700), (-3776,
    6293,
    -6800), (-9260, -2320, 2995)), 3, 4,
    1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0257 : BasePool := (.node gPool8p42_pool42_part_0255
    gPool8p42_pool42_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0258 : BasePool := (.leaf ⟨((5611, -6448, 5200), (-7280,
    -6835, -620), (3952, -3436, -8525)), 3,
    4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0259 : BasePool := (.leaf ⟨((-8723, 764, 4840), (2236,
    -8173, 5320), (4360, 5720, 6955)), 3, 4, 2,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0260 : BasePool := (.node gPool8p42_pool42_part_0258
    gPool8p42_pool42_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0261 : BasePool := (.node gPool8p42_pool42_part_0257
    gPool8p42_pool42_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0262 : BasePool := (.leaf ⟨((43, 7976, 6040), (9976,
    -493,
    580), (760, 6020, -7955)), 3, 4,
    3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0263 : BasePool := (.leaf ⟨((4411, 7652, -4700), (-4180,
    -2885, -8620), (-7948, 5764, 1925)), 3, 4, 6,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0264 : BasePool := (.node gPool8p42_pool42_part_0262
    gPool8p42_pool42_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0265 : BasePool := (.leaf ⟨((-4085, -7720, -4880), (9128,
    -3629, -1900), (-304, -5228, 8525)), 3, 4,
    6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0266 : BasePool := (.leaf ⟨((139, 9848, -1760), (-4040,
    -1555, -9020), (-9152, 836, 3955)), 3, 4, 11,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0267 : BasePool := (.node gPool8p42_pool42_part_0265
    gPool8p42_pool42_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0268 : BasePool := (.node gPool8p42_pool42_part_0264
    gPool8p42_pool42_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0269 : BasePool := (.node gPool8p42_pool42_part_0261
    gPool8p42_pool42_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0270 : BasePool := (.leaf ⟨((-6931, 5608, -4540), (-5800,
    -8075, -1120), (-4292,
    1856, 8845)), 3, 4, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0271 : BasePool := (.leaf ⟨((9541, 812, -2900), (1540,
    -9595, 2380), (-2588, -2716,
    -9275)), 3, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0272 : BasePool := (.node gPool8p42_pool42_part_0270
    gPool8p42_pool42_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0273 : BasePool := (.leaf ⟨((965, -9020, 4220), (-9332,
    -2299, -2780), (3476,
    -3668, -8635)), 3, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0274 : BasePool := (.leaf ⟨((1555, 9860, -680), (5372,
    -1421, -8320), (-8296, 928,
    -5515)), 3, 4, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0275 : BasePool := (.node gPool8p42_pool42_part_0273
    gPool8p42_pool42_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0276 : BasePool := (.node gPool8p42_pool42_part_0272
    gPool8p42_pool42_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0277 : BasePool := (.leaf ⟨((-6293, 7424, 2320), (6976,
    6707, -2540),
    (-3440, 20, -9395)), 3, 4, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0278 : BasePool := (.leaf ⟨((-6355, 6040, 4820), (-2488,
    4309, -8680), (-7316,
    -6712, -1235)), 3, 4, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0279 : BasePool := (.node gPool8p42_pool42_part_0277
    gPool8p42_pool42_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0280 : BasePool := (.leaf ⟨((2125, -9772, 304), (6700,
    1229,
    -7328),
    (7120, 1760, 6805)), 3, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0281 : BasePool := (.leaf ⟨((-7955, 4484, -4088), (-4220,
    755, 9040), (4360,
    8912, 1291)), 3, 5, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0282 : BasePool := (.node gPool8p42_pool42_part_0280
    gPool8p42_pool42_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0283 : BasePool := (.node gPool8p42_pool42_part_0279
    gPool8p42_pool42_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0284 : BasePool := (.node gPool8p42_pool42_part_0276
    gPool8p42_pool42_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0285 : BasePool := (.node gPool8p42_pool42_part_0269
    gPool8p42_pool42_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0286 : BasePool := (.leaf ⟨((-685, -7052, 7064),
    (8180, 3661, 4448), (-5720, 6080, 5515)), 3, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0287 : BasePool := (.leaf ⟨((-2675, 9596, 928), (5380,
    2285, -8120), (-8000, -1672, -5771)), 3, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0288 : BasePool := (.node gPool8p42_pool42_part_0286
    gPool8p42_pool42_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0289 : BasePool := (.leaf ⟨((1235, -9836, 1352),
    (980, -1235, -9880), (9880, 1352, 811)), 3, 5, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0290 : BasePool := (.leaf ⟨((-5485, 7132, 4376), (-2020,
    3949, -8968), (-8120, -5800, -725)), 3, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0291 : BasePool := (.node gPool8p42_pool42_part_0289
    gPool8p42_pool42_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0292 : BasePool := (.node gPool8p42_pool42_part_0288
    gPool8p42_pool42_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0293 : BasePool := (.leaf ⟨((1595, 9628,
    2204), (-6740, -571, 7372), (7220, -2660, 6395)), 3, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0294 : BasePool := (.leaf ⟨((7675, -6028,
    -2204), (-700, 2629, -9628), (6380, 7540, 1595)), 3, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0295 : BasePool := (.node gPool8p42_pool42_part_0293
    gPool8p42_pool42_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0296 : BasePool := (.leaf ⟨((-5075, 2552,
    8236), (8600, 811, 5048), (620, 9640, -2605)), 3, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0297 : BasePool := (.leaf ⟨((8525, -2192, -4756),
    (-5200, -4619, -7192), (-620, 8600, -5075)), 3, 5, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0298 : BasePool := (.node gPool8p42_pool42_part_0296
    gPool8p42_pool42_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0299 : BasePool := (.node gPool8p42_pool42_part_0295
    gPool8p42_pool42_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0300 : BasePool := (.node gPool8p42_pool42_part_0292
    gPool8p42_pool42_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0301 : BasePool := (.leaf ⟨((1595, -9860, -580), (7220,
    763,
    6884), (-6740, -1516, 7237)), 3, 5, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0302 : BasePool := (.leaf ⟨((4205, -2660, -8680), (-4060,
    -9107, 824), (-8120, 3176, -4907)), 3, 5, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0303 : BasePool := (.node gPool8p42_pool42_part_0301
    gPool8p42_pool42_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0304 : BasePool := (.leaf ⟨((2995, 1280, 9460), (8800,
    -4213, -2216), (3700, 8984, -2387)), 3, 6, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0305 : BasePool := (.leaf ⟨((1675, -9856, -392), (1120,
    -205, 9940), (-9800, -1708, 1069)), 3, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0306 : BasePool := (.node gPool8p42_pool42_part_0304
    gPool8p42_pool42_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0307 : BasePool := (.node gPool8p42_pool42_part_0303
    gPool8p42_pool42_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0308 : BasePool := (.leaf ⟨((-6005, 8000, -200), (-4640,
    -3277, 8236), (6520, 5036, 5677)), 3, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0309 : BasePool := (.leaf ⟨((-5125, -8588, 284), (6500,
    -4091, -6412), (5620, -3100, 7675)), 3, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0310 : BasePool := (.node gPool8p42_pool42_part_0308
    gPool8p42_pool42_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0311 : BasePool := (.leaf ⟨((-8645, 5036, 52), (2180,
    3835,
    -8980), (-4540, -7748, -4411)), 3, 6, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0312 : BasePool := (.leaf ⟨((-2285, 8744, -4292), (8120,
    -725, -5800), (-5380, -4808, -6931)), 3, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0313 : BasePool := (.node gPool8p42_pool42_part_0311
    gPool8p42_pool42_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0314 : BasePool := (.node gPool8p42_pool42_part_0310
    gPool8p42_pool42_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0315 : BasePool := (.node gPool8p42_pool42_part_0307
    gPool8p42_pool42_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0316 : BasePool := (.node gPool8p42_pool42_part_0300
    gPool8p42_pool42_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0317 : BasePool := (.node gPool8p42_pool42_part_0285
    gPool8p42_pool42_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0318 : BasePool := (.leaf ⟨((-5995, 6160, 5120), (-400,
    6157, -7876), (-8000,
    -4924, -3443)), 3, 6, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0319 : BasePool := (.leaf ⟨((4165, -6508, -6356), (6020,
    -3269, 7292), (-6820,
    -6860, 2555)), 3, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0320 : BasePool := (.node gPool8p42_pool42_part_0318
    gPool8p42_pool42_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0321 : BasePool := (.leaf ⟨((1285, 7028, -7004), (4220,
    -6779, -6028),
    (-8980, -2180, -3835)), 3, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0322 : BasePool := (.leaf ⟨((5555, -8144, -1708), (4880,
    1525, 8600),
    (-6740, -5608, 4819)), 3, 6, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0323 : BasePool := (.node gPool8p42_pool42_part_0321
    gPool8p42_pool42_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0324 : BasePool := (.node gPool8p42_pool42_part_0320
    gPool8p42_pool42_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0325 : BasePool := (.leaf ⟨((2005, 9464, -2552), (-5720,
    3245, 7540), (7960, -52, 6061)), 3, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0326 : BasePool := (.leaf ⟨((-9365, 2768, 2176), (-80,
    -6349,
    7732), (3520, 7220, 5965)), 3, 6, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0327 : BasePool := (.node gPool8p42_pool42_part_0325
    gPool8p42_pool42_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0328 : BasePool := (.leaf ⟨((-1555, -3560, -9220),
    (-4040,
    8747, -2696), (9020, 3304, -2797)), 3, 6, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0329 : BasePool := (.leaf ⟨((8645, -2324, -4468), (2980,
    -4795, 8260), (-4060, -8468, -3451)), 3, 6, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0330 : BasePool := (.node gPool8p42_pool42_part_0328
    gPool8p42_pool42_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0331 : BasePool := (.node gPool8p42_pool42_part_0327
    gPool8p42_pool42_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0332 : BasePool := (.node gPool8p42_pool42_part_0324
    gPool8p42_pool42_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0333 : BasePool := (.leaf ⟨((-6125,
    -5800, -5380), (5288, 2059, -8240), (5884, -7888, 1805)), 4, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0334 : BasePool := (.leaf ⟨((-7435, 6520,
    -1520), (-1912, 109, 9820), (6416, 7588, 1165)), 4, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0335 : BasePool := (.node gPool8p42_pool42_part_0333
    gPool8p42_pool42_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0336 : BasePool := (.leaf ⟨((-1421, -9628,
    -2320), (-7780, -365, 6280), (-6128, 2696, -7435)), 4, 1, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0337 : BasePool := (.leaf ⟨((-1211, -9748,
    -1900), (-5380, -965, 8380), (-8348, 2036, -5125)), 4, 1, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0338 : BasePool := (.node gPool8p42_pool42_part_0336
    gPool8p42_pool42_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0339 : BasePool := (.node gPool8p42_pool42_part_0335
    gPool8p42_pool42_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0340 : BasePool := (.leaf ⟨((2387, -8984, 3700), (-2216,
    -4213, -8800), (9460, 1280, -2995)), 4, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0341 : BasePool := (.leaf ⟨((-4843, -7424, -4640),
    (-8576,
    2957, 4220), (-1760, 6020, -7795)), 4, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0342 : BasePool := (.node gPool8p42_pool42_part_0340
    gPool8p42_pool42_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0343 : BasePool := (.leaf ⟨((4619, 7192, 5200), (8600,
    -5075, -620), (2192, 4756, -8525)), 4, 1, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0344 : BasePool := (.leaf ⟨((4147, -1504, -8980), (-6496,
    -7403, -1760), (-6380, 6560, -4045)), 4, 1, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0345 : BasePool := (.node gPool8p42_pool42_part_0343
    gPool8p42_pool42_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0346 : BasePool := (.node gPool8p42_pool42_part_0342
    gPool8p42_pool42_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0347 : BasePool := (.node gPool8p42_pool42_part_0339
    gPool8p42_pool42_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0348 : BasePool := (.node gPool8p42_pool42_part_0332
    gPool8p42_pool42_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0349 : BasePool := (.leaf ⟨((-5165, 6380, 5720), (-748,
    -6989, 7120), (8536, 3248,
    4085)), 4, 1, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0350 : BasePool := (.leaf ⟨((-7685, -580, 6380), (-6388,
    -59, -7700), (484, -9988, -325)),
    4, 1, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0351 : BasePool := (.node gPool8p42_pool42_part_0349
    gPool8p42_pool42_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0352 : BasePool := (.leaf ⟨((-6349, 7168, -2900), (5600,
    1675, -8120), (-5332, -6776,
    -5075)), 4, 1, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0353 : BasePool := (.leaf ⟨((-2629, 6028, 7540), (-700,
    7675, -6380), (-9628, -2204,
    -1595)), 4, 1, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0354 : BasePool := (.node gPool8p42_pool42_part_0352
    gPool8p42_pool42_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0355 : BasePool := (.node gPool8p42_pool42_part_0351
    gPool8p42_pool42_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0356 : BasePool := (.leaf ⟨((-2699, -5320, -8032),
    (-8968,
    4435, 76),
    (3520, 7220, -5965)), 4, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0357 : BasePool := (.leaf ⟨((-7237, 6700, 1684), (-3620,
    -5755, 7340), (5884,
    4700, 6587)), 4, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0358 : BasePool := (.node gPool8p42_pool42_part_0356
    gPool8p42_pool42_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0359 : BasePool := (.leaf ⟨((1555, -7480, -6460), (-9656,
    245, -2608), (2108,
    6640, -7181)), 4, 2, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0360 : BasePool := (.leaf ⟨((-9965, -580, 680), (196,
    -8845,
    -4672), (872, -4640,
    8821)), 4, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0361 : BasePool := (.node gPool8p42_pool42_part_0359
    gPool8p42_pool42_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0362 : BasePool := (.node gPool8p42_pool42_part_0358
    gPool8p42_pool42_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0363 : BasePool := (.node gPool8p42_pool42_part_0355
    gPool8p42_pool42_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0364 : BasePool := (.leaf ⟨((-5611, -7280, 3952), (6448,
    -6835,
    -3436), (5200, 620, 8525)), 4, 2, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0365 : BasePool := (.leaf ⟨((-1363, -8120, -5684), (9800,
    -245, -2000),
    (1484, -5840, 7987)), 4, 2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0366 : BasePool := (.node gPool8p42_pool42_part_0364
    gPool8p42_pool42_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0367 : BasePool := (.leaf ⟨((9811, -1960, -52), (1352,
    6955,
    -7064),
    (1420, 6920, 7085)), 4, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0368 : BasePool := (.leaf ⟨((-1453, -9800, 1396), (7720,
    -2005, -6040),
    (6196, 200, 7853)), 4, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0369 : BasePool := (.node gPool8p42_pool42_part_0367
    gPool8p42_pool42_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0370 : BasePool := (.node gPool8p42_pool42_part_0366
    gPool8p42_pool42_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0371 : BasePool := (.leaf ⟨((-6283, 6520, -4256), (-4040,
    -7405, -5380), (-6656, -1660, 7283)), 4, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0372 : BasePool := (.leaf ⟨((517, -9820, 1844), (-7540,
    -1595, -6380), (6556, -1060, -7483)), 4, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0373 : BasePool := (.node gPool8p42_pool42_part_0371
    gPool8p42_pool42_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0374 : BasePool := (.leaf ⟨((6931, -5800, 4292),
    (5608, 8075, 1856), (-4540, 1120, 8845)), 4, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0375 : BasePool := (.leaf ⟨((5555, 8320, -140), (-8224,
    5515, 1432), (1268, -680, 9901)), 4, 3, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0376 : BasePool := (.node gPool8p42_pool42_part_0374
    gPool8p42_pool42_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0377 : BasePool := (.node gPool8p42_pool42_part_0373
    gPool8p42_pool42_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0378 : BasePool := (.node gPool8p42_pool42_part_0370
    gPool8p42_pool42_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0379 : BasePool := (.node gPool8p42_pool42_part_0363
    gPool8p42_pool42_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0380 : BasePool := (.node gPool8p42_pool42_part_0348
    gPool8p42_pool42_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0381 : BasePool := (.node gPool8p42_pool42_part_0317
    gPool8p42_pool42_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0382 : BasePool := (.leaf ⟨((3629, -980, -9272), (-5972,
    -7885, -1504), (-7160, 6080, -3445)), 4, 3, 14,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0383 : BasePool := (.leaf ⟨((7571, -5720, 3172), (728,
    -4085, -9104), (6500, 7120, -2675)), 4, 3, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0384 : BasePool := (.node gPool8p42_pool42_part_0382
    gPool8p42_pool42_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0385 : BasePool := (.leaf ⟨((-7955, 5180, -3160), (-3004,
    1165, 9472), (5272, 8480, 629)), 4, 3, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0386 : BasePool := (.leaf ⟨((-6899, -7168, -1060), (1280,
    235, -9920), (7132, -6976, 755)), 4, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0387 : BasePool := (.node gPool8p42_pool42_part_0385
    gPool8p42_pool42_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0388 : BasePool := (.node gPool8p42_pool42_part_0384
    gPool8p42_pool42_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0389 : BasePool := (.leaf ⟨((5971, -6328, 4940), (-3880,
    3115, 8680), (-7028, -7096, -595)), 4, 4, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0390 : BasePool := (.leaf ⟨((6667, 5744, 4760), (-944,
    -5683, 8180), (7400, -5900, -3245)), 4, 4, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0391 : BasePool := (.node gPool8p42_pool42_part_0389
    gPool8p42_pool42_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0392 : BasePool := (.leaf ⟨((-2989, -4148, -8600),
    (-7220,
    -4915, 4880), (-6248, 7664, -1525)), 4, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0393 : BasePool := (.leaf ⟨((-8845, 4060, 2320), (4388,
    5491, 7120), (1616, 7312, -6635)), 4, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0394 : BasePool := (.node gPool8p42_pool42_part_0392
    gPool8p42_pool42_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0395 : BasePool := (.node gPool8p42_pool42_part_0391
    gPool8p42_pool42_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0396 : BasePool := (.node gPool8p42_pool42_part_0388
    gPool8p42_pool42_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0397 : BasePool := (.leaf ⟨((5491, 6212, 5600), (6460,
    -7405, 1880), (5312, 2584, -8075)),
    4, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0398 : BasePool := (.leaf ⟨((781, 3392, 9380), (1280,
    -9365,
    3280), (9892, 944, -1165)), 4, 4, 12,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0399 : BasePool := (.node gPool8p42_pool42_part_0397
    gPool8p42_pool42_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0400 : BasePool := (.leaf ⟨((2285, 4420, 8680), (-3268,
    -8051, 4960), (9176, -3968, -395)), 4, 4, 12,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0401 : BasePool := (.leaf ⟨((-2797, -6404, -7160),
    (-9404,
    3347, 680), (1960, 6920, -6955)), 4, 4, 13,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0402 : BasePool := (.node gPool8p42_pool42_part_0400
    gPool8p42_pool42_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0403 : BasePool := (.node gPool8p42_pool42_part_0399
    gPool8p42_pool42_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0404 : BasePool := (.leaf ⟨((-5419, -8408, -200), (4360,
    -2605, -8620), (7192, -4756,
    5075)), 4, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0405 : BasePool := (.leaf ⟨((-5075, 8600, 620), (7192,
    4619,
    -5200), (-4756, -2192,
    -8525)), 4, 4, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0406 : BasePool := (.node gPool8p42_pool42_part_0404
    gPool8p42_pool42_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0407 : BasePool := (.leaf ⟨((-4091, 8588, -3100), (-6500,
    -5125, -5620), (-6412,
    -284, 7675)), 4, 4, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0408 : BasePool := (.leaf ⟨((5845, 7016, 4088), (8120,
    -5075, -2900), (40, 5012,
    -8659)), 4, 5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0409 : BasePool := (.node gPool8p42_pool42_part_0407
    gPool8p42_pool42_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0410 : BasePool := (.node gPool8p42_pool42_part_0406
    gPool8p42_pool42_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0411 : BasePool := (.node gPool8p42_pool42_part_0403
    gPool8p42_pool42_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0412 : BasePool := (.node gPool8p42_pool42_part_0396
    gPool8p42_pool42_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0413 : BasePool := (.leaf ⟨((-9365, 2768, -2176), (-80,
    -6349, -7732), (-3520, -7220, 5965)), 4, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0414 : BasePool := (.leaf ⟨((-3115, -9272, 2104), (-1880,
    2771, 9428), (-9320, 2540, -2605)), 4, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0415 : BasePool := (.node gPool8p42_pool42_part_0413
    gPool8p42_pool42_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0416 : BasePool := (.leaf ⟨((4045, 6560, 6380), (1760,
    -7403, 6496), (8980, -1504, -4147)), 4, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0417 : BasePool := (.leaf ⟨((-4595, -8848, 836), (2960,
    -2411,
    -9248), (8380, -4000, 3725)), 4, 5, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0418 : BasePool := (.node gPool8p42_pool42_part_0416
    gPool8p42_pool42_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0419 : BasePool := (.node gPool8p42_pool42_part_0415
    gPool8p42_pool42_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0420 : BasePool := (.leaf ⟨((-3445, -8480, -4040),
    (6080, 1267, -7844), (7160, -5156, 4717)), 4, 5, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0421 : BasePool := (.leaf ⟨((-2605, 9496, -1772),
    (-6920, -3115, -6520), (-6740, -472, 7379)), 4, 5, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0422 : BasePool := (.node gPool8p42_pool42_part_0420
    gPool8p42_pool42_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0423 : BasePool := (.leaf ⟨((5845, 7784,
    2312), (7880, -6125, 700), (1960, 1412, -9709)), 4, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0424 : BasePool := (.leaf ⟨((8005, -4420, -4060),
    (1100, -5573, 8236), (-5900, -7036, -3973)), 4, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0425 : BasePool := (.node gPool8p42_pool42_part_0423
    gPool8p42_pool42_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0426 : BasePool := (.node gPool8p42_pool42_part_0422
    gPool8p42_pool42_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0427 : BasePool := (.node gPool8p42_pool42_part_0419
    gPool8p42_pool42_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0428 : BasePool := (.leaf ⟨((-4085, 728, 9104), (-5720,
    7571, -3172), (-7120, -6500, -2675)), 4, 5, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0429 : BasePool := (.leaf ⟨((-755, 9764, 2048), (-9820,
    -365, -1880), (-1760, -2152, 9611)), 4, 6, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0430 : BasePool := (.node gPool8p42_pool42_part_0428
    gPool8p42_pool42_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0431 : BasePool := (.leaf ⟨((1595, -9860, 580), (7220,
    763,
    -6884), (6740, 1516, 7237)), 4, 6, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0432 : BasePool := (.leaf ⟨((-2555, 8516, -4588), (-9580,
    -2885, -20), (-1340, 4388, 8891)), 4, 6, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0433 : BasePool := (.node gPool8p42_pool42_part_0431
    gPool8p42_pool42_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0434 : BasePool := (.node gPool8p42_pool42_part_0430
    gPool8p42_pool42_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0435 : BasePool := (.leaf ⟨((4085, 8848, -2264), (4880,
    -4211, -7652), (-7720, 2020, -6035)), 4, 6, 9,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0436 : BasePool := (.leaf ⟨((5165, 1144, -8492), (7480,
    4235, 5120), (4180, -8992, 1331)), 4, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0437 : BasePool := (.node gPool8p42_pool42_part_0435
    gPool8p42_pool42_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0438 : BasePool := (.leaf ⟨((1235, -9836, -1352), (980,
    -1235, 9880), (-9880, -1352, 811)), 4, 6, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0439 : BasePool := (.leaf ⟨((-2765, -4672, -8404), (8320,
    3221, -4528), (4820, -8240, 2995)), 4, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0440 : BasePool := (.node gPool8p42_pool42_part_0438
    gPool8p42_pool42_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0441 : BasePool := (.node gPool8p42_pool42_part_0437
    gPool8p42_pool42_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0442 : BasePool := (.node gPool8p42_pool42_part_0434
    gPool8p42_pool42_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0443 : BasePool := (.node gPool8p42_pool42_part_0427
    gPool8p42_pool42_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0444 : BasePool := (.node gPool8p42_pool42_part_0412
    gPool8p42_pool42_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0445 : BasePool := (.leaf ⟨((-9485, 3164, -352), (-2980,
    -8435, 4480), (1120,
    4352, 8939)), 4, 6, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0446 : BasePool := (.leaf ⟨((-365, 8984, 4388), (6520,
    -3115, 6920), (7580, 3112,
    -5741)), 4, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0447 : BasePool := (.node gPool8p42_pool42_part_0445
    gPool8p42_pool42_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0448 : BasePool := (.leaf ⟨((395, -3968, -9176), (4960,
    8051, -3268), (8680,
    -4420, 2285)), 4, 6, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0449 : BasePool := (.leaf ⟨((-2245, 8260, -5180), (-9100,
    133, 4156), (3500, 5644,
    7483)), 4, 6, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0450 : BasePool := (.node gPool8p42_pool42_part_0448
    gPool8p42_pool42_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0451 : BasePool := (.node gPool8p42_pool42_part_0447
    gPool8p42_pool42_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0452 : BasePool := (.leaf ⟨((-3115, -9368, 1624), (5320,
    -301, 8468),
    (-7880, 3500, 5075)), 4, 6, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0453 : BasePool := (.leaf ⟨((-6805, -7328, 304), (1760,
    -1229, 9772), (-7120,
    6700, 2125)), 4, 6, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0454 : BasePool := (.node gPool8p42_pool42_part_0452
    gPool8p42_pool42_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0455 : BasePool := (.leaf ⟨((5655, 6786, -4698), (-2610,
    6873, 6786), (7830,
    -2610, 5655)), 0, 6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0456 : BasePool := (.leaf ⟨((7685, -5452, 3364), (-6380,
    -6989, 3248), (580, -4640,
    -8845)), 2, 5, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0457 : BasePool := (.node gPool8p42_pool42_part_0455
    gPool8p42_pool42_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0458 : BasePool := (.node gPool8p42_pool42_part_0454
    gPool8p42_pool42_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0459 : BasePool := (.node gPool8p42_pool42_part_0451
    gPool8p42_pool42_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0460 : BasePool := (.leaf ⟨((8845, 1856, -4292), (2320,
    -9715,
    580), (-4060, -1508, -9019)), 3, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0461 : BasePool := (.leaf ⟨((1363, -5684, 8120), (-5684,
    -7163,
    -4060), (8120, -4060, -4205)), 2, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0462 : BasePool := (.node gPool8p42_pool42_part_0460
    gPool8p42_pool42_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0463 : BasePool := (.leaf ⟨((1081, -9890, 1058), (-8050,
    -1495, -5750), (5842, -230, -8119)), 2, 2, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0464 : BasePool := (.leaf ⟨((7015, 6854, -1978), (7130,
    -6647,
    2254), (230, -2990, -9545)), 4, 5, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0465 : BasePool := (.node gPool8p42_pool42_part_0463
    gPool8p42_pool42_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0466 : BasePool := (.node gPool8p42_pool42_part_0462
    gPool8p42_pool42_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0467 : BasePool := (.leaf ⟨((-6805, -6560, -3280),
    (6560, -7445, 1280), (-3280, -1280, 9365)), 3, 0, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0468 : BasePool := (.leaf ⟨((-1305, -6090, 7830),
    (1470, -7929, -5922), (9810, 378, 1929)), 0, 5, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0469 : BasePool := (.node gPool8p42_pool42_part_0467
    gPool8p42_pool42_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0470 : BasePool := (.leaf ⟨((6345, 630, -7710),
    (-4770, 8169, -3258), (6090, 5742, 5481)), 0, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0471 : BasePool := (.leaf ⟨((3245, 8180, -4760), (2380,
    4165, 8780), (9160, -3980, -595)), 2, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0472 : BasePool := (.node gPool8p42_pool42_part_0470
    gPool8p42_pool42_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0473 : BasePool := (.node gPool8p42_pool42_part_0469
    gPool8p42_pool42_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0474 : BasePool := (.node gPool8p42_pool42_part_0466
    gPool8p42_pool42_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0475 : BasePool := (.node gPool8p42_pool42_part_0459
    gPool8p42_pool42_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0476 : BasePool := (.leaf ⟨((-1915, 9820, 20), (-9220,
    -1805, 3440), (3380, 640, 9395)), 3, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0477 : BasePool := (.leaf ⟨((-6835,
    -7220, 1120), (620, 955, 9940), (-7280, 6860, -205)), 4, 0, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0478 : BasePool := (.node gPool8p42_pool42_part_0476
    gPool8p42_pool42_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0479 : BasePool := (.leaf ⟨((4435,
    -5320, 7220), (-5320, -8045, -2660), (7220, -2660, -6395)), 4, 0, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0480 : BasePool := (.leaf ⟨((-3465,
    6930, 6330), (8298, 5415, -1386), (-4386, 4770, -7623)), 0, 2, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0481 : BasePool := (.node gPool8p42_pool42_part_0479
    gPool8p42_pool42_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0482 : BasePool := (.node gPool8p42_pool42_part_0478
    gPool8p42_pool42_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0483 : BasePool := (.leaf ⟨((-2871, -2610, -9222),
    (-6570,
    7545, -90), (6978, 6030, -3879)), 0, 3, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0484 : BasePool := (.leaf ⟨((9705, 1530, -1890), (-1998,
    585, -9786), (-1386, 9870, 873)), 0, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0485 : BasePool := (.node gPool8p42_pool42_part_0483
    gPool8p42_pool42_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0486 : BasePool := (.leaf ⟨((9495, -2982, -1026), (1470,
    7065, -6930), (2790, 6426, 7143)), 0, 5, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0487 : BasePool := (.leaf ⟨((-7785, -2202, -5886),
    (-3630,
    9225, 1350), (5130, 3186, -7977)), 0, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0488 : BasePool := (.node gPool8p42_pool42_part_0486
    gPool8p42_pool42_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0489 : BasePool := (.node gPool8p42_pool42_part_0485
    gPool8p42_pool42_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0490 : BasePool := (.node gPool8p42_pool42_part_0482
    gPool8p42_pool42_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0491 : BasePool := (.leaf ⟨((-5145, 7830, 3510), (-3510,
    -5655, 7470), (7830, 2610, 5655)), 0, 0,
    23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0492 : BasePool := (.leaf ⟨((-7795, 6140, -1280), (3940,
    3205, -8620), (-4880, -7220, -4915)), 2, 0, 15,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0493 : BasePool := (.node gPool8p42_pool42_part_0491
    gPool8p42_pool42_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0494 : BasePool := (.leaf ⟨((9485, 2320, 2180), (-1120,
    8845, -4540), (-2980, 4060, 8645)), 3, 0, 8,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0495 : BasePool := (.leaf ⟨((3115, -6520, 6920), (7880,
    5845, 1960), (-5320, 4840, 6955)), 4, 0, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0496 : BasePool := (.node gPool8p42_pool42_part_0494
    gPool8p42_pool42_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0497 : BasePool := (.node gPool8p42_pool42_part_0493
    gPool8p42_pool42_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0498 : BasePool := (.leaf ⟨((9705, 1890, -1530), (1386,
    873,
    9870), (1998, -9786, 585)), 0, 1, 10,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0499 : BasePool := (.leaf ⟨((-1527, -9486, 2790), (-2790,
    -2295, -9330), (9486, -2202, -2295)), 0, 1, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0500 : BasePool := (.node gPool8p42_pool42_part_0498
    gPool8p42_pool42_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0501 : BasePool := (.leaf ⟨((8169, -5058, -2790), (4842,
    8631, -1470), (3150, -150, 9495)), 0, 1,
    12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0502 : BasePool := (.leaf ⟨((8361, 1770, -5202), (2850,
    -9495, 1350), (-4698, -2610, -8439)), 0, 2, 4,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0503 : BasePool := (.node gPool8p42_pool42_part_0501
    gPool8p42_pool42_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0504 : BasePool := (.node gPool8p42_pool42_part_0500
    gPool8p42_pool42_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0505 : BasePool := (.node gPool8p42_pool42_part_0497
    gPool8p42_pool42_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0506 : BasePool := (.node gPool8p42_pool42_part_0490
    gPool8p42_pool42_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0507 : BasePool := (.node gPool8p42_pool42_part_0475
    gPool8p42_pool42_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0508 : BasePool := (.node gPool8p42_pool42_part_0444
    gPool8p42_pool42_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0509 : BasePool := (.node gPool8p42_pool42_part_0381
    gPool8p42_pool42_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p42_pool42_part_0510 : BasePool := (.node gPool8p42_pool42_part_0254
    gPool8p42_pool42_part_0509)

/-- Generated certificate root. -/
noncomputable def pool42 : BasePool := gPool8p42_pool42_part_0510

theorem pool42_ok : poolValid 23 29 dirs23 dirs29 pool42 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
