/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p82 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool82` for the quad geo pool8p82 case. -/
noncomputable abbrev gPool8p82_pool82_part_0000 : BasePool := (.leaf ⟨((4973, -6040, 6236), (-8680,
    -3595, 3440), (164, -7120, -7027)), 1, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0001 : BasePool := (.leaf ⟨((389, -8380, -5452), (-1652,
    -5435,
    8236), (-9860, 580, -1595)), 1, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0002 : BasePool := (.node gPool8p82_pool82_part_0000
    gPool8p82_pool82_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0003 : BasePool := (.leaf ⟨((-5741, 5788, 5800), (-4700,
    3475,
    -8120), (-6712, -7384, 725)), 1, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0004 : BasePool := (.leaf ⟨((2933, -9544, -640), (-1544,
    -1133, 9820),
    (-9440, -2780, -1805)), 1, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0005 : BasePool := (.node gPool8p82_pool82_part_0003
    gPool8p82_pool82_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0006 : BasePool := (.node gPool8p82_pool82_part_0002
    gPool8p82_pool82_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0007 : BasePool := (.leaf ⟨((-7483, 1844, 6380), (-6556,
    -517, -7540), (-1060, -9820, 1595)), 1, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0008 : BasePool := (.leaf ⟨((-9205, 3440, 1880), (-2768,
    -9101,
    3100), (2776, 2332, 9325)), 1, 4, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0009 : BasePool := (.node gPool8p82_pool82_part_0007
    gPool8p82_pool82_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0010 : BasePool := (.leaf ⟨((1165, 9232, 3676), (-3280,
    3851,
    -8632), (-9380, -200, 3475)), 1, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0011 : BasePool := (.leaf ⟨((3595, -872, -9296), (6040,
    -7379,
    3028), (-7120, -6700, -2125)), 1, 5, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0012 : BasePool := (.node gPool8p82_pool82_part_0010
    gPool8p82_pool82_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0013 : BasePool := (.node gPool8p82_pool82_part_0009
    gPool8p82_pool82_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0014 : BasePool := (.node gPool8p82_pool82_part_0006
    gPool8p82_pool82_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0015 : BasePool := (.leaf ⟨((8635, -3476,
    -3668), (4220, 965, 9020), (-2780, -9332, 2299)), 1, 5, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0016 : BasePool := (.leaf ⟨((-2605, -9580,
    -1240), (-8660, 1747, 4696), (-4280, 2296, -8747)), 1, 5, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0017 : BasePool := (.node gPool8p82_pool82_part_0015
    gPool8p82_pool82_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0018 : BasePool := (.leaf ⟨((5075,
    8468, -1624), (7700, -5299, -3568), (-3880, 560, -9205)), 1, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0019 : BasePool := (.leaf ⟨((-2675,
    -9596, 928), (-5380, 2285, 8120), (-8000, 1672, -5771)), 1, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0020 : BasePool := (.node gPool8p82_pool82_part_0018
    gPool8p82_pool82_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0021 : BasePool := (.node gPool8p82_pool82_part_0017
    gPool8p82_pool82_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0022 : BasePool := (.leaf ⟨((7675, 5524, 3268), (-5380,
    8315, -1420), (-3500, -668, 9349)), 1, 6, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0023 : BasePool := (.leaf ⟨((7483, -3500, -5644), (5180,
    -2245, 8260), (-4156, -9100, 133)), 2, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0024 : BasePool := (.node gPool8p82_pool82_part_0022
    gPool8p82_pool82_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0025 : BasePool := (.leaf ⟨((6541, -4880, -5788), (-7088,
    -6635, -2416), (-2660, 5680, -7795)), 2, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0026 : BasePool := (.leaf ⟨((-7685, 580, 6380), (6388,
    -59,
    7700), (484, 9988, -325)), 2, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0027 : BasePool := (.node gPool8p82_pool82_part_0025
    gPool8p82_pool82_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0028 : BasePool := (.node gPool8p82_pool82_part_0024
    gPool8p82_pool82_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0029 : BasePool := (.node gPool8p82_pool82_part_0021
    gPool8p82_pool82_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0030 : BasePool := (.node gPool8p82_pool82_part_0014
    gPool8p82_pool82_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0031 : BasePool := (.leaf ⟨((6707, -6976, -2540), (-7424,
    -6293, -2320), (20, 3440, -9395)),
    2, 4, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0032 : BasePool := (.leaf ⟨((1939, 9448, 2660), (7880,
    -3115, 5320), (5852, 1064, -8045)), 2, 4,
    10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0033 : BasePool := (.node gPool8p82_pool82_part_0031
    gPool8p82_pool82_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0034 : BasePool := (.leaf ⟨((2827, -7736, -5680), (8264,
    4973, -2660), (4880, -3940, 7795)), 2,
    4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0035 : BasePool := (.leaf ⟨((-5435, 8380, -580), (-1652,
    -389, 9860), (8236, 5452, 1595)), 2, 4, 12,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0036 : BasePool := (.node gPool8p82_pool82_part_0034
    gPool8p82_pool82_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0037 : BasePool := (.node gPool8p82_pool82_part_0033
    gPool8p82_pool82_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0038 : BasePool := (.leaf ⟨((-469, 9992, -200), (9320,
    365,
    -3620), (-3608, -356, -9325)), 2,
    4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0039 : BasePool := (.leaf ⟨((5933, -7444, -3080), (-8044,
    -5683, -1760), (-440, 3520, -9355)), 2, 4,
    18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0040 : BasePool := (.node gPool8p82_pool82_part_0038
    gPool8p82_pool82_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0041 : BasePool := (.leaf ⟨((7571, -5128, 4060), (6280,
    7435, -2320), (-1828, 4304, 8845)), 2,
    4, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0042 : BasePool := (.leaf ⟨((-6395, 6460, -4180), (-532,
    5051, 8620), (7676, 5732, -2885)), 2, 4, 24,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0043 : BasePool := (.node gPool8p82_pool82_part_0041
    gPool8p82_pool82_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0044 : BasePool := (.node gPool8p82_pool82_part_0040
    gPool8p82_pool82_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0045 : BasePool := (.node gPool8p82_pool82_part_0037
    gPool8p82_pool82_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0046 : BasePool := (.leaf ⟨((-2555, 9460, -2020), (1340,
    -1723, -9764), (-9580,
    -2764, -827)), 2, 5, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0047 : BasePool := (.leaf ⟨((965, 2036, 9748), (-8380,
    -5125, 1900), (5380, -8348,
    1211)), 2, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0048 : BasePool := (.node gPool8p82_pool82_part_0046
    gPool8p82_pool82_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0049 : BasePool := (.leaf ⟨((-7885, 3116, -5312), (980,
    -7885, -6080), (-6080,
    -5312, 5909)), 2, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0050 : BasePool := (.leaf ⟨((-8435, 304, 5372), (80,
    9995,
    -440), (-5380, -328,
    -8429)), 2, 5, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0051 : BasePool := (.node gPool8p82_pool82_part_0049
    gPool8p82_pool82_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0052 : BasePool := (.node gPool8p82_pool82_part_0048
    gPool8p82_pool82_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0053 : BasePool := (.leaf ⟨((-7571, 6500, -728), (3172,
    2675, -9104),
    (-5720, -7120, -4085)), 3, 2, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0054 : BasePool := (.leaf ⟨((4595, 8380, 2960), (836,
    -3725,
    9248), (8848,
    -4000, -2411)), 3, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0055 : BasePool := (.node gPool8p82_pool82_part_0053
    gPool8p82_pool82_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0056 : BasePool := (.leaf ⟨((-1613, 4640, 8716), (-1760,
    8555, -4880),
    (-9716, -2320, -563)), 3, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0057 : BasePool := (.leaf ⟨((-2989, -8600, 4148), (6248,
    1525, 7664), (-7220,
    4880, 4915)), 3, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0058 : BasePool := (.node gPool8p82_pool82_part_0056
    gPool8p82_pool82_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0059 : BasePool := (.node gPool8p82_pool82_part_0055
    gPool8p82_pool82_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0060 : BasePool := (.node gPool8p82_pool82_part_0052
    gPool8p82_pool82_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0061 : BasePool := (.node gPool8p82_pool82_part_0045
    gPool8p82_pool82_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0062 : BasePool := (.node gPool8p82_pool82_part_0030
    gPool8p82_pool82_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0063 : BasePool := (.leaf ⟨((-43, 9160,
    -4024), (-9880, 595, 1460), (1576, 3980, 9043)), 3, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0064 : BasePool := (.leaf ⟨((-1907, -9820, -176),
    (4700, -755, -8800), (8624, -1760, 4757)), 3, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0065 : BasePool := (.node gPool8p82_pool82_part_0063
    gPool8p82_pool82_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0066 : BasePool := (.leaf ⟨((3221, -80, -9472),
    (5072, -8435, 1796), (-8000, -5380, -2675)), 3, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0067 : BasePool := (.leaf ⟨((9101, -3440, -2332),
    (-2768, -9205, 2776), (-3100, -1880, -9325)), 3, 2, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0068 : BasePool := (.node gPool8p82_pool82_part_0066
    gPool8p82_pool82_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0069 : BasePool := (.node gPool8p82_pool82_part_0065
    gPool8p82_pool82_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0070 : BasePool := (.leaf ⟨((3277,
    -2320, -9164), (9040, 3605, 2320), (2764, -9040, 3277)), 3, 2, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0071 : BasePool := (.leaf ⟨((-7403, 6560,
    1504), (-1760, -4045, 8980), (6496, 6380, 4147)), 3, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0072 : BasePool := (.node gPool8p82_pool82_part_0070
    gPool8p82_pool82_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0073 : BasePool := (.leaf ⟨((5933, -3080,
    -7444), (-440, -9355, 3520), (-8044, -1760, -5683)), 3, 3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0074 : BasePool := (.leaf ⟨((-4883, -8680,
    -956), (-1240, -395, 9920), (-8644, 4960, -883)), 3, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0075 : BasePool := (.node gPool8p82_pool82_part_0073
    gPool8p82_pool82_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0076 : BasePool := (.node gPool8p82_pool82_part_0072
    gPool8p82_pool82_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0077 : BasePool := (.node gPool8p82_pool82_part_0069
    gPool8p82_pool82_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0078 : BasePool := (.leaf ⟨((1669, -9220, 3508), (5908,
    -1915, -7844), (7900, 3380, 5125)), 3, 3, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0079 : BasePool := (.leaf ⟨((-7379, 4280, -5228), (-6728,
    -5365, 5104), (-620, 7280, 6835)), 3, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0080 : BasePool := (.node gPool8p82_pool82_part_0078
    gPool8p82_pool82_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0081 : BasePool := (.leaf ⟨((1133, -2780, -9544), (-9820,
    -1805, -640), (-1544, 9440, -2933)), 3, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0082 : BasePool := (.leaf ⟨((-7685, 6380, 580), (-484,
    325,
    -9988), (-6388, -7700, 59)), 3, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0083 : BasePool := (.node gPool8p82_pool82_part_0081
    gPool8p82_pool82_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0084 : BasePool := (.node gPool8p82_pool82_part_0080
    gPool8p82_pool82_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0085 : BasePool := (.leaf ⟨((-7669, 6040, 2192), (-5992,
    -7955, 956), (2320, -580, 9715)), 3, 3, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0086 : BasePool := (.leaf ⟨((493, -1624, -9860), (-7624,
    -6443, 680), (-6460, 7480, -1555)), 3, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0087 : BasePool := (.node gPool8p82_pool82_part_0085
    gPool8p82_pool82_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0088 : BasePool := (.leaf ⟨((4973, -8264, 2660), (7736,
    2827, -5680), (3940, 4880, 7795)), 3, 4, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0089 : BasePool := (.leaf ⟨((595, -9160, -3980), (4168,
    3851, -8240), (9076, -1168, 4045)), 3, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0090 : BasePool := (.node gPool8p82_pool82_part_0088
    gPool8p82_pool82_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0091 : BasePool := (.node gPool8p82_pool82_part_0087
    gPool8p82_pool82_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0092 : BasePool := (.node gPool8p82_pool82_part_0084
    gPool8p82_pool82_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0093 : BasePool := (.node gPool8p82_pool82_part_0077
    gPool8p82_pool82_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0094 : BasePool := (.leaf ⟨((-4205, -4060, -8120),
    (-5348,
    8339, -1400), (7336, 3752,
    -5675)), 3, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0095 : BasePool := (.leaf ⟨((-4805, 6740, 5620), (-6332,
    -7099, 3100), (6076, -2068,
    7675)), 3, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0096 : BasePool := (.node gPool8p82_pool82_part_0094
    gPool8p82_pool82_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0097 : BasePool := (.leaf ⟨((1805, -9440, 2780), (-9248,
    -661, 3760), (-3364,
    -3248, -8845)), 3, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0098 : BasePool := (.leaf ⟨((5845, -1960, -7880), (-2312,
    -9709, 700), (-7784,
    1412, -6125)), 3, 4, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0099 : BasePool := (.node gPool8p82_pool82_part_0097
    gPool8p82_pool82_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0100 : BasePool := (.node gPool8p82_pool82_part_0096
    gPool8p82_pool82_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0101 : BasePool := (.leaf ⟨((-1805, 7472, -6404), (-3440,
    5621,
    7528), (9220, 3560, 1555)), 3, 5, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0102 : BasePool := (.leaf ⟨((-5365, 7624, 3632), (8120,
    3475, 4700),
    (2320, 5468, -8051)), 3, 5, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0103 : BasePool := (.node gPool8p82_pool82_part_0101
    gPool8p82_pool82_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0104 : BasePool := (.leaf ⟨((-7955, 4220, 4360), (-5180,
    -8467,
    -1256), (3160, -3256, 8917)), 3, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0105 : BasePool := (.leaf ⟨((-9485, 3056, 892), (2320,
    8555,
    -4640),
    (-2180, -4192, -8819)), 3, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0106 : BasePool := (.node gPool8p82_pool82_part_0104
    gPool8p82_pool82_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0107 : BasePool := (.node gPool8p82_pool82_part_0103
    gPool8p82_pool82_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0108 : BasePool := (.node gPool8p82_pool82_part_0100
    gPool8p82_pool82_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0109 : BasePool := (.leaf ⟨((4915, -8236, 2848),
    (8620, 5075, -200), (-1280, 2552, 9589)), 3, 6, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0110 : BasePool := (.leaf ⟨((-725, -8968, -4376), (5800,
    -3949, 7132), (-8120, -2020, 5485)), 3, 6, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0111 : BasePool := (.node gPool8p82_pool82_part_0109
    gPool8p82_pool82_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0112 : BasePool := (.leaf ⟨((-3955, 6820, -6160),
    (6820, -2317, -6944), (-6160, -6944, -3733)), 3, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0113 : BasePool := (.leaf ⟨((5555, 8320, 140),
    (3520, -2197, -9104), (-7540, 5104, -4147)), 3, 6, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0114 : BasePool := (.node gPool8p82_pool82_part_0112
    gPool8p82_pool82_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0115 : BasePool := (.node gPool8p82_pool82_part_0111
    gPool8p82_pool82_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0116 : BasePool := (.leaf ⟨((-2245,
    -5180, -8260), (3500, 7483, -5644), (9100, -4156, 133)), 3, 6, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0117 : BasePool := (.leaf ⟨((-2675, 1796,
    9472), (5380, 8435, -80), (-8000, 5072, -3221)), 3, 6, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0118 : BasePool := (.node gPool8p82_pool82_part_0116
    gPool8p82_pool82_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0119 : BasePool := (.leaf ⟨((-3595, 7120,
    6040), (-9296, -2125, -3028), (-872, -6700, 7379)), 4, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0120 : BasePool := (.leaf ⟨((8315, -3380, 4420),
    (5564, 5125, -6548), (-52, 7900, 6139)), 4, 2, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0121 : BasePool := (.node gPool8p82_pool82_part_0119
    gPool8p82_pool82_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0122 : BasePool := (.node gPool8p82_pool82_part_0118
    gPool8p82_pool82_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0123 : BasePool := (.node gPool8p82_pool82_part_0115
    gPool8p82_pool82_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0124 : BasePool := (.node gPool8p82_pool82_part_0108
    gPool8p82_pool82_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0125 : BasePool := (.node gPool8p82_pool82_part_0093
    gPool8p82_pool82_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0126 : BasePool := (.node gPool8p82_pool82_part_0062
    gPool8p82_pool82_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0127 : BasePool := (.leaf ⟨((-9715, 2080, 1180), (-1856,
    -3445, -9208), (-1508, -9160, 3731)), 4,
    2, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0128 : BasePool := (.leaf ⟨((8555, -4880, -1760), (5104,
    8525, 1172), (928, -1900, 9779)), 4, 2, 13,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0129 : BasePool := (.node gPool8p82_pool82_part_0127
    gPool8p82_pool82_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0130 : BasePool := (.leaf ⟨((-8275, 5620, -200), (-1676,
    -2125, 9632), (5368, 8000, 2699)), 4, 2,
    17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0131 : BasePool := (.leaf ⟨((6989, 400, -7148), (-3248,
    -8725, -3664), (-6380, 4880, -5965)), 4, 2, 17,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0132 : BasePool := (.node gPool8p82_pool82_part_0130
    gPool8p82_pool82_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0133 : BasePool := (.node gPool8p82_pool82_part_0129
    gPool8p82_pool82_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0134 : BasePool := (.leaf ⟨((9019, -4060, 1508), (2708,
    8005, 5356), (-3380, -4420, 8315)),
    4, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0135 : BasePool := (.leaf ⟨((-3571, 9040, -2372), (-9328,
    -3605, 304), (-580, 2320, 9715)), 4, 3,
    10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0136 : BasePool := (.node gPool8p82_pool82_part_0134
    gPool8p82_pool82_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0137 : BasePool := (.leaf ⟨((9203, -3920, 196), (3920,
    9205,
    40), (-196, 40, 10003)), 4, 3, 12,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0138 : BasePool := (.leaf ⟨((1285, -8980, 4220), (-7004,
    -3835, -6028), (7028, -2180, -6779)), 4, 3, 15,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0139 : BasePool := (.node gPool8p82_pool82_part_0137
    gPool8p82_pool82_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0140 : BasePool := (.node gPool8p82_pool82_part_0136
    gPool8p82_pool82_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0141 : BasePool := (.node gPool8p82_pool82_part_0133
    gPool8p82_pool82_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0142 : BasePool := (.leaf ⟨((1165, -9892, 944), (9380,
    781,
    -3392), (3280, 1280,
    9365)), 4, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0143 : BasePool := (.leaf ⟨((-1805, 6404, 7472), (-9220,
    1555, -3560), (-3440, -7528,
    5621)), 4, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0144 : BasePool := (.node gPool8p82_pool82_part_0142
    gPool8p82_pool82_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0145 : BasePool := (.leaf ⟨((-3245, -8716, -3688), (2380,
    -4525, 8600), (-9160,
    1912, 3541)), 4, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0146 : BasePool := (.leaf ⟨((4205, 8680, -2660), (8120,
    -4907, -3176), (-4060, -824,
    -9107)), 4, 5, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0147 : BasePool := (.node gPool8p82_pool82_part_0145
    gPool8p82_pool82_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0148 : BasePool := (.node gPool8p82_pool82_part_0144
    gPool8p82_pool82_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0149 : BasePool := (.leaf ⟨((4915, -2848, -8236), (1280,
    9589, -2552),
    (8620, 200, 5075)), 4, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0150 : BasePool := (.leaf ⟨((-4045, 1168, 9076), (8240,
    -3851, 4168), (3980,
    9160, 595)), 4, 6, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0151 : BasePool := (.node gPool8p82_pool82_part_0149
    gPool8p82_pool82_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0152 : BasePool := (.leaf ⟨((4805, 8764, -452), (1420,
    -1285, -9820), (-8660,
    4652, -1861)), 4, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0153 : BasePool := (.leaf ⟨((2245, -5908, -7756), (8260,
    5381, -1708), (5180, -6020,
    6085)), 4, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0154 : BasePool := (.node gPool8p82_pool82_part_0152
    gPool8p82_pool82_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0155 : BasePool := (.node gPool8p82_pool82_part_0151
    gPool8p82_pool82_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0156 : BasePool := (.node gPool8p82_pool82_part_0148
    gPool8p82_pool82_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0157 : BasePool := (.node gPool8p82_pool82_part_0141
    gPool8p82_pool82_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0158 : BasePool := (.leaf ⟨((-2605, -4280, -8660), (1240,
    8747, -4696), (9580, -2296, -1747)), 4, 6, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0159 : BasePool := (.leaf ⟨((-365, -9320, -3620), (-6280,
    -2605, 7340), (-7780, 2540, -5755)), 1, 0, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0160 : BasePool := (.node gPool8p82_pool82_part_0158
    gPool8p82_pool82_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0161 : BasePool := (.leaf ⟨((395, 9176, 3968), (-8680,
    2285, -4420), (-4960, -3268, 8051)), 1, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0162 : BasePool := (.leaf ⟨((-1715, -9056, 3892), (-4480,
    4235, 7880), (-8780, -392, -4781)), 1, 5, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0163 : BasePool := (.node gPool8p82_pool82_part_0161
    gPool8p82_pool82_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0164 : BasePool := (.node gPool8p82_pool82_part_0160
    gPool8p82_pool82_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0165 : BasePool := (.leaf ⟨((3595, -9296,
    -872), (-7120, -2125, -6700), (6040, 3028, -7379)), 1, 6, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0166 : BasePool := (.leaf ⟨((4205, -4984,
    -7588), (-8120, 1675, -5600), (4060, 8512, -3341)), 1, 6, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0167 : BasePool := (.node gPool8p82_pool82_part_0165
    gPool8p82_pool82_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0168 : BasePool := (.leaf ⟨((3245,
    280, -9460), (-9400, -1067, -3256), (-1100, 9944, -83)), 3, 5, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0169 : BasePool := (.leaf ⟨((-245, 200,
    10000), (4280, 9043, -76), (-9040, 4276, -307)), 3, 5, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0170 : BasePool := (.node gPool8p82_pool82_part_0168
    gPool8p82_pool82_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0171 : BasePool := (.node gPool8p82_pool82_part_0167
    gPool8p82_pool82_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0172 : BasePool := (.node gPool8p82_pool82_part_0164
    gPool8p82_pool82_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0173 : BasePool := (.leaf ⟨((5645, 5020, 6560), (-6940,
    -1427, 7064), (4480, -8536, 2677)), 3, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0174 : BasePool := (.leaf ⟨((365, -356, 9992), (3620,
    9325,
    200), (-9320, 3608, 469)), 3, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0175 : BasePool := (.node gPool8p82_pool82_part_0173
    gPool8p82_pool82_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0176 : BasePool := (.leaf ⟨((5755, 4700, 6700), (1420,
    7493,
    -6476), (-8060, 4676, 3643)), 3, 5, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0177 : BasePool := (.leaf ⟨((8005, 2660, 5380), (1100,
    -9467, 3044), (5900, -1844, -7867)), 3, 5, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0178 : BasePool := (.node gPool8p82_pool82_part_0176
    gPool8p82_pool82_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0179 : BasePool := (.node gPool8p82_pool82_part_0175
    gPool8p82_pool82_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0180 : BasePool := (.leaf ⟨((-9595, 2380, 1540), (1540,
    -187, 9884), (2380, 9716, -187)), 4, 5, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0181 : BasePool := (.leaf ⟨((-1925, -9244, 3308), (8620,
    -3205, -3940), (4700, 2092, 8581)), 4, 5, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0182 : BasePool := (.node gPool8p82_pool82_part_0180
    gPool8p82_pool82_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0183 : BasePool := (.leaf ⟨((3255, -6030, 7290), (9450,
    2439, -2202), (-450, 7602, 6489)), 0, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0184 : BasePool := (.leaf ⟨((5895, -8082, 174), (7830,
    5655,
    -2610), (2010, 1674, 9657)), 0, 5, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0185 : BasePool := (.node gPool8p82_pool82_part_0183
    gPool8p82_pool82_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0186 : BasePool := (.node gPool8p82_pool82_part_0182
    gPool8p82_pool82_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0187 : BasePool := (.node gPool8p82_pool82_part_0179
    gPool8p82_pool82_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0188 : BasePool := (.node gPool8p82_pool82_part_0172
    gPool8p82_pool82_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0189 : BasePool := (.node gPool8p82_pool82_part_0157
    gPool8p82_pool82_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0190 : BasePool := (.leaf ⟨((7977, -5886, -1350), (-5130,
    -7785, 3630),
    (-3186, -2202, -9225)), 0, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0191 : BasePool := (.leaf ⟨((5299, 2740, 8032), (332,
    9395,
    -3424), (-8480,
    2080, 4885)), 1, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0192 : BasePool := (.node gPool8p82_pool82_part_0190
    gPool8p82_pool82_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0193 : BasePool := (.leaf ⟨((4651, 8680, 1768), (568,
    -2285,
    9724), (8840,
    -4420, -1555)), 1, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0194 : BasePool := (.leaf ⟨((9541, -2588, 1540), (2900,
    9275, -2380), (-812, 2716,
    9595)), 1, 4, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0195 : BasePool := (.node gPool8p82_pool82_part_0193
    gPool8p82_pool82_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0196 : BasePool := (.node gPool8p82_pool82_part_0192
    gPool8p82_pool82_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0197 : BasePool := (.leaf ⟨((-4973, -7736, 3940), (-8264,
    2827, -4880),
    (2660, -5680, -7795)), 1, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0198 : BasePool := (.leaf ⟨((3475, 9316, -1112), (-9380,
    3475, -200), (200,
    1112, 9941)), 1, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0199 : BasePool := (.node gPool8p82_pool82_part_0197
    gPool8p82_pool82_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0200 : BasePool := (.leaf ⟨((-3373, -7960, -5036),
    (-9320,
    3595, 560),
    (1364, 4880, -8627)), 2, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0201 : BasePool := (.leaf ⟨((-685, -1420, 9880), (332,
    -9901, -1400), (9976,
    232, 725)), 2, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0202 : BasePool := (.node gPool8p82_pool82_part_0200
    gPool8p82_pool82_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0203 : BasePool := (.node gPool8p82_pool82_part_0199
    gPool8p82_pool82_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0204 : BasePool := (.node gPool8p82_pool82_part_0196
    gPool8p82_pool82_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0205 : BasePool := (.leaf ⟨((-3341, 7588, 5600), (4060,
    -4205,
    8120), (8512, 4984, -1675)), 2, 4, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0206 : BasePool := (.leaf ⟨((-4987, 7300, -4684), (-8180,
    -5755,
    -260), (-2884, 3700, 8837)), 3, 3, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0207 : BasePool := (.node gPool8p82_pool82_part_0205
    gPool8p82_pool82_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0208 : BasePool := (.leaf ⟨((5299, -8032, 2740), (-8480,
    -4885, 2080), (-332, -3424, -9395)), 3, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0209 : BasePool := (.leaf ⟨((-4165, 8908, 1844), (-9020,
    -3781, -2108), (-1180, -2540, 9605)), 3, 5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0210 : BasePool := (.node gPool8p82_pool82_part_0208
    gPool8p82_pool82_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0211 : BasePool := (.node gPool8p82_pool82_part_0207
    gPool8p82_pool82_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0212 : BasePool := (.leaf ⟨((-855, -1770,
    9810), (5982, 7785, 1926), (-7974, 6030, 393)), 0, 2, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0213 : BasePool := (.leaf ⟨((4311, 1530, -8898),
    (-5310, -7545, -3870), (-7302, 6390, -2439)), 0, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0214 : BasePool := (.node gPool8p82_pool82_part_0212
    gPool8p82_pool82_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0215 : BasePool := (.leaf ⟨((4089, -2430,
    8802), (-7830, -5895, 2010), (4698, -7710, -4311)), 0, 2, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0216 : BasePool := (.leaf ⟨((205, -7280,
    -6860), (8624, 3605, -3568), (5068, -5840, 6349)), 1, 2, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0217 : BasePool := (.node gPool8p82_pool82_part_0215
    gPool8p82_pool82_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0218 : BasePool := (.node gPool8p82_pool82_part_0214
    gPool8p82_pool82_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0219 : BasePool := (.node gPool8p82_pool82_part_0211
    gPool8p82_pool82_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0220 : BasePool := (.node gPool8p82_pool82_part_0204
    gPool8p82_pool82_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0221 : BasePool := (.leaf ⟨((-6853, 7220, 1004), (2020,
    3205, -9260), (-7004, -6140, -3653)), 1, 3, 4,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0222 : BasePool := (.leaf ⟨((-7157, 6800, 1624), (-1520,
    755, -9860), (-6824, -7300, 493)), 3, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0223 : BasePool := (.node gPool8p82_pool82_part_0221
    gPool8p82_pool82_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0224 : BasePool := (.leaf ⟨((-9205, 2776, 2768), (-1880,
    -9325, 3100), (3440, 2332, 9101)), 3, 5, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0225 : BasePool := (.leaf ⟨((493, -9860, 1624), (-6460,
    -1555, -7480), (7624, -680, -6443)), 1, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0226 : BasePool := (.node gPool8p82_pool82_part_0224
    gPool8p82_pool82_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0227 : BasePool := (.node gPool8p82_pool82_part_0223
    gPool8p82_pool82_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0228 : BasePool := (.leaf ⟨((9901, 1400, -332), (-232,
    -725,
    -9976), (-1420, 9880, -685)), 3, 2, 6,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0229 : BasePool := (.leaf ⟨((-245, 4280, 9040), (9544,
    -2605, 1492), (2992, 8660, -4019)), 3, 2, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0230 : BasePool := (.node gPool8p82_pool82_part_0228
    gPool8p82_pool82_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0231 : BasePool := (.leaf ⟨((-3595, -4880, -7960), (9104,
    -3725, -1828), (-2072, -7900, 5779)), 3, 2, 21,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0232 : BasePool := (.leaf ⟨((1613, -8620, -4816), (6740,
    -2605, 6920), (-7216, -4360, 5387)), 1, 2, 21,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0233 : BasePool := (.node gPool8p82_pool82_part_0231
    gPool8p82_pool82_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0234 : BasePool := (.node gPool8p82_pool82_part_0230
    gPool8p82_pool82_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0235 : BasePool := (.node gPool8p82_pool82_part_0227
    gPool8p82_pool82_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0236 : BasePool := (.leaf ⟨((-1267, -8540, -5056),
    (-4060,
    -4205, 8120), (-9056,
    3080, -2933)), 3, 2, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0237 : BasePool := (.leaf ⟨((-1805, -7472, -6404), (3440,
    5621, -7528), (9220,
    -3560, 1555)), 1, 6, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0238 : BasePool := (.node gPool8p82_pool82_part_0236
    gPool8p82_pool82_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0239 : BasePool := (.leaf ⟨((-1715, -2320, 9580), (-4336,
    -8555, -2848),
    (8852, -4640, 461)), 3, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0240 : BasePool := (.leaf ⟨((-2605, -9320, 2540), (-6280,
    -365, -7780), (7340,
    -3620, -5755)), 3, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0241 : BasePool := (.node gPool8p82_pool82_part_0239
    gPool8p82_pool82_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0242 : BasePool := (.node gPool8p82_pool82_part_0238
    gPool8p82_pool82_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0243 : BasePool := (.leaf ⟨((3115, -6520, -6920), (7880,
    5845,
    -1960), (5320, -4840, 6955)), 3, 0, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0244 : BasePool := (.leaf ⟨((7305, 2430, -6390), (-4122,
    -5895,
    -6954), (-5454, 7710, -3303)), 0, 3, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0245 : BasePool := (.node gPool8p82_pool82_part_0243
    gPool8p82_pool82_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0246 : BasePool := (.leaf ⟨((-9225, -2202, -3186),
    (-3630,
    7785, 5130), (1350, 5886, -7977)), 0, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0247 : BasePool := (.leaf ⟨((3255, -8946, 3078), (-7290,
    -297,
    6846), (-6030, -4470, -6615)), 0, 6, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0248 : BasePool := (.node gPool8p82_pool82_part_0246
    gPool8p82_pool82_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0249 : BasePool := (.node gPool8p82_pool82_part_0245
    gPool8p82_pool82_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0250 : BasePool := (.node gPool8p82_pool82_part_0242
    gPool8p82_pool82_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0251 : BasePool := (.node gPool8p82_pool82_part_0235
    gPool8p82_pool82_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0252 : BasePool := (.node gPool8p82_pool82_part_0220
    gPool8p82_pool82_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0253 : BasePool := (.node gPool8p82_pool82_part_0189
    gPool8p82_pool82_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0254 : BasePool := (.node gPool8p82_pool82_part_0126
    gPool8p82_pool82_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0255 : BasePool := (.leaf ⟨((-6005, 4960, 6280), (8000,
    3917, 4556), (-200, 7756, -6317)), 1, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0256 : BasePool := (.leaf ⟨((1547, 9880, -304), (-9880,
    1555, 260), (304, 260, 9997)), 3, 2, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0257 : BasePool := (.node gPool8p82_pool82_part_0255
    gPool8p82_pool82_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0258 : BasePool := (.leaf ⟨((2165, -9632, 1624), (4480,
    -499, -8932), (8680, 2660, 4205)), 4, 5, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0259 : BasePool := (.leaf ⟨((-5125, 7900, 3380), (8380,
    3725, 4000), (1900, 4880, -8525)), 3, 0, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0260 : BasePool := (.node gPool8p82_pool82_part_0258
    gPool8p82_pool82_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0261 : BasePool := (.node gPool8p82_pool82_part_0257
    gPool8p82_pool82_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0262 : BasePool := (.leaf ⟨((9515, 3080, -280), (1624,
    -4205, 8932), (2632, -8540, -4499)), 1, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0263 : BasePool := (.leaf ⟨((5075, -2900, -8120), (-620,
    9275, -3700), (8600, 2380, 4525)), 4, 0, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0264 : BasePool := (.node gPool8p82_pool82_part_0262
    gPool8p82_pool82_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0265 : BasePool := (.leaf ⟨((-7685, -4756, 4292), (5020,
    -8635, -580), (3980, 1708, 9019)), 4, 5, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0266 : BasePool := (.leaf ⟨((1595, 5452, -8236), (-7540,
    6061, 2552), (6380, 5800, 5075)), 3, 6, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0267 : BasePool := (.node gPool8p82_pool82_part_0265
    gPool8p82_pool82_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0268 : BasePool := (.node gPool8p82_pool82_part_0264
    gPool8p82_pool82_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0269 : BasePool := (.node gPool8p82_pool82_part_0261
    gPool8p82_pool82_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0270 : BasePool := (.leaf ⟨((6989, -3248, 6380), (-4640,
    -8845, 580), (5452, -3364, -7685)), 3, 1,
    21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0271 : BasePool := (.leaf ⟨((725, -8120, -5800), (9800,
    1675, -1120), (1880, -5600, 8075)), 3, 0, 4,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0272 : BasePool := (.node gPool8p82_pool82_part_0270
    gPool8p82_pool82_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0273 : BasePool := (.leaf ⟨((7315, -6820, 280), (2020,
    2555,
    9460), (-6520, -6860, 3245)), 3, 0, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0274 : BasePool := (.leaf ⟨((3445, 7160, -6080), (4360,
    -6955, -5720), (-8320, -680, -5515)), 3, 0, 21,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0275 : BasePool := (.node gPool8p82_pool82_part_0273
    gPool8p82_pool82_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0276 : BasePool := (.node gPool8p82_pool82_part_0272
    gPool8p82_pool82_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0277 : BasePool := (.leaf ⟨((-2313, -9450, -2334), (5166,
    -3225, 7938), (-8250, 630, 5625)),
    0, 2, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0278 : BasePool := (.leaf ⟨((7977, 1350, 5886), (3186,
    -9225, -2202), (5130, 3630, -7785)), 0, 2,
    10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0279 : BasePool := (.node gPool8p82_pool82_part_0277
    gPool8p82_pool82_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0280 : BasePool := (.leaf ⟨((-1929, -7830, -5922),
    (-9810,
    1305, 1470), (-378, 6090, -7929)), 0,
    2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0281 : BasePool := (.leaf ⟨((231, 7542, 6570), (-5742,
    5481,
    -6090), (-8190, -3630, 4455)), 0, 4, 4,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0282 : BasePool := (.node gPool8p82_pool82_part_0280
    gPool8p82_pool82_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0283 : BasePool := (.node gPool8p82_pool82_part_0279
    gPool8p82_pool82_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0284 : BasePool := (.node gPool8p82_pool82_part_0276
    gPool8p82_pool82_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0285 : BasePool := (.node gPool8p82_pool82_part_0269
    gPool8p82_pool82_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0286 : BasePool := (.leaf ⟨((2745, 9306, 2442), (-8910,
    3417, -3006),
    (-3630, -1350, 9225)), 0, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0287 : BasePool := (.leaf ⟨((-855, -7974, 5982), (9810,
    393,
    1926), (-1770,
    6030, 7785)), 0, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0288 : BasePool := (.node gPool8p82_pool82_part_0286
    gPool8p82_pool82_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0289 : BasePool := (.leaf ⟨((5655, -1278, 8154), (-7830,
    2295, 5790),
    (-2610, -9654, 297)), 0, 6, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0290 : BasePool := (.leaf ⟨((1925, -9380, 2900), (-4700,
    -3475, -8120),
    (8620, 200, -5075)), 3, 0, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0291 : BasePool := (.node gPool8p82_pool82_part_0289
    gPool8p82_pool82_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0292 : BasePool := (.node gPool8p82_pool82_part_0288
    gPool8p82_pool82_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0293 : BasePool := (.leaf ⟨((1065, -7470, 6570), (-4122,
    -6345, -6546), (9054, -2010, -3753)), 0, 2, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0294 : BasePool := (.leaf ⟨((1065, 7470, -6570), (4122,
    -6345, -6546), (-9054, -2010, -3753)), 0, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0295 : BasePool := (.node gPool8p82_pool82_part_0293
    gPool8p82_pool82_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0296 : BasePool := (.leaf ⟨((-4311, -8802, 2010),
    (-4698, 4089, 7830), (-7710, 2430, -5895)), 0, 4, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0297 : BasePool := (.leaf ⟨((-2165, 4480, -8680),
    (-9632, 499, 2660), (1624, 8932, 4205)), 2, 1, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0298 : BasePool := (.node gPool8p82_pool82_part_0296
    gPool8p82_pool82_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0299 : BasePool := (.node gPool8p82_pool82_part_0295
    gPool8p82_pool82_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0300 : BasePool := (.node gPool8p82_pool82_part_0292
    gPool8p82_pool82_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0301 : BasePool := (.leaf ⟨((8459,
    -3088, 4360), (-3440, -9395, 20), (4088, -1516, -9005)), 2, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0302 : BasePool := (.leaf ⟨((2245, 8260,
    5180), (-5908, 5381, -6020), (-7756, -1708, 6085)), 2, 1, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0303 : BasePool := (.node gPool8p82_pool82_part_0301
    gPool8p82_pool82_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0304 : BasePool := (.leaf ⟨((1165,
    -9380, -3280), (9892, 781, 1280), (-944, -3392, 9365)), 2, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0305 : BasePool := (.leaf ⟨((8813, -2716,
    3880), (2716, 9613, 560), (-3880, 560, 9205)), 2, 1, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0306 : BasePool := (.node gPool8p82_pool82_part_0304
    gPool8p82_pool82_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0307 : BasePool := (.node gPool8p82_pool82_part_0303
    gPool8p82_pool82_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0308 : BasePool := (.leaf ⟨((-7669,
    -5992, 2320), (-6040, 7955, 580), (-2192, -956, -9715)), 2, 1, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0309 : BasePool := (.leaf ⟨((-2797, 9404,
    1960), (-6404, -3347, 6920), (7160, 680, 6955)), 2, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0310 : BasePool := (.node gPool8p82_pool82_part_0308
    gPool8p82_pool82_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0311 : BasePool := (.leaf ⟨((77, -5680,
    8236), (-5680, -6805, -4640), (8236, -4640, -3277)), 2, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0312 : BasePool := (.leaf ⟨((-8635, 4220,
    -2780), (-3476, -965, 9332), (3668, 9020, 2299)), 2, 2, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0313 : BasePool := (.node gPool8p82_pool82_part_0311
    gPool8p82_pool82_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0314 : BasePool := (.node gPool8p82_pool82_part_0310
    gPool8p82_pool82_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0315 : BasePool := (.node gPool8p82_pool82_part_0307
    gPool8p82_pool82_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0316 : BasePool := (.node gPool8p82_pool82_part_0300
    gPool8p82_pool82_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0317 : BasePool := (.node gPool8p82_pool82_part_0285
    gPool8p82_pool82_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0318 : BasePool := (.leaf ⟨((3563, 6800, -6416), (9040,
    -755, 4220), (2384, -7300, -6413)), 2, 2,
    11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0319 : BasePool := (.leaf ⟨((-763, 7220, -6884), (-9860,
    -1595, -580), (-1516, 6740, 7237)), 2, 2, 14,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0320 : BasePool := (.node gPool8p82_pool82_part_0318
    gPool8p82_pool82_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0321 : BasePool := (.leaf ⟨((-7181, 6460, -2608), (-2108,
    1555, 9656), (6640, 7480, 245)), 2, 2, 16,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0322 : BasePool := (.leaf ⟨((-1925, 8620, 4700), (5764,
    -2885, 7652), (7948, 4180, -4411)), 2, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0323 : BasePool := (.node gPool8p82_pool82_part_0321
    gPool8p82_pool82_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0324 : BasePool := (.node gPool8p82_pool82_part_0320
    gPool8p82_pool82_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0325 : BasePool := (.leaf ⟨((-5243, 7780, 3476), (-3700,
    -5755, 7300), (7676, 2540, 5893)), 2, 2,
    20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0326 : BasePool := (.leaf ⟨((6317, 200, 7756), (-6280,
    6005,
    4960), (-4556, -8000, 3917)), 2, 2, 22,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0327 : BasePool := (.node gPool8p82_pool82_part_0325
    gPool8p82_pool82_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0328 : BasePool := (.leaf ⟨((-1331, -5120, 8492), (-8992,
    4235, 1144), (-4180, -7480, -5165)), 2, 2,
    24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0329 : BasePool := (.leaf ⟨((9349, -3500, 668), (3268,
    7675,
    -5524), (1420, 5380, 8315)), 2, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0330 : BasePool := (.node gPool8p82_pool82_part_0328
    gPool8p82_pool82_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0331 : BasePool := (.node gPool8p82_pool82_part_0327
    gPool8p82_pool82_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0332 : BasePool := (.node gPool8p82_pool82_part_0324
    gPool8p82_pool82_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0333 : BasePool := (.leaf ⟨((-3115, 6920, 6520), (-9496,
    -2605, -1772), (472, -6740, 7379)),
    2, 3, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0334 : BasePool := (.leaf ⟨((-499, -4480, 8932), (9632,
    2165, 1624), (-2660, 8680, 4205)), 2, 3,
    11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0335 : BasePool := (.node gPool8p82_pool82_part_0333
    gPool8p82_pool82_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0336 : BasePool := (.leaf ⟨((-4915, -8620, -1280), (8236,
    -5075, 2552), (-2848, 200, 9589)), 2,
    3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0337 : BasePool := (.leaf ⟨((9659, -1660, -2012), (2188,
    955, 9716), (-1420, -9820, 1285)), 2, 3, 11,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0338 : BasePool := (.node gPool8p82_pool82_part_0336
    gPool8p82_pool82_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0339 : BasePool := (.node gPool8p82_pool82_part_0335
    gPool8p82_pool82_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0340 : BasePool := (.leaf ⟨((7379, -6700, -872), (3028,
    2125, 9296), (-6040, -7120, 3595)),
    2, 3, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0341 : BasePool := (.leaf ⟨((-2261, 7480, 6248), (-6248,
    -6035, 4964), (7480, -2780, 6035)), 2, 3,
    16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0342 : BasePool := (.node gPool8p82_pool82_part_0340
    gPool8p82_pool82_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0343 : BasePool := (.leaf ⟨((-4843, 1760, -8576), (4640,
    -7795, -4220), (-7424, -6020, 2957)),
    2, 3, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0344 : BasePool := (.leaf ⟨((5701, -6860, 4532), (5468,
    -955, -8324), (6140, 7220, 3205)), 2, 3,
    19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0345 : BasePool := (.node gPool8p82_pool82_part_0343
    gPool8p82_pool82_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0346 : BasePool := (.node gPool8p82_pool82_part_0342
    gPool8p82_pool82_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0347 : BasePool := (.node gPool8p82_pool82_part_0339
    gPool8p82_pool82_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0348 : BasePool := (.node gPool8p82_pool82_part_0332
    gPool8p82_pool82_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0349 : BasePool := (.leaf ⟨((1723, 9460, -2764), (1340,
    2555, 9580),
    (9764, -2020, -827)), 2, 3, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0350 : BasePool := (.leaf ⟨((493, -9860, -1624), (-6460,
    -1555, 7480),
    (-7624, 680, -6443)), 2, 3, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0351 : BasePool := (.node gPool8p82_pool82_part_0349
    gPool8p82_pool82_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0352 : BasePool := (.leaf ⟨((563, 9716, 2320), (8716,
    -1613,
    4640),
    (4880, 1760, -8555)), 2, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0353 : BasePool := (.leaf ⟨((1421, 7472, -6500), (2320,
    -6635, -7120), (-9628,
    -496, -2675)), 2, 4, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0354 : BasePool := (.node gPool8p82_pool82_part_0352
    gPool8p82_pool82_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0355 : BasePool := (.node gPool8p82_pool82_part_0351
    gPool8p82_pool82_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0356 : BasePool := (.leaf ⟨((2171, -2428, 9460), (-1940,
    -9605,
    -2020), (9572, -1396, -2555)), 2, 4, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0357 : BasePool := (.leaf ⟨((-8525, 4000, 3380), (-1408,
    4469,
    -8840), (-5044, -8008, -3245)), 2, 4, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0358 : BasePool := (.node gPool8p82_pool82_part_0356
    gPool8p82_pool82_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0359 : BasePool := (.leaf ⟨((-5845, -40, -8120), (-4088,
    8659, 2900), (7016, 5012, -5075)), 2, 4, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0360 : BasePool := (.leaf ⟨((1669, 3508, -9220), (7900,
    5125,
    3380), (5908, -7844, -1915)), 2, 4, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0361 : BasePool := (.node gPool8p82_pool82_part_0359
    gPool8p82_pool82_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0362 : BasePool := (.node gPool8p82_pool82_part_0358
    gPool8p82_pool82_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0363 : BasePool := (.node gPool8p82_pool82_part_0355
    gPool8p82_pool82_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0364 : BasePool := (.leaf ⟨((-7795, 4220,
    -4640), (6020, 2957, -7424), (-1760, -8576, -4843)), 2, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0365 : BasePool := (.leaf ⟨((5555, -3520,
    7540), (8320, 2197, -5104), (140, 9104, 4147)), 2, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0366 : BasePool := (.node gPool8p82_pool82_part_0364
    gPool8p82_pool82_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0367 : BasePool := (.leaf ⟨((4235, 9056,
    -392), (4480, -1715, 8780), (7880, -3892, -4781)), 2, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0368 : BasePool := (.leaf ⟨((-1165, -8284, 5488),
    (9820, -1805, -640), (1520, 5312, 8341)), 2, 5, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0369 : BasePool := (.node gPool8p82_pool82_part_0367
    gPool8p82_pool82_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0370 : BasePool := (.node gPool8p82_pool82_part_0366
    gPool8p82_pool82_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0371 : BasePool := (.leaf ⟨((-1555,
    -7480, 6460), (-680, -6443, -7624), (9860, -1624, 493)), 2, 5, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0372 : BasePool := (.leaf ⟨((1555, 8644,
    -4792), (-8380, 3725, 4000), (5240, 3392, 7819)), 2, 6, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0373 : BasePool := (.node gPool8p82_pool82_part_0371
    gPool8p82_pool82_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0374 : BasePool := (.leaf ⟨((2165, 9632,
    1624), (-4480, -499, 8932), (8680, -2660, 4205)), 2, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0375 : BasePool := (.leaf ⟨((-8555, 4960, 1520),
    (4640, 8627, -2036), (-2320, -1036, -9677)), 2, 6, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0376 : BasePool := (.node gPool8p82_pool82_part_0374
    gPool8p82_pool82_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0377 : BasePool := (.node gPool8p82_pool82_part_0373
    gPool8p82_pool82_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0378 : BasePool := (.node gPool8p82_pool82_part_0370
    gPool8p82_pool82_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0379 : BasePool := (.node gPool8p82_pool82_part_0363
    gPool8p82_pool82_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0380 : BasePool := (.node gPool8p82_pool82_part_0348
    gPool8p82_pool82_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0381 : BasePool := (.node gPool8p82_pool82_part_0317
    gPool8p82_pool82_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0382 : BasePool := (.leaf ⟨((-1555, 9860, -680), (-6460,
    -493, 7624), (7480, 1624, 6443)), 2, 6,
    14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0383 : BasePool := (.leaf ⟨((2885, 5732, -7676), (-8620,
    5051, 532), (4180, 6460, 6395)), 2, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0384 : BasePool := (.node gPool8p82_pool82_part_0382
    gPool8p82_pool82_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0385 : BasePool := (.leaf ⟨((-2605, -9496, -1772), (6920,
    -3115, 6520), (-6740, 472, 7379)), 2, 6, 15,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0386 : BasePool := (.leaf ⟨((2165, 8792, -4256), (-8680,
    3731, 3292), (4480, 2980, 8435)), 2, 6, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0387 : BasePool := (.node gPool8p82_pool82_part_0385
    gPool8p82_pool82_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0388 : BasePool := (.node gPool8p82_pool82_part_0384
    gPool8p82_pool82_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0389 : BasePool := (.leaf ⟨((-5075, 7192, -4756), (200,
    -5419, -8408), (-8620, -4360, 2605)), 2, 6,
    19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0390 : BasePool := (.leaf ⟨((1555, -4040, 9020), (-3560,
    -8747, -3304), (9220, -2696, -2797)), 2, 6, 21,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0391 : BasePool := (.node gPool8p82_pool82_part_0389
    gPool8p82_pool82_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0392 : BasePool := (.leaf ⟨((6395, 7220, -2660), (-6460,
    6917, 3244), (4180, -356, 9083)), 2, 6, 22,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0393 : BasePool := (.leaf ⟨((-1555, -1768, 9724), (8840,
    -4651, 568), (4420, 8680, 2285)), 2, 6, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0394 : BasePool := (.node gPool8p82_pool82_part_0392
    gPool8p82_pool82_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0395 : BasePool := (.node gPool8p82_pool82_part_0391
    gPool8p82_pool82_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0396 : BasePool := (.node gPool8p82_pool82_part_0388
    gPool8p82_pool82_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0397 : BasePool := (.leaf ⟨((7979, -1928, 5720), (5800,
    5075, -6380), (-1672, 8404, 5165)),
    3, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0398 : BasePool := (.leaf ⟨((-9275, 2900, 2380), (3332,
    3451, 8780), (1724, 8932, -4165)), 3, 1, 8,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0399 : BasePool := (.node gPool8p82_pool82_part_0397
    gPool8p82_pool82_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0400 : BasePool := (.leaf ⟨((-2699, -8032, 5320), (3520,
    -5965, -7220), (8968, -76, 4435)), 3, 1, 8,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0401 : BasePool := (.leaf ⟨((-5909, 1088, -8000), (8000,
    2125, -5620), (1088, -9716, -2125)), 3, 1, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0402 : BasePool := (.node gPool8p82_pool82_part_0400
    gPool8p82_pool82_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0403 : BasePool := (.node gPool8p82_pool82_part_0399
    gPool8p82_pool82_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0404 : BasePool := (.leaf ⟨((8939, -4448, -640), (-4000,
    -8525, 3380), (-2048, -2764, -9395)), 3,
    1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0405 : BasePool := (.leaf ⟨((-7379, 5228, -4280), (620,
    6835, 7280), (6728, 5104, -5365)), 3, 1, 16,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0406 : BasePool := (.node gPool8p82_pool82_part_0404
    gPool8p82_pool82_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0407 : BasePool := (.leaf ⟨((5555, 7540, -3520), (7948,
    -6061, -440), (-2464, -2552, -9355)), 3, 1,
    18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0408 : BasePool := (.leaf ⟨((-1555, -4040, 9020), (9848,
    139, 1760), (-836, 9152, 3955)), 3, 1, 20,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0409 : BasePool := (.node gPool8p82_pool82_part_0407
    gPool8p82_pool82_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0410 : BasePool := (.node gPool8p82_pool82_part_0406
    gPool8p82_pool82_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0411 : BasePool := (.node gPool8p82_pool82_part_0403
    gPool8p82_pool82_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0412 : BasePool := (.node gPool8p82_pool82_part_0396
    gPool8p82_pool82_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0413 : BasePool := (.leaf ⟨((-7493, 4676, -4700), (6476,
    3643, -6700),
    (-1420, -8060, -5755)), 3, 1, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0414 : BasePool := (.leaf ⟨((9019, -4060, -1508), (2708,
    8005, -5356),
    (3380, 4420, 8315)), 3, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0415 : BasePool := (.node gPool8p82_pool82_part_0413
    gPool8p82_pool82_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0416 : BasePool := (.leaf ⟨((-8525, 5120, -1100), (-2624,
    -5995,
    -7568), (-4532, -6160, 6451)), 3, 3, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0417 : BasePool := (.leaf ⟨((-5491, 5188, 6560), (8260,
    4595,
    3280), (-1312, 7216, -6805)), 3, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0418 : BasePool := (.node gPool8p82_pool82_part_0416
    gPool8p82_pool82_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0419 : BasePool := (.node gPool8p82_pool82_part_0415
    gPool8p82_pool82_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0420 : BasePool := (.leaf ⟨((-6349, 7732, 80),
    (-7220, -5965, 3520), (2768, 2176, 9365)), 3, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0421 : BasePool := (.leaf ⟨((-5645, 6560, 5020),
    (-5408, -7531, 3760), (6244, -592, 7795)), 3, 4, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0422 : BasePool := (.node gPool8p82_pool82_part_0420
    gPool8p82_pool82_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0423 : BasePool := (.leaf ⟨((-2933, 1544,
    -9440), (9544, 1133, -2780), (640, -9820, -1805)), 3, 4, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0424 : BasePool := (.leaf ⟨((-7669, 5992,
    -2320), (6040, 7955, 580), (2192, -956, -9715)), 3, 4, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0425 : BasePool := (.node gPool8p82_pool82_part_0423
    gPool8p82_pool82_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0426 : BasePool := (.node gPool8p82_pool82_part_0422
    gPool8p82_pool82_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0427 : BasePool := (.node gPool8p82_pool82_part_0419
    gPool8p82_pool82_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0428 : BasePool := (.leaf ⟨((-2797, -9404, -1960), (6404,
    -3347, 6920), (-7160, 680, 6955)), 3, 4, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0429 : BasePool := (.leaf ⟨((-1805, -5884, 7888), (5380,
    6125, 5800), (-8240, 5288, 2059)), 3, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0430 : BasePool := (.node gPool8p82_pool82_part_0428
    gPool8p82_pool82_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0431 : BasePool := (.leaf ⟨((-3725, 4304, -8228), (-4880,
    6635, 5680), (7900, 6128, -371)), 3, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0432 : BasePool := (.leaf ⟨((-1555, -2108, 9656), (6460,
    7181, 2608), (-7480, 6640, 245)), 3, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0433 : BasePool := (.node gPool8p82_pool82_part_0431
    gPool8p82_pool82_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0434 : BasePool := (.node gPool8p82_pool82_part_0430
    gPool8p82_pool82_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0435 : BasePool := (.leaf ⟨((-4085, -8536, -3248),
    (-5720,
    5165, -6380), (7120, -748, -6989)), 3, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0436 : BasePool := (.leaf ⟨((-325, 484, -9988), (-6380,
    7685, 580), (7700, 6388, 59)), 3, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0437 : BasePool := (.node gPool8p82_pool82_part_0435
    gPool8p82_pool82_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0438 : BasePool := (.leaf ⟨((-9205, 1624, -3568), (3880,
    5075, -7700), (560, -8468, -5299)), 3, 5, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0439 : BasePool := (.leaf ⟨((1925, 8932, 4076), (2900,
    3451,
    -8932), (-9380, 2900, -1925)), 3, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0440 : BasePool := (.node gPool8p82_pool82_part_0438
    gPool8p82_pool82_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0441 : BasePool := (.node gPool8p82_pool82_part_0437
    gPool8p82_pool82_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0442 : BasePool := (.node gPool8p82_pool82_part_0434
    gPool8p82_pool82_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0443 : BasePool := (.node gPool8p82_pool82_part_0427
    gPool8p82_pool82_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0444 : BasePool := (.node gPool8p82_pool82_part_0412
    gPool8p82_pool82_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0445 : BasePool := (.leaf ⟨((8635, -2548, -4364), (-4220,
    -8389, -3452), (-2780,
    4820, -8315)), 3, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0446 : BasePool := (.leaf ⟨((-4085, 728, -9104), (-5720,
    7571, 3172), (7120, 6500,
    -2675)), 3, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0447 : BasePool := (.node gPool8p82_pool82_part_0445
    gPool8p82_pool82_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0448 : BasePool := (.leaf ⟨((-755, 4484, -8912), (-4220,
    7955, 4360), (9040, 4088,
    1291)), 3, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0449 : BasePool := (.leaf ⟨((-4795, -7340, 4820), (-6940,
    -197, -7204), (5380, -6796,
    -4997)), 3, 6, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0450 : BasePool := (.node gPool8p82_pool82_part_0448
    gPool8p82_pool82_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0451 : BasePool := (.node gPool8p82_pool82_part_0447
    gPool8p82_pool82_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0452 : BasePool := (.leaf ⟨((-3115, -8312, 4616), (-9320,
    1709, -3212),
    (1880, -5300, -8275)), 3, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0453 : BasePool := (.leaf ⟨((965, 8788, -4684), (8380,
    -3259, -4388),
    (-5380, -3500, -7675)), 3, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0454 : BasePool := (.node gPool8p82_pool82_part_0452
    gPool8p82_pool82_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0455 : BasePool := (.leaf ⟨((7445, -6656, 608), (4480,
    5645,
    6940),
    (-4960, -4892, 7181)), 3, 6, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0456 : BasePool := (.leaf ⟨((-8435, 5372, 304), (-5380,
    -8429, -328), (80,
    -440, 9995)), 3, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0457 : BasePool := (.node gPool8p82_pool82_part_0455
    gPool8p82_pool82_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0458 : BasePool := (.node gPool8p82_pool82_part_0454
    gPool8p82_pool82_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0459 : BasePool := (.node gPool8p82_pool82_part_0451
    gPool8p82_pool82_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0460 : BasePool := (.leaf ⟨((-685, -7064, 7052), (5720,
    5515,
    6080), (-8180, 4448, 3661)), 3, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0461 : BasePool := (.leaf ⟨((6395, 7372, 2204), (-2660,
    -571, 9628),
    (7220, -6740, 1595)), 3, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0462 : BasePool := (.node gPool8p82_pool82_part_0460
    gPool8p82_pool82_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0463 : BasePool := (.leaf ⟨((-8635, 5044, 308), (-580,
    -1595, 9860),
    (5020, 8492, 1669)), 3, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0464 : BasePool := (.leaf ⟨((-5755, 7300, -3700), (4700,
    -755, -8800), (-6700,
    -6800, -2995)), 3, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0465 : BasePool := (.node gPool8p82_pool82_part_0463
    gPool8p82_pool82_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0466 : BasePool := (.node gPool8p82_pool82_part_0462
    gPool8p82_pool82_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0467 : BasePool := (.leaf ⟨((4805, -7780, 4060), (-2020,
    -5485,
    -8120), (8540, 3080, -4205)), 2, 0, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0468 : BasePool := (.leaf ⟨((6777, -1014, 7290), (2850,
    -8775,
    -3870), (6786, 4698, -5655)), 0, 1, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0469 : BasePool := (.node gPool8p82_pool82_part_0467
    gPool8p82_pool82_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0470 : BasePool := (.leaf ⟨((-1719, 9570, -2358), (-4710,
    1305, 8730), (8658, 2610, 4281)), 0, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0471 : BasePool := (.leaf ⟨((-1929, 7830, 5922), (9810,
    1305,
    1470), (378, 6090, -7929)), 0, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0472 : BasePool := (.node gPool8p82_pool82_part_0470
    gPool8p82_pool82_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0473 : BasePool := (.node gPool8p82_pool82_part_0469
    gPool8p82_pool82_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0474 : BasePool := (.node gPool8p82_pool82_part_0466
    gPool8p82_pool82_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0475 : BasePool := (.node gPool8p82_pool82_part_0459
    gPool8p82_pool82_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0476 : BasePool := (.leaf ⟨((3763, 4684,
    8000), (-8116, 5837, 400), (-4480, -6640, 5995)), 2, 1, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0477 : BasePool := (.leaf ⟨((-4613, -8780,
    1316), (6820, -2555, 6860), (-5684, 4060, 7163)), 2, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0478 : BasePool := (.node gPool8p82_pool82_part_0476
    gPool8p82_pool82_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0479 : BasePool := (.leaf ⟨((-9523,
    -2864, 1100), (-1936, 2827, -9400), (2380, -9160, -3245)), 3, 1, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0480 : BasePool := (.leaf ⟨((3443, 580,
    -9376), (-4540, 8845, -1120), (8224, 4640, 3307)), 3, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0481 : BasePool := (.node gPool8p82_pool82_part_0479
    gPool8p82_pool82_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0482 : BasePool := (.node gPool8p82_pool82_part_0478
    gPool8p82_pool82_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0483 : BasePool := (.leaf ⟨((-4915, 8620, 1280), (-8236,
    -5075, 2552), (2848, 200, 9589)), 3, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0484 : BasePool := (.leaf ⟨((-8845, 1828, 4304), (-4060,
    -7571, -5128), (2320, -6280, 7435)), 3, 5, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0485 : BasePool := (.node gPool8p82_pool82_part_0483
    gPool8p82_pool82_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0486 : BasePool := (.leaf ⟨((-7181, -6460, 2608), (2108,
    1555, 9656), (-6640, 7480, 245)), 3, 3, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0487 : BasePool := (.leaf ⟨((-5491, 8260, -1312), (-5188,
    -4595, -7216), (-6560, -3280, 6805)), 3, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0488 : BasePool := (.node gPool8p82_pool82_part_0486
    gPool8p82_pool82_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0489 : BasePool := (.node gPool8p82_pool82_part_0485
    gPool8p82_pool82_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0490 : BasePool := (.node gPool8p82_pool82_part_0482
    gPool8p82_pool82_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0491 : BasePool := (.leaf ⟨((-4281, -2610, 8658), (8730,
    1305, 4710), (-2358, 9570, 1719)), 0, 3,
    10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0492 : BasePool := (.leaf ⟨((9677, 2320, -1036), (-1520,
    8555, 4960), (2036, -4640, 8627)), 3, 3, 12,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0493 : BasePool := (.node gPool8p82_pool82_part_0491
    gPool8p82_pool82_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0494 : BasePool := (.leaf ⟨((2675, -7120, -6500), (8000,
    -2125, 5620), (-5380, -6700, 5125)), 2, 0,
    1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0495 : BasePool := (.leaf ⟨((2745, -3630, -8910), (-2442,
    -9225, 3006), (-9306, 1350, -3417)), 0, 3, 14,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0496 : BasePool := (.node gPool8p82_pool82_part_0494
    gPool8p82_pool82_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0497 : BasePool := (.node gPool8p82_pool82_part_0493
    gPool8p82_pool82_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0498 : BasePool := (.leaf ⟨((4883, -8644, 1240), (-956,
    883,
    9920), (-8680, -4960, -395)), 2,
    4, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0499 : BasePool := (.leaf ⟨((-7213, 1784, 6700), (4984,
    -5387, 6800), (4820, 8240, 2995)), 2, 4, 11,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0500 : BasePool := (.node gPool8p82_pool82_part_0498
    gPool8p82_pool82_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0501 : BasePool := (.leaf ⟨((1427, -7064, -6940), (-8536,
    2677, -4480), (5020, 6560, -5645)), 3, 1,
    17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0502 : BasePool := (.leaf ⟨((-5491, -2780, -7888), (7388,
    -6035, -3016), (-3920, -7480, 5365)), 3, 2,
    12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0503 : BasePool := (.node gPool8p82_pool82_part_0501
    gPool8p82_pool82_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0504 : BasePool := (.node gPool8p82_pool82_part_0500
    gPool8p82_pool82_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0505 : BasePool := (.node gPool8p82_pool82_part_0497
    gPool8p82_pool82_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0506 : BasePool := (.node gPool8p82_pool82_part_0490
    gPool8p82_pool82_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0507 : BasePool := (.node gPool8p82_pool82_part_0475
    gPool8p82_pool82_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0508 : BasePool := (.node gPool8p82_pool82_part_0444
    gPool8p82_pool82_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0509 : BasePool := (.node gPool8p82_pool82_part_0381
    gPool8p82_pool82_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p82_pool82_part_0510 : BasePool := (.node gPool8p82_pool82_part_0254
    gPool8p82_pool82_part_0509)

/-- Generated certificate root. -/
noncomputable def pool82 : BasePool := gPool8p82_pool82_part_0510

theorem pool82_ok : poolValid 23 29 dirs23 dirs29 pool82 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
