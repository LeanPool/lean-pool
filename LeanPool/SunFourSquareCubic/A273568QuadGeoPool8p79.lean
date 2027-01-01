/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p79 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool79` for the quad geo pool8p79 case. -/
noncomputable abbrev gPool8p79_pool79Part0000 : BasePool := (.leaf ⟨((-3451, 2900, 8932), (8932,
    -1925, 4076), (2900, 9380, -1925)), 2, 2, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0001 : BasePool := (.leaf ⟨((-4883, 8680, 956), (1240,
    -395,
    9920), (8644, 4960, -883)), 2, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0002 : BasePool := (.node gPool8p79_pool79Part0000
    gPool8p79_pool79Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0003 : BasePool := (.leaf ⟨((5933, 3080, 7444), (440,
    -9355,
    3520), (8044, -1760, -5683)), 2, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0004 : BasePool := (.leaf ⟨((-7403, -6560, -1504), (1760,
    -4045,
    8980), (-6496, 6380, 4147)), 2, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0005 : BasePool := (.node gPool8p79_pool79Part0003
    gPool8p79_pool79Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0006 : BasePool := (.node gPool8p79_pool79Part0002
    gPool8p79_pool79Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0007 : BasePool := (.leaf ⟨((-7379, -4280, 5228),
    (6728, -5365, 5104), (620, 7280, 6835)), 2, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0008 : BasePool := (.leaf ⟨((1133, 2780, 9544), (9820,
    -1805, -640), (1544, 9440, -2933)), 2, 2, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0009 : BasePool := (.node gPool8p79_pool79Part0007
    gPool8p79_pool79Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0010 : BasePool := (.leaf ⟨((-7669, -6040, -2192),
    (5992, -7955, 956), (-2320, -580, 9715)), 2, 2, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0011 : BasePool := (.leaf ⟨((-7685, -6380, -580), (484,
    325, -9988), (6388, -7700, 59)), 2, 2, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0012 : BasePool := (.node gPool8p79_pool79Part0010
    gPool8p79_pool79Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0013 : BasePool := (.node gPool8p79_pool79Part0009
    gPool8p79_pool79Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0014 : BasePool := (.node gPool8p79_pool79Part0006
    gPool8p79_pool79Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0015 : BasePool := (.leaf ⟨((-1613,
    -4640, -8716), (1760, 8555, -4880), (9716, -2320, -563)), 2, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0016 : BasePool := (.leaf ⟨((-43, -9160,
    4024), (9880, 595, 1460), (-1576, 3980, 9043)), 2, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0017 : BasePool := (.node gPool8p79_pool79Part0015
    gPool8p79_pool79Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0018 : BasePool := (.leaf ⟨((-2989, 8600,
    -4148), (-6248, 1525, 7664), (7220, 4880, 4915)), 2, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0019 : BasePool := (.leaf ⟨((4595, -8380, -2960),
    (-836, -3725, 9248), (-8848, -4000, -2411)), 2, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0020 : BasePool := (.node gPool8p79_pool79Part0018
    gPool8p79_pool79Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0021 : BasePool := (.node gPool8p79_pool79Part0017
    gPool8p79_pool79Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0022 : BasePool := (.leaf ⟨((-7571,
    -6500, 728), (-3172, 2675, -9104), (5720, -7120, -4085)), 2, 3, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0023 : BasePool := (.leaf ⟨((-1907, 9820,
    176), (-4700, -755, -8800), (-8624, -1760, 4757)), 2, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0024 : BasePool := (.node gPool8p79_pool79Part0022
    gPool8p79_pool79Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0025 : BasePool := (.leaf ⟨((3221, 80,
    9472), (-5072, -8435, 1796), (8000, -5380, -2675)), 2, 3, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0026 : BasePool := (.leaf ⟨((-3955, 9020,
    -1760), (836, -1555, -9848), (-9152, -4040, -139)), 2, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0027 : BasePool := (.node gPool8p79_pool79Part0025
    gPool8p79_pool79Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0028 : BasePool := (.node gPool8p79_pool79Part0024
    gPool8p79_pool79Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0029 : BasePool := (.node gPool8p79_pool79Part0021
    gPool8p79_pool79Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0030 : BasePool := (.node gPool8p79_pool79Part0014
    gPool8p79_pool79Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0031 : BasePool := (.leaf ⟨((3277, 2320, 9164), (-9040,
    3605, 2320), (-2764, -9040, 3277)), 2, 3, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0032 : BasePool := (.leaf ⟨((-8053, -4480, -3896), (4640,
    -8845, 580), (-3704, -1340, 9197)), 2, 3, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0033 : BasePool := (.node gPool8p79_pool79Part0031
    gPool8p79_pool79Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0034 : BasePool := (.leaf ⟨((9101, 3440, 2332), (2768,
    -9205, 2776), (3100, -1880, -9325)), 2, 3, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0035 : BasePool := (.leaf ⟨((-1555, -9724, 1768), (-4420,
    2285, 8680), (-8840, 568, -4651)), 2, 5, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0036 : BasePool := (.node gPool8p79_pool79Part0034
    gPool8p79_pool79Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0037 : BasePool := (.node gPool8p79_pool79Part0033
    gPool8p79_pool79Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0038 : BasePool := (.leaf ⟨((-5365, -7624, -3632),
    (-8120,
    3475, 4700), (-2320, 5468, -8051)), 2,
    5, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0039 : BasePool := (.leaf ⟨((-1805, -7472, 6404), (3440,
    5621, 7528), (-9220, 3560, 1555)), 2, 5, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0040 : BasePool := (.node gPool8p79_pool79Part0038
    gPool8p79_pool79Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0041 : BasePool := (.leaf ⟨((-7955, -4220, -4360), (5180,
    -8467, -1256), (-3160, -3256, 8917)), 2,
    5, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0042 : BasePool := (.leaf ⟨((5555, 140, 8320), (-7540,
    -4147, 5104), (3520, -9104, -2197)), 2, 5, 11,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0043 : BasePool := (.node gPool8p79_pool79Part0041
    gPool8p79_pool79Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0044 : BasePool := (.node gPool8p79_pool79Part0040
    gPool8p79_pool79Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0045 : BasePool := (.node gPool8p79_pool79Part0037
    gPool8p79_pool79Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0046 : BasePool := (.leaf ⟨((245, 9800, -2000), (-8120,
    1363, 5684), (5840, 1484,
    7987)), 2, 5, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0047 : BasePool := (.leaf ⟨((8845, 4060, -2320), (-3620,
    2803, -8896), (-2960, 8704,
    3947)), 2, 5, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0048 : BasePool := (.node gPool8p79_pool79Part0046
    gPool8p79_pool79Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0049 : BasePool := (.leaf ⟨((4915, 8236, -2848), (-8620,
    5075, -200), (1280, 2552,
    9589)), 2, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0050 : BasePool := (.leaf ⟨((-9485, -3056, -892), (-2320,
    8555, -4640), (2180, -4192,
    -8819)), 2, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0051 : BasePool := (.node gPool8p79_pool79Part0049
    gPool8p79_pool79Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0052 : BasePool := (.node gPool8p79_pool79Part0048
    gPool8p79_pool79Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0053 : BasePool := (.leaf ⟨((-3955, -6820, 6160), (-6820,
    -2317, -6944),
    (6160, -6944, -3733)), 2, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0054 : BasePool := (.leaf ⟨((-725, 8968, 4376), (-5800,
    -3949, 7132), (8120,
    -2020, 5485)), 2, 6, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0055 : BasePool := (.node gPool8p79_pool79Part0053
    gPool8p79_pool79Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0056 : BasePool := (.leaf ⟨((5555, -8320, -140), (-3520,
    -2197, -9104),
    (7540, 5104, -4147)), 2, 6, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0057 : BasePool := (.leaf ⟨((-2675, -1796, -9472),
    (-5380,
    8435, -80),
    (8000, 5072, -3221)), 2, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0058 : BasePool := (.node gPool8p79_pool79Part0056
    gPool8p79_pool79Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0059 : BasePool := (.node gPool8p79_pool79Part0055
    gPool8p79_pool79Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0060 : BasePool := (.node gPool8p79_pool79Part0052
    gPool8p79_pool79Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0061 : BasePool := (.node gPool8p79_pool79Part0045
    gPool8p79_pool79Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0062 : BasePool := (.node gPool8p79_pool79Part0030
    gPool8p79_pool79Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0063 : BasePool := (.leaf ⟨((-2245,
    5180, 8260), (-3500, 7483, -5644), (-9100, -4156, 133)), 2, 6, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0064 : BasePool := (.leaf ⟨((-7685, -580,
    -6380), (-6388, -59, 7700), (-484, 9988, -325)), 3, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0065 : BasePool := (.node gPool8p79_pool79Part0063
    gPool8p79_pool79Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0066 : BasePool := (.leaf ⟨((-5435, -8380,
    580), (1652, -389, 9860), (-8236, 5452, 1595)), 3, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0067 : BasePool := (.leaf ⟨((5075, 5800, 6380),
    (7528, 629, -6560), (-4204, 8128, -4045)), 3, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0068 : BasePool := (.node gPool8p79_pool79Part0066
    gPool8p79_pool79Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0069 : BasePool := (.node gPool8p79_pool79Part0065
    gPool8p79_pool79Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0070 : BasePool := (.leaf ⟨((2827, 7736,
    5680), (-8264, 4973, -2660), (-4880, -3940, 7795)), 3, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0071 : BasePool := (.leaf ⟨((-755, 9860,
    -1520), (8572, 1421, 4960), (5104, -928, -8555)), 3, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0072 : BasePool := (.node gPool8p79_pool79Part0070
    gPool8p79_pool79Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0073 : BasePool := (.leaf ⟨((1939, -9448,
    -2660), (-7880, -3115, 5320), (-5852, 1064, -8045)), 3, 1, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0074 : BasePool := (.leaf ⟨((6707, 6976,
    2540), (7424, -6293, -2320), (-20, 3440, -9395)), 3, 1, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0075 : BasePool := (.node gPool8p79_pool79Part0073
    gPool8p79_pool79Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0076 : BasePool := (.node gPool8p79_pool79Part0072
    gPool8p79_pool79Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0077 : BasePool := (.node gPool8p79_pool79Part0069
    gPool8p79_pool79Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0078 : BasePool := (.leaf ⟨((5837, 8116, -400), (-4684,
    3763, 8000), (6640, -4480, 5995)), 3, 1, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0079 : BasePool := (.leaf ⟨((-469, -9992, 200), (-9320,
    365,
    -3620), (3608, -356, -9325)), 3, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0080 : BasePool := (.node gPool8p79_pool79Part0078
    gPool8p79_pool79Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0081 : BasePool := (.leaf ⟨((-6395, -6460, 4180), (532,
    5051, 8620), (-7676, 5732, -2885)), 3, 1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0082 : BasePool := (.leaf ⟨((-3451, 8932, 2900), (-2900,
    1925, -9380), (-8932, -4076, 1925)), 3, 1, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0083 : BasePool := (.node gPool8p79_pool79Part0081
    gPool8p79_pool79Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0084 : BasePool := (.node gPool8p79_pool79Part0080
    gPool8p79_pool79Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0085 : BasePool := (.leaf ⟨((7571, 5128, -4060), (-6280,
    7435, -2320), (1828, 4304, 8845)), 3, 1, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0086 : BasePool := (.leaf ⟨((5933, 7444, 3080), (8044,
    -5683, -1760), (440, 3520, -9355)), 3, 1, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0087 : BasePool := (.node gPool8p79_pool79Part0085
    gPool8p79_pool79Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0088 : BasePool := (.leaf ⟨((205, 7280, -6860), (-8624,
    3605, 3568), (5068, 5840, 6349)), 3, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0089 : BasePool := (.leaf ⟨((5741, -4700, -6712), (-5788,
    3475, -7384), (5800, 8120, -725)), 3, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0090 : BasePool := (.node gPool8p79_pool79Part0088
    gPool8p79_pool79Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0091 : BasePool := (.node gPool8p79_pool79Part0087
    gPool8p79_pool79Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0092 : BasePool := (.node gPool8p79_pool79Part0084
    gPool8p79_pool79Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0093 : BasePool := (.node gPool8p79_pool79Part0077
    gPool8p79_pool79Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0094 : BasePool := (.leaf ⟨((-2605, 8980, 3560), (8084,
    4045, -4288), (-5288, 1760, -8309)),
    3, 2, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0095 : BasePool := (.leaf ⟨((7483, 3500, 5644), (-5180,
    -2245, 8260), (4156, -9100, 133)), 3, 2,
    12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0096 : BasePool := (.node gPool8p79_pool79Part0094
    gPool8p79_pool79Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0097 : BasePool := (.leaf ⟨((6541, 4880, 5788), (7088,
    -6635, -2416), (2660, 5680, -7795)), 3,
    2, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0098 : BasePool := (.leaf ⟨((-2555, -9460, 2020), (-1340,
    -1723, -9764), (9580, -2764, -827)), 3, 5,
    8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0099 : BasePool := (.node gPool8p79_pool79Part0097
    gPool8p79_pool79Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0100 : BasePool := (.node gPool8p79_pool79Part0096
    gPool8p79_pool79Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0101 : BasePool := (.leaf ⟨((965, -2036, -9748), (8380,
    -5125, 1900), (-5380, -8348,
    1211)), 3, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0102 : BasePool := (.leaf ⟨((1595, -9860, -580), (-6380,
    -1477, 7564), (-7540, -836,
    -6523)), 3, 5, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0103 : BasePool := (.node gPool8p79_pool79Part0101
    gPool8p79_pool79Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0104 : BasePool := (.leaf ⟨((-1285, 8764, 4652), (-1420,
    -4805, 8660), (9820,
    452, 1861)), 3, 5, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0105 : BasePool := (.leaf ⟨((-7885, -3116, 5312), (-980,
    -7885, -6080), (6080, -5312,
    5909)), 3, 5, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0106 : BasePool := (.node gPool8p79_pool79Part0104
    gPool8p79_pool79Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0107 : BasePool := (.node gPool8p79_pool79Part0103
    gPool8p79_pool79Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0108 : BasePool := (.node gPool8p79_pool79Part0100
    gPool8p79_pool79Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0109 : BasePool := (.leaf ⟨((-8435, -304, -5372), (-80,
    9995,
    -440), (5380, -328, -8429)), 3, 5, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0110 : BasePool := (.leaf ⟨((-4757, 8624, 1760), (176,
    -1907, 9820),
    (8800, 4700, 755)), 4, 1, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0111 : BasePool := (.node gPool8p79_pool79Part0109
    gPool8p79_pool79Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0112 : BasePool := (.leaf ⟨((2933, 9544, 640), (1544,
    -1133,
    9820),
    (9440, -2780, -1805)), 4, 1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0113 : BasePool := (.leaf ⟨((-5741, -5788, -5800), (4700,
    3475, -8120),
    (6712, -7384, 725)), 4, 1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0114 : BasePool := (.node gPool8p79_pool79Part0112
    gPool8p79_pool79Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0115 : BasePool := (.node gPool8p79_pool79Part0111
    gPool8p79_pool79Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0116 : BasePool := (.leaf ⟨((-7483, -1844, -6380), (6556,
    -517,
    -7540), (1060, -9820, 1595)), 4, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0117 : BasePool := (.leaf ⟨((5755, 7340, 3620), (7748,
    -3461, -5300),
    (-2636, 5852, -7675)), 4, 1, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0118 : BasePool := (.node gPool8p79_pool79Part0116
    gPool8p79_pool79Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0119 : BasePool := (.leaf ⟨((-6989, -5452, 4640), (-2380,
    7885,
    5680), (-6752, 2864, -6805)), 4, 1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0120 : BasePool := (.leaf ⟨((-9205, -3440, -1880), (2768,
    -9101,
    3100), (-2776, 2332, 9325)), 4, 1, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0121 : BasePool := (.node gPool8p79_pool79Part0119
    gPool8p79_pool79Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0122 : BasePool := (.node gPool8p79_pool79Part0118
    gPool8p79_pool79Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0123 : BasePool := (.node gPool8p79_pool79Part0115
    gPool8p79_pool79Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0124 : BasePool := (.node gPool8p79_pool79Part0108
    gPool8p79_pool79Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0125 : BasePool := (.node gPool8p79_pool79Part0093
    gPool8p79_pool79Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0126 : BasePool := (.node gPool8p79_pool79Part0062
    gPool8p79_pool79Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0127 : BasePool := (.leaf ⟨((-3853, 9220, 496), (5380,
    1805,
    8240), (7504, 3440, -5653)), 4, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0128 : BasePool := (.leaf ⟨((4973, 6040, -6236), (8680,
    -3595, 3440), (-164, -7120, -7027)), 4, 2, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0129 : BasePool := (.node gPool8p79_pool79Part0127
    gPool8p79_pool79Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0130 : BasePool := (.leaf ⟨((389, 8380, 5452), (1652,
    -5435,
    8236), (9860, 580, -1595)), 4, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0131 : BasePool := (.leaf ⟨((827, 7780, -6236), (-5620,
    -4805, -6740), (-8236, 4060, 3973)), 4, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0132 : BasePool := (.node gPool8p79_pool79Part0130
    gPool8p79_pool79Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0133 : BasePool := (.node gPool8p79_pool79Part0129
    gPool8p79_pool79Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0134 : BasePool := (.leaf ⟨((-3205, 8620, 3940), (-9244,
    -1925, -3308), (-2092, -4700, 8581)), 4, 3, 8,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0135 : BasePool := (.leaf ⟨((5075, 8620, -200), (-8236,
    4915, 2848), (2552, -1280, 9589)), 4, 3, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0136 : BasePool := (.node gPool8p79_pool79Part0134
    gPool8p79_pool79Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0137 : BasePool := (.leaf ⟨((-4619, 8600, 2192), (-7192,
    -5075, 4756), (5200, 620, 8525)), 4, 3, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0138 : BasePool := (.leaf ⟨((4027, -9100, -1036), (-2660,
    -2245, 9380), (-8764, -3500, -3323)), 4, 3, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0139 : BasePool := (.node gPool8p79_pool79Part0137
    gPool8p79_pool79Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0140 : BasePool := (.node gPool8p79_pool79Part0136
    gPool8p79_pool79Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0141 : BasePool := (.node gPool8p79_pool79Part0133
    gPool8p79_pool79Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0142 : BasePool := (.leaf ⟨((-6635, -7120, -2320), (496,
    2675, -9628), (7472, -6500,
    -1421)), 4, 3, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0143 : BasePool := (.leaf ⟨((1805, -2780, -9440), (-3364,
    8845, -3248), (9248, 3760,
    661)), 4, 3, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0144 : BasePool := (.node gPool8p79_pool79Part0142
    gPool8p79_pool79Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0145 : BasePool := (.leaf ⟨((8075, 1120, 5800), (-4864,
    6835, 5452), (-3352, -7220,
    6061)), 4, 3, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0146 : BasePool := (.leaf ⟨((6125, 5380, 5800), (-6724,
    7405, 232), (-4168, -4040, 8149)),
    4, 3, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0147 : BasePool := (.node gPool8p79_pool79Part0145
    gPool8p79_pool79Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0148 : BasePool := (.node gPool8p79_pool79Part0144
    gPool8p79_pool79Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0149 : BasePool := (.leaf ⟨((4589, -8060, -3752), (-7748,
    -1555, -6136), (4360,
    5720, -6955)), 4, 3, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0150 : BasePool := (.leaf ⟨((1165, -9232, -3676), (3280,
    3851, -8632), (9380, -200,
    3475)), 4, 5, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0151 : BasePool := (.node gPool8p79_pool79Part0149
    gPool8p79_pool79Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0152 : BasePool := (.leaf ⟨((1915, 2828, 9404), (-9820,
    571,
    1828), (-20, -9580,
    2885)), 4, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0153 : BasePool := (.leaf ⟨((-2605, 9580, 1240), (8660,
    1747, 4696), (4280, 2296, -8747)),
    4, 5, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0154 : BasePool := (.node gPool8p79_pool79Part0152
    gPool8p79_pool79Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0155 : BasePool := (.node gPool8p79_pool79Part0151
    gPool8p79_pool79Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0156 : BasePool := (.node gPool8p79_pool79Part0148
    gPool8p79_pool79Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0157 : BasePool := (.node gPool8p79_pool79Part0141
    gPool8p79_pool79Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0158 : BasePool := (.leaf ⟨((8635, 3476, 3668), (-4220,
    965,
    9020), (2780, -9332, 2299)), 4, 5, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0159 : BasePool := (.leaf ⟨((3595, 872, 9296), (-6040,
    -7379, 3028),
    (7120, -6700, -2125)), 4, 5, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0160 : BasePool := (.node gPool8p79_pool79Part0158
    gPool8p79_pool79Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0161 : BasePool := (.leaf ⟨((5165, 1672, 8404), (-5720,
    7979,
    1928), (-6380, -5800, 5075)), 4, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0162 : BasePool := (.leaf ⟨((3245, 2380, 9160), (1100,
    9523,
    -2864),
    (-9400, 1936, 2827)), 4, 6, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0163 : BasePool := (.node gPool8p79_pool79Part0161
    gPool8p79_pool79Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0164 : BasePool := (.node gPool8p79_pool79Part0160
    gPool8p79_pool79Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0165 : BasePool := (.leaf ⟨((-245, 9656, -2608), (7480,
    -1555, -6460), (-6640, -2108, -7181)), 4, 6, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0166 : BasePool := (.leaf ⟨((-755, -6976, -7132), (-9920,
    -235, 1280), (-1060, 7168, -6899)), 4, 6, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0167 : BasePool := (.node gPool8p79_pool79Part0165
    gPool8p79_pool79Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0168 : BasePool := (.leaf ⟨((5075, -8468, 1624),
    (-7700, -5299, -3568), (3880, 560, -9205)), 4, 6, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0169 : BasePool := (.leaf ⟨((-2675, 9596, -928),
    (5380, 2285, 8120), (8000, 1672, -5771)), 4, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0170 : BasePool := (.node gPool8p79_pool79Part0168
    gPool8p79_pool79Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0171 : BasePool := (.node gPool8p79_pool79Part0167
    gPool8p79_pool79Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0172 : BasePool := (.node gPool8p79_pool79Part0164
    gPool8p79_pool79Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0173 : BasePool := (.leaf ⟨((7675, -5524, -3268), (5380,
    8315, -1420), (3500, -668, 9349)), 4, 6, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0174 : BasePool := (.leaf ⟨((5075, 2900, 8120), (620,
    9275,
    -3700), (-8600, 2380, 4525)), 1, 0, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0175 : BasePool := (.node gPool8p79_pool79Part0173
    gPool8p79_pool79Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0176 : BasePool := (.leaf ⟨((3115, 6520, 6920), (-7880,
    5845, -1960), (-5320, -4840, 6955)), 2, 0, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0177 : BasePool := (.leaf ⟨((-855, 1770, -9810), (-5982,
    7785, 1926), (7974, 6030, 393)), 0, 3, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0178 : BasePool := (.node gPool8p79_pool79Part0176
    gPool8p79_pool79Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0179 : BasePool := (.node gPool8p79_pool79Part0175
    gPool8p79_pool79Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0180 : BasePool := (.leaf ⟨((5145, -4158, 7506), (-7830,
    1305, 6090), (-3510, -9006, -2583)), 0, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0181 : BasePool := (.leaf ⟨((2605, 8980, -3560), (-7340,
    -557, -6776), (-6280, 4376, 6443)), 1, 5, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0182 : BasePool := (.node gPool8p79_pool79Part0180
    gPool8p79_pool79Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0183 : BasePool := (.leaf ⟨((365, 356, -9992), (-3620,
    9325,
    200), (9320, 3608, 469)), 2, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0184 : BasePool := (.leaf ⟨((5645, -5020, -6560), (6940,
    -1427, 7064), (-4480, -8536, 2677)), 2, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0185 : BasePool := (.node gPool8p79_pool79Part0183
    gPool8p79_pool79Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0186 : BasePool := (.node gPool8p79_pool79Part0182
    gPool8p79_pool79Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0187 : BasePool := (.node gPool8p79_pool79Part0179
    gPool8p79_pool79Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0188 : BasePool := (.node gPool8p79_pool79Part0172
    gPool8p79_pool79Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0189 : BasePool := (.node gPool8p79_pool79Part0157
    gPool8p79_pool79Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0190 : BasePool := (.leaf ⟨((3595, 9296, 872), (7120,
    -2125,
    -6700), (-6040,
    3028, -7379)), 4, 6, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0191 : BasePool := (.leaf ⟨((2165, 9632, -1624), (-4480,
    -499, -8932), (-8680, 2660,
    4205)), 1, 5, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0192 : BasePool := (.node gPool8p79_pool79Part0190
    gPool8p79_pool79Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0193 : BasePool := (.leaf ⟨((-7685, 4756, -4292), (-5020,
    -8635, -580), (-3980,
    1708, 9019)), 1, 5, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0194 : BasePool := (.leaf ⟨((-3245, -7400, 5900), (6520,
    2773, 7064), (-6860, 6136,
    3923)), 2, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0195 : BasePool := (.node gPool8p79_pool79Part0193
    gPool8p79_pool79Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0196 : BasePool := (.node gPool8p79_pool79Part0192
    gPool8p79_pool79Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0197 : BasePool := (.leaf ⟨((-1065, -9846, 1422), (-7470,
    -153, -6654),
    (6570, -1770, -7335)), 0, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0198 : BasePool := (.leaf ⟨((-2605, 9320, -2540), (6280,
    -365, -7780),
    (-7340, -3620, -5755)), 2, 0, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0199 : BasePool := (.node gPool8p79_pool79Part0197
    gPool8p79_pool79Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0200 : BasePool := (.leaf ⟨((7305, -2430, 6390), (4122,
    -5895,
    -6954), (5454, 7710, -3303)), 0, 2, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0201 : BasePool := (.leaf ⟨((5895, 8082, -174), (-7830,
    5655, -2610),
    (-2010, 1674, 9657)), 0, 5, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0202 : BasePool := (.node gPool8p79_pool79Part0200
    gPool8p79_pool79Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0203 : BasePool := (.node gPool8p79_pool79Part0199
    gPool8p79_pool79Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0204 : BasePool := (.node gPool8p79_pool79Part0196
    gPool8p79_pool79Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0205 : BasePool := (.leaf ⟨((-9225, 2202, 3186),
    (3630, 7785, 5130), (-1350, 5886, -7977)), 0, 5, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0206 : BasePool := (.leaf ⟨((-2605, 6280, 7340), (9320,
    -365, 3620), (2540, 7780, -5755)), 3, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0207 : BasePool := (.node gPool8p79_pool79Part0205
    gPool8p79_pool79Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0208 : BasePool := (.leaf ⟨((-441, 9270, -3738),
    (-4050, 3255, 8550), (9138, 1890, 3609)), 0, 2, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0209 : BasePool := (.leaf ⟨((-855, -9330, 3510), (1770,
    -3609, -9162), (9810, -162, 1959)), 0, 5, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0210 : BasePool := (.node gPool8p79_pool79Part0208
    gPool8p79_pool79Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0211 : BasePool := (.node gPool8p79_pool79Part0207
    gPool8p79_pool79Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0212 : BasePool := (.leaf ⟨((3255, 8946,
    -3078), (7290, -297, 6846), (6030, -4470, -6615)), 0, 6, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0213 : BasePool := (.leaf ⟨((-9605, -452,
    2764), (340, -9989, -452), (2780, -340, 9605)), 1, 5, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0214 : BasePool := (.node gPool8p79_pool79Part0212
    gPool8p79_pool79Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0215 : BasePool := (.leaf ⟨((-1555, -6136,
    7748), (5720, -6955, -4360), (8060, 3752, 4589)), 1, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0216 : BasePool := (.leaf ⟨((-7157, -6800,
    -1624), (1520, 755, -9860), (6824, -7300, 493)), 2, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0217 : BasePool := (.node gPool8p79_pool79Part0215
    gPool8p79_pool79Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0218 : BasePool := (.node gPool8p79_pool79Part0214
    gPool8p79_pool79Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0219 : BasePool := (.node gPool8p79_pool79Part0211
    gPool8p79_pool79Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0220 : BasePool := (.node gPool8p79_pool79Part0204
    gPool8p79_pool79Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0221 : BasePool := (.leaf ⟨((-4205, -8120, -4060), (7336,
    -5675, 3752), (-5348, -1400, 8339)), 2, 3, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0222 : BasePool := (.leaf ⟨((1547, -9880, 304), (9880,
    1555,
    260), (-304, 260, 9997)), 2, 3, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0223 : BasePool := (.node gPool8p79_pool79Part0221
    gPool8p79_pool79Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0224 : BasePool := (.leaf ⟨((-2821, -6380, 7172), (1628,
    -7685, -6196), (9460, -580, 3205)), 3, 2, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0225 : BasePool := (.leaf ⟨((757, 8840, -4624), (8840,
    1555,
    4420), (4624, -4420, -7693)), 4, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0226 : BasePool := (.node gPool8p79_pool79Part0224
    gPool8p79_pool79Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0227 : BasePool := (.node gPool8p79_pool79Part0223
    gPool8p79_pool79Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0228 : BasePool := (.leaf ⟨((-4019, -9040, -1492), (2992,
    245, -9544), (8660, -4280, 2605)), 4, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0229 : BasePool := (.leaf ⟨((2125, -7120, -6700), (-9296,
    -3595, 872), (-3028, 6040, -7379)), 4, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0230 : BasePool := (.node gPool8p79_pool79Part0228
    gPool8p79_pool79Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0231 : BasePool := (.leaf ⟨((7829, 2080, 5872), (928,
    -9715,
    2204), (6160, -1180, -7795)), 4, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0232 : BasePool := (.leaf ⟨((-7501, -5600, 3532), (3968,
    -8075, -4376), (5300, -1880, 8275)), 4, 2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0233 : BasePool := (.node gPool8p79_pool79Part0231
    gPool8p79_pool79Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0234 : BasePool := (.node gPool8p79_pool79Part0230
    gPool8p79_pool79Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0235 : BasePool := (.node gPool8p79_pool79Part0227
    gPool8p79_pool79Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0236 : BasePool := (.leaf ⟨((-755, -9820, 1760), (9764,
    -365, 2152), (-2048, 1880, 9611)),
    4, 2, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0237 : BasePool := (.leaf ⟨((1613, 8620, 4816), (-6740,
    -2605, 6920), (7216, -4360, 5387)), 4, 3,
    20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0238 : BasePool := (.node gPool8p79_pool79Part0236
    gPool8p79_pool79Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0239 : BasePool := (.leaf ⟨((-6005, -4960, -6280),
    (-8000,
    3917, 4556), (200, 7756, -6317)), 4,
    5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0240 : BasePool := (.leaf ⟨((-3115, -1064, 9448), (5320,
    8045, 2660), (-7880, 5852, -1939)), 4, 5, 10,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0241 : BasePool := (.node gPool8p79_pool79Part0239
    gPool8p79_pool79Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0242 : BasePool := (.node gPool8p79_pool79Part0238
    gPool8p79_pool79Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0243 : BasePool := (.leaf ⟨((-7405, 4, -6728), (-4220,
    -7795, 4640), (-5240, 6272, 5771)),
    4, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0244 : BasePool := (.leaf ⟨((245, 6160, -7880), (2000,
    7693,
    6076), (9800, -1724, -1043)), 4, 6,
    14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0245 : BasePool := (.node gPool8p79_pool79Part0243
    gPool8p79_pool79Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0246 : BasePool := (.leaf ⟨((-9275, -3748, 164), (3700,
    -9211, -1252), (620, -1100, 9925)), 4,
    6, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0247 : BasePool := (.leaf ⟨((-755, -9820, 1760), (4700,
    -1907, -8624), (8800, 176, 4757)), 4, 6, 20,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0248 : BasePool := (.node gPool8p79_pool79Part0246
    gPool8p79_pool79Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0249 : BasePool := (.node gPool8p79_pool79Part0245
    gPool8p79_pool79Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0250 : BasePool := (.node gPool8p79_pool79Part0242
    gPool8p79_pool79Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0251 : BasePool := (.node gPool8p79_pool79Part0235
    gPool8p79_pool79Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0252 : BasePool := (.node gPool8p79_pool79Part0220
    gPool8p79_pool79Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0253 : BasePool := (.node gPool8p79_pool79Part0189
    gPool8p79_pool79Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0254 : BasePool := (.node gPool8p79_pool79Part0126
    gPool8p79_pool79Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0255 : BasePool := (.leaf ⟨((9515, -3080, 280),
    (-1624, -4205, 8932), (-2632, -8540, -4499)), 4, 3, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0256 : BasePool := (.leaf ⟨((-5125, -7900, -3380),
    (-8380, 3725, 4000), (-1900, 4880, -8525)), 2, 0, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0257 : BasePool := (.node gPool8p79_pool79Part0255
    gPool8p79_pool79Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0258 : BasePool := (.leaf ⟨((-1555, -9724,
    -1768), (-4420, 2285, -8680), (8840, -568, -4651)), 1, 6, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0259 : BasePool := (.leaf ⟨((-2005, -7720,
    -6040), (-5720, -4085, 7120), (-7960, 4880, -3595)), 1, 0, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0260 : BasePool := (.node gPool8p79_pool79Part0258
    gPool8p79_pool79Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0261 : BasePool := (.node gPool8p79_pool79Part0257
    gPool8p79_pool79Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0262 : BasePool := (.leaf ⟨((6355, 7148, 2936), (340,
    3539,
    -9352), (-7720, 6040, 2005)), 4, 6, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0263 : BasePool := (.leaf ⟨((-1267, 8540, 5056), (4060,
    -4205, 8120), (9056, 3080, -2933)), 2, 3, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0264 : BasePool := (.node gPool8p79_pool79Part0262
    gPool8p79_pool79Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0265 : BasePool := (.leaf ⟨((755, 9040, 4220), (1760,
    4045,
    -8980), (-9820, 1420, -1285)), 3, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0266 : BasePool := (.leaf ⟨((1575,
    8166, -5562), (5250, -5463, -6534), (-8370, -1890, -5145)), 0, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0267 : BasePool := (.node gPool8p79_pool79Part0265
    gPool8p79_pool79Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0268 : BasePool := (.node gPool8p79_pool79Part0264
    gPool8p79_pool79Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0269 : BasePool := (.node gPool8p79_pool79Part0261
    gPool8p79_pool79Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0270 : BasePool := (.leaf ⟨((1595, 6740, 7220), (7540,
    -5555, 3520), (6380, 4880, -5965)), 1, 0, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0271 : BasePool := (.leaf ⟨((7977, 5886, 1350), (5130,
    -7785, 3630), (3186, -2202, -9225)), 0, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0272 : BasePool := (.node gPool8p79_pool79Part0270
    gPool8p79_pool79Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0273 : BasePool := (.leaf ⟨((1575, -8166, 5562), (-5250,
    -5463, -6534), (8370, -1890, -5145)), 0, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0274 : BasePool := (.leaf ⟨((-2295, 9138, 3366), (3930,
    -2295, 8910), (8910, 3366, -3063)), 0, 6, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0275 : BasePool := (.node gPool8p79_pool79Part0273
    gPool8p79_pool79Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0276 : BasePool := (.node gPool8p79_pool79Part0272
    gPool8p79_pool79Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0277 : BasePool := (.leaf ⟨((-5075, -8120, -2900),
    (-7016,
    5845, -4088), (5012, -40, -8659)), 1, 2,
    7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0278 : BasePool := (.leaf ⟨((-2603, -8840, -3896),
    (-2600,
    -3245, 9100), (-9304, 3380, -1453)), 1, 3, 5,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0279 : BasePool := (.node gPool8p79_pool79Part0277
    gPool8p79_pool79Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0280 : BasePool := (.leaf ⟨((757, -8840, 4624), (-8840,
    1555, 4420), (-4624, -4420, -7693)), 1, 3,
    11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0281 : BasePool := (.leaf ⟨((3835, 8980, -2180), (7004,
    -1285, 7028), (6028, -4220, -6779)), 1, 3, 20,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0282 : BasePool := (.node gPool8p79_pool79Part0280
    gPool8p79_pool79Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0283 : BasePool := (.node gPool8p79_pool79Part0279
    gPool8p79_pool79Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0284 : BasePool := (.node gPool8p79_pool79Part0276
    gPool8p79_pool79Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0285 : BasePool := (.node gPool8p79_pool79Part0269
    gPool8p79_pool79Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0286 : BasePool := (.leaf ⟨((245, -6160, 7880), (-2000,
    7693, 6076), (-9800,
    -1724, -1043)), 1, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0287 : BasePool := (.leaf ⟨((235, -4928, 8704), (9920,
    1229,
    428), (-1280, 8620,
    4915)), 1, 6, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0288 : BasePool := (.node gPool8p79_pool79Part0286
    gPool8p79_pool79Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0289 : BasePool := (.leaf ⟨((5299, 8032, -2740), (8480,
    -4885, 2080), (332, -3424,
    -9395)), 2, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0290 : BasePool := (.leaf ⟨((5755, -8060, -1420), (6388,
    5509, -5380), (5116, 2188,
    8315)), 2, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0291 : BasePool := (.node gPool8p79_pool79Part0289
    gPool8p79_pool79Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0292 : BasePool := (.node gPool8p79_pool79Part0288
    gPool8p79_pool79Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0293 : BasePool := (.leaf ⟨((5125, 6700, -5380), (-1828,
    6971, 6940),
    (8396, -2572, 4795)), 2, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0294 : BasePool := (.leaf ⟨((-4987, -7300, 4684), (8180,
    -5755, -260),
    (2884, 3700, 8837)), 2, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0295 : BasePool := (.node gPool8p79_pool79Part0293
    gPool8p79_pool79Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0296 : BasePool := (.leaf ⟨((-2605, -8980, -3560),
    (-8084,
    4045,
    -4288), (5288, 1760, -8309)), 2, 3, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0297 : BasePool := (.leaf ⟨((5741, 4700, 6712), (5788,
    3475,
    -7384),
    (-5800, 8120, -725)), 2, 3, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0298 : BasePool := (.node gPool8p79_pool79Part0296
    gPool8p79_pool79Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0299 : BasePool := (.node gPool8p79_pool79Part0295
    gPool8p79_pool79Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0300 : BasePool := (.node gPool8p79_pool79Part0292
    gPool8p79_pool79Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0301 : BasePool := (.leaf ⟨((-3245, 6520, 6860),
    (7400, -2773, 6136), (5900, 7064, -3923)), 2, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0302 : BasePool := (.leaf ⟨((2245, 9100, 3500), (2660,
    -4027, 8764), (9380, -1036, -3323)), 2, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0303 : BasePool := (.node gPool8p79_pool79Part0301
    gPool8p79_pool79Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0304 : BasePool := (.leaf ⟨((-4165, -8908, -1844),
    (9020, -3781, -2108), (1180, -2540, 9605)), 2, 5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0305 : BasePool := (.leaf ⟨((2885, 7676, -5732),
    (-4180, 6395, 6460), (8620, 532, 5051)), 2, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0306 : BasePool := (.node gPool8p79_pool79Part0304
    gPool8p79_pool79Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0307 : BasePool := (.node gPool8p79_pool79Part0303
    gPool8p79_pool79Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0308 : BasePool := (.leaf ⟨((-4205,
    -8120, -4060), (8680, -4907, 824), (-2660, -3176, 9107)), 2, 5, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0309 : BasePool := (.leaf ⟨((-3341,
    -7588, -5600), (-4060, -4205, 8120), (-8512, 4984, -1675)), 3, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0310 : BasePool := (.node gPool8p79_pool79Part0308
    gPool8p79_pool79Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0311 : BasePool := (.leaf ⟨((-6149, 7868, -620), (3380,
    1915, -9220), (-7132, -5876, -3835)), 3, 1, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0312 : BasePool := (.leaf ⟨((-685, 1420, -9880), (-332,
    -9901, -1400), (-9976, 232, 725)), 3, 1, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0313 : BasePool := (.node gPool8p79_pool79Part0311
    gPool8p79_pool79Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0314 : BasePool := (.node gPool8p79_pool79Part0310
    gPool8p79_pool79Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0315 : BasePool := (.node gPool8p79_pool79Part0307
    gPool8p79_pool79Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0316 : BasePool := (.node gPool8p79_pool79Part0300
    gPool8p79_pool79Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0317 : BasePool := (.node gPool8p79_pool79Part0285
    gPool8p79_pool79Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0318 : BasePool := (.leaf ⟨((-3373, 7960, 5036), (9320,
    3595, 560), (-1364, 4880,
    -8627)), 3, 2, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0319 : BasePool := (.leaf ⟨((595, 3980, 9160), (9076,
    -4045,
    1168), (4168, 8240, -3851)),
    3, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0320 : BasePool := (.node gPool8p79_pool79Part0318
    gPool8p79_pool79Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0321 : BasePool := (.leaf ⟨((-3245, -6520, -6860),
    (-7400,
    -2773, 6136), (-5900, 7064,
    -3923)), 3, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0322 : BasePool := (.leaf ⟨((-4973, 7736, -3940), (8264,
    2827, -4880), (-2660, -5680,
    -7795)), 4, 1, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0323 : BasePool := (.node gPool8p79_pool79Part0321
    gPool8p79_pool79Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0324 : BasePool := (.node gPool8p79_pool79Part0320
    gPool8p79_pool79Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0325 : BasePool := (.leaf ⟨((9541, 2588, -1540), (-2900,
    9275, -2380),
    (812, 2716, 9595)), 4, 1, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0326 : BasePool := (.leaf ⟨((-1525, -8600, -4880),
    (-6248,
    -2989, 7220),
    (-7664, 4148, -4915)), 4, 1, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0327 : BasePool := (.node gPool8p79_pool79Part0325
    gPool8p79_pool79Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0328 : BasePool := (.leaf ⟨((-9493, -1760, -2624), (1760,
    3955,
    -9020), (2624, -9020, -3443)), 4, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0329 : BasePool := (.leaf ⟨((-5845, -8120, 40), (7016,
    -5075,
    -5012), (4088, -2900, 8659)), 4, 2, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0330 : BasePool := (.node gPool8p79_pool79Part0328
    gPool8p79_pool79Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0331 : BasePool := (.node gPool8p79_pool79Part0327
    gPool8p79_pool79Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0332 : BasePool := (.node gPool8p79_pool79Part0324
    gPool8p79_pool79Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0333 : BasePool := (.leaf ⟨((-5075, 8120,
    2900), (7016, 5845, -4088), (-5012, -40, -8659)), 4, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0334 : BasePool := (.leaf ⟨((5299, -2740, -8032),
    (-332, 9395, -3424), (8480, 2080, 4885)), 4, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0335 : BasePool := (.node gPool8p79_pool79Part0333
    gPool8p79_pool79Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0336 : BasePool := (.leaf ⟨((4651, -8680, -1768),
    (-568, -2285, 9724), (-8840, -4420, -1555)), 4, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0337 : BasePool := (.leaf ⟨((3475, -9316, 1112),
    (9380, 3475, -200), (-200, 1112, 9941)), 4, 5, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0338 : BasePool := (.node gPool8p79_pool79Part0336
    gPool8p79_pool79Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0339 : BasePool := (.node gPool8p79_pool79Part0335
    gPool8p79_pool79Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0340 : BasePool := (.leaf ⟨((7685, 6388,
    484), (-580, -59, 9988), (6380, -7700, 325)), 4, 5, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0341 : BasePool := (.leaf ⟨((-2285, -9724, -568),
    (4420, -1555, 8840), (-8680, 1768, 4651)), 4, 6, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0342 : BasePool := (.node gPool8p79_pool79Part0340
    gPool8p79_pool79Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0343 : BasePool := (.leaf ⟨((-2985, 9414,
    1602), (3870, 2727, -8814), (-8730, -2010, -4455)), 0, 5, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0344 : BasePool := (.leaf ⟨((-1715, 2320,
    -9580), (4336, -8555, -2848), (-8852, -4640, 461)), 2, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0345 : BasePool := (.node gPool8p79_pool79Part0343
    gPool8p79_pool79Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0346 : BasePool := (.node gPool8p79_pool79Part0342
    gPool8p79_pool79Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0347 : BasePool := (.node gPool8p79_pool79Part0339
    gPool8p79_pool79Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0348 : BasePool := (.node gPool8p79_pool79Part0332
    gPool8p79_pool79Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0349 : BasePool := (.leaf ⟨((9275, 2380, -2900), (2716,
    -9595, 812), (-2588, -1540, -9541)), 4, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0350 : BasePool := (.leaf ⟨((-1805, 7472, 6404), (-3440,
    5621, -7528), (-9220, -3560, 1555)), 4, 6, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0351 : BasePool := (.node gPool8p79_pool79Part0349
    gPool8p79_pool79Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0352 : BasePool := (.leaf ⟨((9901, -1400, 332), (232,
    -725,
    -9976), (1420, 9880, -685)), 2, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0353 : BasePool := (.leaf ⟨((-3595, 4880, 7960), (-9104,
    -3725, -1828), (2072, -7900, 5779)), 2, 3, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0354 : BasePool := (.node gPool8p79_pool79Part0352
    gPool8p79_pool79Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0355 : BasePool := (.node gPool8p79_pool79Part0351
    gPool8p79_pool79Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0356 : BasePool := (.leaf ⟨((-245, -4280, -9040), (-9544,
    -2605, 1492), (-2992, 8660, -4019)), 2,
    3, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0357 : BasePool := (.leaf ⟨((493, 9860, -1624), (6460,
    -1555, -7480), (-7624, -680, -6443)), 4, 3, 7,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0358 : BasePool := (.node gPool8p79_pool79Part0356
    gPool8p79_pool79Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0359 : BasePool := (.leaf ⟨((-9495, 3150, -150), (-630,
    -2361, -9702), (-3090, -9198, 2439)), 0, 6,
    21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0360 : BasePool := (.leaf ⟨((-2245, -2660, -9380),
    (-8260,
    -4595, 3280), (-5180, 8480, -1165)), 4, 0,
    20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0361 : BasePool := (.node gPool8p79_pool79Part0359
    gPool8p79_pool79Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0362 : BasePool := (.node gPool8p79_pool79Part0358
    gPool8p79_pool79Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0363 : BasePool := (.node gPool8p79_pool79Part0355
    gPool8p79_pool79Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0364 : BasePool := (.leaf ⟨((9275, -2380, 2900), (-2716,
    -9595, 812), (2588,
    -1540, -9541)), 1, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0365 : BasePool := (.leaf ⟨((595, -3980, -9160), (-9076,
    -4045, 1168), (-4168, 8240,
    -3851)), 2, 3, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0366 : BasePool := (.node gPool8p79_pool79Part0364
    gPool8p79_pool79Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0367 : BasePool := (.leaf ⟨((5555, -140, -8320), (7540,
    -4147, 5104), (-3520,
    -9104, -2197)), 3, 5, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0368 : BasePool := (.leaf ⟨((3835, -8980, 2180), (-7004,
    -1285, 7028), (-6028,
    -4220, -6779)), 4, 2, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0369 : BasePool := (.node gPool8p79_pool79Part0367
    gPool8p79_pool79Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0370 : BasePool := (.node gPool8p79_pool79Part0366
    gPool8p79_pool79Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0371 : BasePool := (.leaf ⟨((-9715, 2320, 580), (-2384,
    -9205,
    -3112), (-188, -3160, 9491)), 4, 2, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0372 : BasePool := (.leaf ⟨((205, 7280, 6860), (-8624,
    3605,
    -3568),
    (-5068, -5840, 6349)), 4, 3, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0373 : BasePool := (.node gPool8p79_pool79Part0371
    gPool8p79_pool79Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0374 : BasePool := (.leaf ⟨((2605, -8980, 3560), (7340,
    -557,
    -6776), (6280, 4376, 6443)), 4, 5, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0375 : BasePool := (.leaf ⟨((4311, -1530, 8898), (5310,
    -7545,
    -3870), (7302, 6390, -2439)), 0, 2, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0376 : BasePool := (.node gPool8p79_pool79Part0374
    gPool8p79_pool79Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0377 : BasePool := (.node gPool8p79_pool79Part0373
    gPool8p79_pool79Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0378 : BasePool := (.node gPool8p79_pool79Part0370
    gPool8p79_pool79Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0379 : BasePool := (.node gPool8p79_pool79Part0363
    gPool8p79_pool79Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0380 : BasePool := (.node gPool8p79_pool79Part0348
    gPool8p79_pool79Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0381 : BasePool := (.node gPool8p79_pool79Part0317
    gPool8p79_pool79Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0382 : BasePool := (.leaf ⟨((755, -9040, -4220), (-1760,
    4045, -8980), (9820, 1420, -1285)), 2, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0383 : BasePool := (.leaf ⟨((4089, 2430, -8802), (7830,
    -5895, 2010), (-4698, -7710, -4311)), 0, 3, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0384 : BasePool := (.node gPool8p79_pool79Part0382
    gPool8p79_pool79Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0385 : BasePool := (.leaf ⟨((-5145, 3510, 7830), (-1890,
    -9369, 2958), (8370, 42, 5481)), 0, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0386 : BasePool := (.leaf ⟨((-9493, 1760, 2624), (-1760,
    3955, -9020), (-2624, -9020, -3443)), 1, 3, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0387 : BasePool := (.node gPool8p79_pool79Part0385
    gPool8p79_pool79Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0388 : BasePool := (.node gPool8p79_pool79Part0384
    gPool8p79_pool79Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0389 : BasePool := (.leaf ⟨((-9595, -2380, -1540),
    (-1540,
    -187, 9884), (-2380, 9716, -187)), 1, 5, 7,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0390 : BasePool := (.leaf ⟨((5299, 2740, -8032), (332,
    9395,
    3424), (8480, -2080, 4885)), 2, 3, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0391 : BasePool := (.node gPool8p79_pool79Part0389
    gPool8p79_pool79Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0392 : BasePool := (.leaf ⟨((3245, -280, 9460), (9400,
    -1067, -3256), (1100, 9944, -83)), 2, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0393 : BasePool := (.leaf ⟨((8315, -5356, -1508), (-4420,
    -8005, 4060), (-3380, -2708, -9019)), 2, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0394 : BasePool := (.node gPool8p79_pool79Part0392
    gPool8p79_pool79Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0395 : BasePool := (.node gPool8p79_pool79Part0391
    gPool8p79_pool79Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0396 : BasePool := (.node gPool8p79_pool79Part0388
    gPool8p79_pool79Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0397 : BasePool := (.leaf ⟨((-9205, -2776, -2768), (1880,
    -9325, 3100), (-3440, 2332,
    9101)), 2, 5, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0398 : BasePool := (.leaf ⟨((5299, -2740, 8032), (-332,
    9395, 3424), (-8480, -2080,
    4885)), 3, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0399 : BasePool := (.node gPool8p79_pool79Part0397
    gPool8p79_pool79Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0400 : BasePool := (.leaf ⟨((-8053, 4480, 3896), (-4640,
    -8845, 580), (3704,
    -1340, 9197)), 3, 2, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0401 : BasePool := (.leaf ⟨((-6853, -7220, -1004),
    (-2020,
    3205, -9260), (7004,
    -6140, -3653)), 4, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0402 : BasePool := (.node gPool8p79_pool79Part0400
    gPool8p79_pool79Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0403 : BasePool := (.node gPool8p79_pool79Part0399
    gPool8p79_pool79Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0404 : BasePool := (.leaf ⟨((9589, 200, -2848), (-2552,
    5075,
    -8236), (1280, 8620, 4915)), 4, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0405 : BasePool := (.leaf ⟨((5625, -5454, -6222), (4950,
    8247,
    -2754), (6630, -1530, 7335)), 0, 5, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0406 : BasePool := (.node gPool8p79_pool79Part0404
    gPool8p79_pool79Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0407 : BasePool := (.leaf ⟨((-365, 9320, 3620), (6280,
    -2605,
    7340), (7780, 2540, -5755)), 4, 0, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0408 : BasePool := (.leaf ⟨((-1925, 9244, -3308), (-8620,
    -3205,
    -3940), (-4700, 2092, 8581)), 1, 5, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0409 : BasePool := (.node gPool8p79_pool79Part0407
    gPool8p79_pool79Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0410 : BasePool := (.node gPool8p79_pool79Part0406
    gPool8p79_pool79Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0411 : BasePool := (.node gPool8p79_pool79Part0403
    gPool8p79_pool79Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0412 : BasePool := (.node gPool8p79_pool79Part0396
    gPool8p79_pool79Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0413 : BasePool := (.leaf ⟨((-1595,
    1060, 9820), (-6380, 7483, -1844), (-7540, -6556, -517)), 1, 6, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0414 : BasePool := (.leaf ⟨((-245, -200,
    -10000), (-4280, 9043, -76), (9040, 4276, -307)), 2, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0415 : BasePool := (.node gPool8p79_pool79Part0413
    gPool8p79_pool79Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0416 : BasePool := (.leaf ⟨((8005, -2660,
    -5380), (-1100, -9467, 3044), (-5900, -1844, -7867)), 2, 5, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0417 : BasePool := (.leaf ⟨((5755, -4700,
    -6700), (-1420, 7493, -6476), (8060, 4676, 3643)), 2, 5, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0418 : BasePool := (.node gPool8p79_pool79Part0416
    gPool8p79_pool79Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0419 : BasePool := (.node gPool8p79_pool79Part0415
    gPool8p79_pool79Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0420 : BasePool := (.leaf ⟨((395, -9176, -3968), (8680,
    2285, -4420), (4960, -3268, 8051)), 4, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0421 : BasePool := (.leaf ⟨((-1715, 9056, -3892), (4480,
    4235, 7880), (8780, -392, -4781)), 4, 5, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0422 : BasePool := (.node gPool8p79_pool79Part0420
    gPool8p79_pool79Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0423 : BasePool := (.leaf ⟨((4205, 4984, 7588), (8120,
    1675,
    -5600), (-4060, 8512, -3341)), 4, 6, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0424 : BasePool := (.leaf ⟨((2165, -8792, -4256), (8680,
    3731, -3292), (4480, -2980, 8435)), 4, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0425 : BasePool := (.node gPool8p79_pool79Part0423
    gPool8p79_pool79Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0426 : BasePool := (.node gPool8p79_pool79Part0422
    gPool8p79_pool79Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0427 : BasePool := (.node gPool8p79_pool79Part0419
    gPool8p79_pool79Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0428 : BasePool := (.leaf ⟨((4795, -8764, 548), (8780,
    4795,
    -140), (-140, 548, 9989)), 4, 5, 5,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0429 : BasePool := (.leaf ⟨((-1595, -1060, -9820), (6380,
    7483, -1844), (7540, -6556, -517)), 4, 6, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0430 : BasePool := (.node gPool8p79_pool79Part0428
    gPool8p79_pool79Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0431 : BasePool := (.leaf ⟨((3255, 6030, -7290), (-9450,
    2439, -2202), (450, 7602, 6489)), 0, 6, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0432 : BasePool := (.leaf ⟨((-5075, -5656, -6508),
    (-8120,
    5675, 1400), (2900, 5992, -7469)), 4, 5, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0433 : BasePool := (.node gPool8p79_pool79Part0431
    gPool8p79_pool79Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0434 : BasePool := (.node gPool8p79_pool79Part0430
    gPool8p79_pool79Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0435 : BasePool := (.leaf ⟨((493, 580, -9976), (9860,
    1595,
    580), (1624, -9860, -493)), 2, 2, 14,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0436 : BasePool := (.leaf ⟨((713, -9890, 1334), (3266,
    1495,
    9338), (-9430, -230, 3335)), 3, 2, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0437 : BasePool := (.node gPool8p79_pool79Part0435
    gPool8p79_pool79Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0438 : BasePool := (.leaf ⟨((3445, -6080, 7160), (-8320,
    -5515, -680), (4360, -5720, -6955)), 2, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0439 : BasePool := (.leaf ⟨((1285, 8980, 4220), (-1420,
    -4045, 9040), (9820, -1760, 755)), 2, 0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0440 : BasePool := (.node gPool8p79_pool79Part0438
    gPool8p79_pool79Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0441 : BasePool := (.node gPool8p79_pool79Part0437
    gPool8p79_pool79Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0442 : BasePool := (.node gPool8p79_pool79Part0434
    gPool8p79_pool79Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0443 : BasePool := (.node gPool8p79_pool79Part0427
    gPool8p79_pool79Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0444 : BasePool := (.node gPool8p79_pool79Part0412
    gPool8p79_pool79Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0445 : BasePool := (.leaf ⟨((2285, -5380, 8120), (4420,
    8005, 4060), (-8680,
    2660, 4205)), 1, 0, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0446 : BasePool := (.leaf ⟨((-2605, -6280, -7340),
    (-9320,
    -365, 3620), (-2540, 7780,
    -5755)), 2, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0447 : BasePool := (.node gPool8p79_pool79Part0445
    gPool8p79_pool79Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0448 : BasePool := (.leaf ⟨((-6201, -7218, -3090),
    (-6282,
    2199, 7470), (-4710,
    6570, -5895)), 0, 1, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0449 : BasePool := (.leaf ⟨((-6201, 7218, 3090), (6282,
    2199, 7470), (4710, 6570,
    -5895)), 0, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0450 : BasePool := (.node gPool8p79_pool79Part0448
    gPool8p79_pool79Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0451 : BasePool := (.node gPool8p79_pool79Part0447
    gPool8p79_pool79Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0452 : BasePool := (.leaf ⟨((6005, 8000, 200), (-8000,
    5995,
    400), (200,
    -400, 9995)), 1, 0, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0453 : BasePool := (.leaf ⟨((3115, -9320, 1880), (8680,
    3595, 3440), (-3880, 560,
    9205)), 2, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0454 : BasePool := (.node gPool8p79_pool79Part0452
    gPool8p79_pool79Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0455 : BasePool := (.leaf ⟨((-441, -9138, -4050), (3738,
    3609, -8550), (9270,
    -1890, 3255)), 0, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0456 : BasePool := (.leaf ⟨((-2295, -9138, -3366),
    (-3930,
    -2295, 8910), (-8910,
    3366, -3063)), 0, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0457 : BasePool := (.node gPool8p79_pool79Part0455
    gPool8p79_pool79Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0458 : BasePool := (.node gPool8p79_pool79Part0454
    gPool8p79_pool79Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0459 : BasePool := (.node gPool8p79_pool79Part0451
    gPool8p79_pool79Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0460 : BasePool := (.leaf ⟨((6635, 5680, -4880), (7120,
    -6805, 1760), (-2320, -4640, -8555)), 4, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0461 : BasePool := (.leaf ⟨((5145, 4158, -7506), (7830,
    1305,
    6090), (3510, -9006, -2583)), 0, 5, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0462 : BasePool := (.node gPool8p79_pool79Part0460
    gPool8p79_pool79Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0463 : BasePool := (.leaf ⟨((1305, -3714, 9198), (6090,
    7623, 2214), (-7830, 5310, 3255)), 0, 5, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0464 : BasePool := (.leaf ⟨((2745, 7062, -6534), (9570,
    -1305,
    2610), (990, -6966, -7113)), 0, 5, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0465 : BasePool := (.node gPool8p79_pool79Part0463
    gPool8p79_pool79Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0466 : BasePool := (.node gPool8p79_pool79Part0462
    gPool8p79_pool79Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0467 : BasePool := (.leaf ⟨((2871, -522, -9570),
    (-4878, -8679, -990), (-8250, 4950, -2745)), 0, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0468 : BasePool := (.leaf ⟨((-563, 8716, -4880),
    (9716, 1613, 1760), (2320, -4640, -8555)), 1, 1, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0469 : BasePool := (.node gPool8p79_pool79Part0467
    gPool8p79_pool79Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0470 : BasePool := (.leaf ⟨((2797, -4904, 8260),
    (-4696, -8203, -3280), (8380, -2960, -4595)), 1, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0471 : BasePool := (.leaf ⟨((1613, -7216, 6740),
    (4816, -5387, -6920), (8620, 4360, 2605)), 1, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0472 : BasePool := (.node gPool8p79_pool79Part0470
    gPool8p79_pool79Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0473 : BasePool := (.node gPool8p79_pool79Part0469
    gPool8p79_pool79Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0474 : BasePool := (.node gPool8p79_pool79Part0466
    gPool8p79_pool79Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0475 : BasePool := (.node gPool8p79_pool79Part0459
    gPool8p79_pool79Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0476 : BasePool := (.leaf ⟨((4717, -7844, -4040), (5156,
    -1267, 8480), (-7160, -6080, 3445)), 1, 1, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0477 : BasePool := (.leaf ⟨((-7181, -608, 6940), (-4960,
    7445, -4480), (-4892, -6656, -5645)), 1, 1, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0478 : BasePool := (.node gPool8p79_pool79Part0476
    gPool8p79_pool79Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0479 : BasePool := (.leaf ⟨((7885, 5680, 2380), (-4432,
    2549, 8600), (4276, -7832, 4525)), 1, 1, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0480 : BasePool := (.leaf ⟨((-3149, -9332, -1760),
    (-9460,
    3245, -280), (832, 1576, -9845)), 1, 1, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0481 : BasePool := (.node gPool8p79_pool79Part0479
    gPool8p79_pool79Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0482 : BasePool := (.node gPool8p79_pool79Part0478
    gPool8p79_pool79Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0483 : BasePool := (.leaf ⟨((3323, 140, -9436), (8260,
    4795,
    2980), (4564, -8780, 1477)), 1, 2, 10,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0484 : BasePool := (.leaf ⟨((3923, 6860, -6136), (-5900,
    -3245, -7400), (-7064, 6520, 2773)), 1, 2, 11,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0485 : BasePool := (.node gPool8p79_pool79Part0483
    gPool8p79_pool79Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0486 : BasePool := (.leaf ⟨((7955, 4220, -4360), (-4484,
    -755, -8912), (-4088, 9040, 1291)), 1, 2,
    13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0487 : BasePool := (.leaf ⟨((-6835, -1120, 7220), (4864,
    -8075, 3352), (5452, 5800, 6061)), 1, 2, 13,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0488 : BasePool := (.node gPool8p79_pool79Part0486
    gPool8p79_pool79Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0489 : BasePool := (.node gPool8p79_pool79Part0485
    gPool8p79_pool79Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0490 : BasePool := (.node gPool8p79_pool79Part0482
    gPool8p79_pool79Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0491 : BasePool := (.leaf ⟨((8845, 4480, -1340), (1856,
    -5995, -7792), (-4292, 6640,
    -6131)), 1, 2, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0492 : BasePool := (.leaf ⟨((-5387, 4816, -6920), (-7216,
    1613, 6740), (4360, 8620,
    2605)), 1, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0493 : BasePool := (.node gPool8p79_pool79Part0491
    gPool8p79_pool79Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0494 : BasePool := (.leaf ⟨((-6931, -7192, -580), (7160,
    -6955, 680), (-892, 56,
    9965)), 1, 4, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0495 : BasePool := (.leaf ⟨((5125, 1828, -8396), (6700,
    -6971, 2572), (-5380, -6940,
    -4795)), 1, 5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0496 : BasePool := (.node gPool8p79_pool79Part0494
    gPool8p79_pool79Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0497 : BasePool := (.node gPool8p79_pool79Part0493
    gPool8p79_pool79Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0498 : BasePool := (.leaf ⟨((-1555, 3560, -9220), (4040,
    8747, 2696),
    (9020, -3304, -2797)), 1, 5, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0499 : BasePool := (.leaf ⟨((5645, 6560, -5020), (4480,
    2677, 8536), (6940,
    -7064, -1427)), 1, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0500 : BasePool := (.node gPool8p79_pool79Part0498
    gPool8p79_pool79Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0501 : BasePool := (.leaf ⟨((-3245, -2600, 9100), (-5720,
    8203, 304),
    (-7540, -5104, -4147)), 1, 5, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0502 : BasePool := (.leaf ⟨((-7955, -956, 5992), (580,
    9715,
    2320),
    (-6040, 2192, -7669)), 1, 5, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0503 : BasePool := (.node gPool8p79_pool79Part0501
    gPool8p79_pool79Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0504 : BasePool := (.node gPool8p79_pool79Part0500
    gPool8p79_pool79Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0505 : BasePool := (.node gPool8p79_pool79Part0497
    gPool8p79_pool79Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0506 : BasePool := (.node gPool8p79_pool79Part0490
    gPool8p79_pool79Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0507 : BasePool := (.node gPool8p79_pool79Part0475
    gPool8p79_pool79Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0508 : BasePool := (.node gPool8p79_pool79Part0444
    gPool8p79_pool79Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0509 : BasePool := (.node gPool8p79_pool79Part0381
    gPool8p79_pool79Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p79_pool79Part0510 : BasePool := (.node gPool8p79_pool79Part0254
    gPool8p79_pool79Part0509)

/-- Generated certificate root. -/
noncomputable def pool79 : BasePool := gPool8p79_pool79Part0510

theorem pool79_ok : poolValid 23 29 dirs23 dirs29 pool79 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
