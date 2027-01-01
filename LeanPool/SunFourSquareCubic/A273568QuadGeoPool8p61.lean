/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p61 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool61` for the quad geo pool8p61 case. -/
noncomputable abbrev gPool8p61_pool61Part0000 : BasePool := (.leaf ⟨((-3245, 8716, -3688), (-2380,
    -4525, -8600), (-9160, -1912, 3541)), 2, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0001 : BasePool := (.leaf ⟨((-4085, -3248, -8536), (7120,
    -6989, -748), (-5720, -6380, 5165)), 2, 6, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0002 : BasePool := (.node gPool8p61_pool61Part0000
    gPool8p61_pool61Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0003 : BasePool := (.leaf ⟨((3595, -3440, -8680),
    (-7120, -7027, -164), (-6040, 6236, -4973)), 2, 6, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0004 : BasePool := (.leaf ⟨((-9043, 1576, 3980),
    (4024, -43, 9160), (1460, 9880, -595)), 3, 1, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0005 : BasePool := (.node gPool8p61_pool61Part0003
    gPool8p61_pool61Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0006 : BasePool := (.node gPool8p61_pool61Part0002
    gPool8p61_pool61Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0007 : BasePool := (.leaf ⟨((-2603, 3896,
    -8840), (9304, -1453, -3380), (-2600, -9100, -3245)), 3, 1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0008 : BasePool := (.leaf ⟨((4027, -1036,
    9100), (8764, 3323, -3500), (-2660, 9380, 2245)), 3, 4, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0009 : BasePool := (.node gPool8p61_pool61Part0007
    gPool8p61_pool61Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0010 : BasePool := (.leaf ⟨((1817, -2806,
    9430), (-1610, -9545, -2530), (9706, -1058, -2185)), 2, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0011 : BasePool := (.leaf ⟨((757, 9976, 80),
    (-5624, 493, -8260), (-8240, 580, 5645)), 2, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0012 : BasePool := (.node gPool8p61_pool61Part0010
    gPool8p61_pool61Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0013 : BasePool := (.node gPool8p61_pool61Part0009
    gPool8p61_pool61Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0014 : BasePool := (.node gPool8p61_pool61Part0006
    gPool8p61_pool61Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0015 : BasePool := (.leaf ⟨((-1555, 5720, -8060), (5720,
    -6133, -5456), (-8060, -5456, -2317)), 2, 6, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0016 : BasePool := (.leaf ⟨((9965, -892, -56), (580,
    6931,
    -7192), (680, 7160, 6955)), 2, 5, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0017 : BasePool := (.node gPool8p61_pool61Part0015
    gPool8p61_pool61Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0018 : BasePool := (.leaf ⟨((6355, -6380, -4360), (-1940,
    4147, -8896), (7480, 6496, 1397)), 2, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0019 : BasePool := (.leaf ⟨((-5845, 3160, -7480), (6472,
    7379, -1940), (4904, -5972, -6355)), 3, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0020 : BasePool := (.node gPool8p61_pool61Part0018
    gPool8p61_pool61Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0021 : BasePool := (.node gPool8p61_pool61Part0017
    gPool8p61_pool61Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0022 : BasePool := (.leaf ⟨((-1525, -9880, 400), (-8600,
    1525, 4880), (-4880, 400, -8725)), 2, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0023 : BasePool := (.leaf ⟨((8203, 5104, 2600), (304,
    4147,
    -9100), (-5720, 7540, 3245)), 2, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0024 : BasePool := (.node gPool8p61_pool61Part0022
    gPool8p61_pool61Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0025 : BasePool := (.leaf ⟨((-5075, -8236, -2552), (8620,
    -4915, -1280), (-200, -2848, 9589)), 3, 6, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0026 : BasePool := (.leaf ⟨((3973, 580, -9164), (4060,
    8845,
    2320), (8236, -4640, 3277)), 1, 3, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0027 : BasePool := (.node gPool8p61_pool61Part0025
    gPool8p61_pool61Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0028 : BasePool := (.node gPool8p61_pool61Part0024
    gPool8p61_pool61Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0029 : BasePool := (.node gPool8p61_pool61Part0021
    gPool8p61_pool61Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0030 : BasePool := (.node gPool8p61_pool61Part0014
    gPool8p61_pool61Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0031 : BasePool := (.leaf ⟨((4439, -8602, 2530), (8602,
    3289, -3910), (2530, 3910,
    8855)), 2, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0032 : BasePool := (.leaf ⟨((-3245, 2380, 9160), (8180,
    -4165, 3980), (4760, 8780, -595)),
    1, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0033 : BasePool := (.node gPool8p61_pool61Part0031
    gPool8p61_pool61Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0034 : BasePool := (.leaf ⟨((9205, 1880, 3440), (-3880,
    3115, 8680), (560, -9320, 3595)),
    4, 0, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0035 : BasePool := (.leaf ⟨((-6355, -340, -7720), (1940,
    9605, -2020), (7480, -2780, -6035)), 1, 0,
    10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0036 : BasePool := (.node gPool8p61_pool61Part0034
    gPool8p61_pool61Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0037 : BasePool := (.node gPool8p61_pool61Part0033
    gPool8p61_pool61Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0038 : BasePool := (.leaf ⟨((-1555, 9020, -4040), (8380,
    -965, -5380), (-5240, -4220,
    -7405)), 2, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0039 : BasePool := (.leaf ⟨((3115, 8680, -3880), (-9320,
    3595, 560), (1880, 3440, 9205)),
    2, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0040 : BasePool := (.node gPool8p61_pool61Part0038
    gPool8p61_pool61Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0041 : BasePool := (.leaf ⟨((3205, -7220, 6140), (-8620,
    -4915, -1280), (3940, -4880,
    -7795)), 2, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0042 : BasePool := (.leaf ⟨((4435, 5320, 7220), (5320,
    -8045, 2660), (7220, 2660, -6395)),
    2, 0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0043 : BasePool := (.node gPool8p61_pool61Part0041
    gPool8p61_pool61Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0044 : BasePool := (.node gPool8p61_pool61Part0040
    gPool8p61_pool61Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0045 : BasePool := (.node gPool8p61_pool61Part0037
    gPool8p61_pool61Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0046 : BasePool := (.leaf ⟨((-5845, -4840, 6520), (1960,
    6955, 6920),
    (-7880, 5320, -3115)), 2, 0, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0047 : BasePool := (.leaf ⟨((4085, 4880, 7720), (-7120,
    -3595, 6040),
    (5720, -7960, 2005)), 2, 0, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0048 : BasePool := (.node gPool8p61_pool61Part0046
    gPool8p61_pool61Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0049 : BasePool := (.leaf ⟨((-8845, 2960, -3620), (4640,
    4595,
    -7580), (-580, -8380, -5435)), 2, 0, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0050 : BasePool := (.leaf ⟨((685, -5720, 8180), (9880,
    1555,
    260),
    (-1420, 8060, 5755)), 2, 0, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0051 : BasePool := (.node gPool8p61_pool61Part0049
    gPool8p61_pool61Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0052 : BasePool := (.node gPool8p61_pool61Part0048
    gPool8p61_pool61Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0053 : BasePool := (.leaf ⟨((-3835, 8980, -2180), (620,
    2605, 9640), (9220, 3560, -1555)), 4, 0, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0054 : BasePool := (.leaf ⟨((5075, -8600, -620), (8120,
    4525,
    3700), (-2900, -2380, 9275)), 4, 0, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0055 : BasePool := (.node gPool8p61_pool61Part0053
    gPool8p61_pool61Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0056 : BasePool := (.leaf ⟨((-2871, 2610, 9222), (7290,
    -5655, 3870), (6222, 7830, -279)), 0, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0057 : BasePool := (.leaf ⟨((-585, 1530, -9870), (-1998,
    -9705,
    -1386), (-9786, 1890, 873)), 0, 3, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0058 : BasePool := (.node gPool8p61_pool61Part0056
    gPool8p61_pool61Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0059 : BasePool := (.node gPool8p61_pool61Part0055
    gPool8p61_pool61Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0060 : BasePool := (.node gPool8p61_pool61Part0052
    gPool8p61_pool61Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0061 : BasePool := (.node gPool8p61_pool61Part0045
    gPool8p61_pool61Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0062 : BasePool := (.node gPool8p61_pool61Part0030
    gPool8p61_pool61Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0063 : BasePool := (.leaf ⟨((3177, -150, -9486), (-3714,
    -9225, -1098), (-8730, 3870, -2985)), 0, 3, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0064 : BasePool := (.leaf ⟨((-5415, -7470, 3870), (2682,
    -5895, -7626), (7974, -3090, 5193)), 0, 3, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0065 : BasePool := (.node gPool8p61_pool61Part0063
    gPool8p61_pool61Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0066 : BasePool := (.leaf ⟨((6805, -7120, 1760), (-5680,
    -6635, -4880), (4640, 2320, -8555)), 4, 0, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0067 : BasePool := (.leaf ⟨((6087, 5166, -6030), (2790,
    -8505, -4470), (-7434, 1038, -6615)), 0, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0068 : BasePool := (.node gPool8p61_pool61Part0066
    gPool8p61_pool61Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0069 : BasePool := (.node gPool8p61_pool61Part0065
    gPool8p61_pool61Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0070 : BasePool := (.leaf ⟨((-3879, 8250, -4122), (3630,
    -2745, -8910), (-8478, -4950, -1929)), 0,
    2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0071 : BasePool := (.leaf ⟨((8169, -3150, 4842), (-2790,
    -9495, -1470), (5058, -150, -8631)), 0, 2,
    20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0072 : BasePool := (.node gPool8p61_pool61Part0070
    gPool8p61_pool61Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0073 : BasePool := (.leaf ⟨((-2631, -2430, -9342), (1350,
    9495, -2850), (9558, -2010, -2169)),
    0, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0074 : BasePool := (.leaf ⟨((-2871, 7290, -6222), (2610,
    -5655, -7830), (-9222, -3870, -279)), 0, 3,
    21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0075 : BasePool := (.node gPool8p61_pool61Part0073
    gPool8p61_pool61Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0076 : BasePool := (.node gPool8p61_pool61Part0072
    gPool8p61_pool61Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0077 : BasePool := (.node gPool8p61_pool61Part0069
    gPool8p61_pool61Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0078 : BasePool := (.leaf ⟨((2361, 3150, -9198), (630,
    -9495, -3090), (-9702,
    150, -2439)), 0, 3, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0079 : BasePool := (.leaf ⟨((6615, -6570, 3630), (-7506,
    -5817, 3150), (42, -4806,
    -8775)), 0, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0080 : BasePool := (.node gPool8p61_pool61Part0078
    gPool8p61_pool61Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0081 : BasePool := (.leaf ⟨((-7623, -1386, -6330), (4770,
    5415, -6930), (4386,
    -8298, -3465)), 0, 4, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0082 : BasePool := (.leaf ⟨((-1305, -7302, 6714), (9570,
    855, 2790), (-2610, 6786,
    6873)), 0, 5, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0083 : BasePool := (.node gPool8p61_pool61Part0081
    gPool8p61_pool61Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0084 : BasePool := (.node gPool8p61_pool61Part0080
    gPool8p61_pool61Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0085 : BasePool := (.leaf ⟨((-2985, -1602, -9414),
    (-8730,
    4455, 2010),
    (3870, 8814, -2727)), 0, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0086 : BasePool := (.leaf ⟨((-9705, 2430, -90), (-90,
    -729,
    -9978), (-2430,
    -9678, 729)), 0, 6, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0087 : BasePool := (.node gPool8p61_pool61Part0085
    gPool8p61_pool61Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0088 : BasePool := (.leaf ⟨((-855, 5982, 7974), (1770,
    -7785, 6030), (9810,
    1926, -393)), 0, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0089 : BasePool := (.leaf ⟨((4595, 7580, -4640), (8380,
    -5435, -580), (-2960, -3620,
    -8845)), 2, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0090 : BasePool := (.node gPool8p61_pool61Part0088
    gPool8p61_pool61Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0091 : BasePool := (.node gPool8p61_pool61Part0087
    gPool8p61_pool61Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0092 : BasePool := (.node gPool8p61_pool61Part0084
    gPool8p61_pool61Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0093 : BasePool := (.node gPool8p61_pool61Part0077
    gPool8p61_pool61Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0094 : BasePool := (.leaf ⟨((-4045, -1420, 9040), (8980,
    1285, 4220), (-1760, 9820, 755)), 2, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0095 : BasePool := (.leaf ⟨((-5435, 8380, -580), (7580,
    4595,
    -4640), (-3620, -2960, -8845)), 2, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0096 : BasePool := (.node gPool8p61_pool61Part0094
    gPool8p61_pool61Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0097 : BasePool := (.leaf ⟨((-1287, -3630, 9234), (-5034,
    -7785, -3762), (8550, -5130, -825)), 0, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0098 : BasePool := (.leaf ⟨((-8793, 4710, 774), (174,
    -1305,
    9918), (4770, 8730, 1065)), 0, 3, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0099 : BasePool := (.node gPool8p61_pool61Part0097
    gPool8p61_pool61Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0100 : BasePool := (.node gPool8p61_pool61Part0096
    gPool8p61_pool61Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0101 : BasePool := (.leaf ⟨((-903, -1746, -9810),
    (-9270, -3465, 1470), (-3654, 9222, -1305)), 0, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0102 : BasePool := (.leaf ⟨((-855, 5982, -7974),
    (1770, -7785, -6030), (-9810, -1926, -393)), 0, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0103 : BasePool := (.node gPool8p61_pool61Part0101
    gPool8p61_pool61Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0104 : BasePool := (.leaf ⟨((-2295, 9486,
    -2202), (2790, -1527, -9486), (-9330, -2790, -2295)), 0, 5, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0105 : BasePool := (.leaf ⟨((-2295, -9138,
    3366), (-3930, -2295, -8910), (8910, -3366, -3063)), 0, 5, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0106 : BasePool := (.node gPool8p61_pool61Part0104
    gPool8p61_pool61Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0107 : BasePool := (.node gPool8p61_pool61Part0103
    gPool8p61_pool61Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0108 : BasePool := (.node gPool8p61_pool61Part0100
    gPool8p61_pool61Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0109 : BasePool := (.leaf ⟨((-5165, -5720, -6380), (1672,
    -7979, 5800), (-8404, 1928, 5075)), 1, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0110 : BasePool := (.leaf ⟨((7885, 2380, 5680), (5452,
    -6989, -4640), (2864, 6752, -6805)), 1, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0111 : BasePool := (.node gPool8p61_pool61Part0109
    gPool8p61_pool61Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0112 : BasePool := (.leaf ⟨((3653, 1004, 9260), (7004,
    -6853, -2020), (6140, 7220, -3205)), 1, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0113 : BasePool := (.leaf ⟨((7853, -6196, 200), (-1396,
    -1453, 9800), (-6040, -7720, -2005)), 1, 1, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0114 : BasePool := (.node gPool8p61_pool61Part0112
    gPool8p61_pool61Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0115 : BasePool := (.node gPool8p61_pool61Part0111
    gPool8p61_pool61Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0116 : BasePool := (.leaf ⟨((-8173, 5636, -1240), (-5764,
    -8077, 1280), (-280, 1760, 9845)), 1, 1, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0117 : BasePool := (.leaf ⟨((-3245, -4760, -8180),
    (-3592,
    -7381, 5720), (-8756, 4792, 685)), 1, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0118 : BasePool := (.node gPool8p61_pool61Part0116
    gPool8p61_pool61Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0119 : BasePool := (.leaf ⟨((2059, -5288, -8240), (5800,
    -6125, 5380), (-7888, -5884, 1805)), 1, 1, 11,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0120 : BasePool := (.leaf ⟨((-6637, -316, -7480), (7484,
    -13, -6640), (200, -10000, 245)), 1, 1, 16,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0121 : BasePool := (.node gPool8p61_pool61Part0119
    gPool8p61_pool61Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0122 : BasePool := (.node gPool8p61_pool61Part0118
    gPool8p61_pool61Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0123 : BasePool := (.node gPool8p61_pool61Part0115
    gPool8p61_pool61Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0124 : BasePool := (.node gPool8p61_pool61Part0108
    gPool8p61_pool61Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0125 : BasePool := (.node gPool8p61_pool61Part0093
    gPool8p61_pool61Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0126 : BasePool := (.node gPool8p61_pool61Part0062
    gPool8p61_pool61Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0127 : BasePool := (.leaf ⟨((-8053, 3896, -4480), (-3704,
    -9197, -1340), (-4640, 580, 8845)), 1, 1, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0128 : BasePool := (.leaf ⟨((811, -1352, 9880), (-9880,
    1235,
    980), (-1352, -9836, -1235)), 1, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0129 : BasePool := (.node gPool8p61_pool61Part0127
    gPool8p61_pool61Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0130 : BasePool := (.leaf ⟨((5365, -4280, -7280), (-6728,
    -7379, -620), (-5104, 5228, -6835)), 1, 1, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0131 : BasePool := (.leaf ⟨((1669, -308, -9860), (5020,
    8635,
    580), (8492, -5044, 1595)), 1, 1, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0132 : BasePool := (.node gPool8p61_pool61Part0130
    gPool8p61_pool61Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0133 : BasePool := (.node gPool8p61_pool61Part0129
    gPool8p61_pool61Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0134 : BasePool := (.leaf ⟨((-2387, 40, -9716), (7880,
    -5845, -1960), (-5684, -8120, 1363)), 1, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0135 : BasePool := (.leaf ⟨((9659, -1660, 2012), (2188,
    955,
    -9716), (1420, 9820, 1285)), 1, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0136 : BasePool := (.node gPool8p61_pool61Part0134
    gPool8p61_pool61Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0137 : BasePool := (.leaf ⟨((-725, -1880, -9800), (-3016,
    -9325, 2012), (-9512, 3100, 109)), 1, 2, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0138 : BasePool := (.leaf ⟨((4717, 1180, -8744), (5020,
    7795,
    3760), (7256, -6160, 3083)), 1, 2, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0139 : BasePool := (.node gPool8p61_pool61Part0137
    gPool8p61_pool61Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0140 : BasePool := (.node gPool8p61_pool61Part0136
    gPool8p61_pool61Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0141 : BasePool := (.node gPool8p61_pool61Part0133
    gPool8p61_pool61Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0142 : BasePool := (.leaf ⟨((-5965, 7220,
    -3520), (-76, -4435, -8968), (-8032, -5320, 2699)), 1, 2, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0143 : BasePool := (.leaf ⟨((9325, -3620,
    -200), (3364, 8845, -3248), (1352, 2960, 9461)), 1, 2, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0144 : BasePool := (.node gPool8p61_pool61Part0142
    gPool8p61_pool61Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0145 : BasePool := (.leaf ⟨((-2549, 5680,
    -7832), (4432, 7885, 4276), (8600, -2380, -4525)), 1, 2, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0146 : BasePool := (.leaf ⟨((7699, 1240, 6268),
    (-1768, 9845, 224), (-6140, -1280, 7795)), 1, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0147 : BasePool := (.node gPool8p61_pool61Part0145
    gPool8p61_pool61Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0148 : BasePool := (.node gPool8p61_pool61Part0144
    gPool8p61_pool61Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0149 : BasePool := (.leaf ⟨((3115, 6520,
    -6920), (8984, 365, 4388), (3112, -7580, -5741)), 1, 3, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0150 : BasePool := (.leaf ⟨((7085, -1420, 6920),
    (6796, 4045, -6128), (-1928, 9040, 3829)), 1, 3, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0151 : BasePool := (.node gPool8p61_pool61Part0149
    gPool8p61_pool61Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0152 : BasePool := (.leaf ⟨((9019, -3980, 1708),
    (4292, 7685, -4756), (580, 5020, 8635)), 1, 3, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0153 : BasePool := (.leaf ⟨((-4883, 8380, -2456), (2180,
    -1555, -9640), (-8456, -5240, -1067)), 1, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0154 : BasePool := (.node gPool8p61_pool61Part0152
    gPool8p61_pool61Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0155 : BasePool := (.node gPool8p61_pool61Part0151
    gPool8p61_pool61Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0156 : BasePool := (.node gPool8p61_pool61Part0148
    gPool8p61_pool61Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0157 : BasePool := (.node gPool8p61_pool61Part0141
    gPool8p61_pool61Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0158 : BasePool := (.leaf ⟨((-763, 9860, -1516), (7220,
    1595, 6740), (6884, -580, -7237)), 1, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0159 : BasePool := (.leaf ⟨((4907,
    -8680, 824), (8120, 4205, -4060), (3176, 2660, 9107)), 1, 3, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0160 : BasePool := (.node gPool8p61_pool61Part0158
    gPool8p61_pool61Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0161 : BasePool := (.leaf ⟨((5933,
    3080, -7444), (440, -9355, -3520), (-8044, 1760, -5683)), 1, 3, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0162 : BasePool := (.leaf ⟨((3443, 8000,
    -4924), (-5120, 5995, 6160), (7876, 400, 6157)), 1, 3, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0163 : BasePool := (.node gPool8p61_pool61Part0161
    gPool8p61_pool61Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0164 : BasePool := (.node gPool8p61_pool61Part0160
    gPool8p61_pool61Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0165 : BasePool := (.leaf ⟨((-9365, 3520, -80), (-2176,
    -5965, -7732), (-2768, -7220, 6349)), 1, 3, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0166 : BasePool := (.leaf ⟨((-8851, 2660, -3832), (2332,
    -4595, -8576), (-4040, -8480, 3445)), 1, 3, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0167 : BasePool := (.node gPool8p61_pool61Part0165
    gPool8p61_pool61Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0168 : BasePool := (.leaf ⟨((-5243, -7676, 3700), (-3476,
    5893, 7300), (-7780, 2540, -5755)), 1, 4, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0169 : BasePool := (.leaf ⟨((1141, -1088, 9880), (9440,
    -2995, -1420), (3112, 9484, 685)), 1, 4, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0170 : BasePool := (.node gPool8p61_pool61Part0168
    gPool8p61_pool61Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0171 : BasePool := (.node gPool8p61_pool61Part0167
    gPool8p61_pool61Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0172 : BasePool := (.node gPool8p61_pool61Part0164
    gPool8p61_pool61Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0173 : BasePool := (.leaf ⟨((3451, -8468, 4060), (-4060,
    2555, 8780), (-8468, -4676,
    -2555)), 1, 4, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0174 : BasePool := (.leaf ⟨((1421, -928, 9860), (4960,
    -8555, -1520), (8572, 5104,
    -755)), 1, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0175 : BasePool := (.node gPool8p61_pool61Part0173
    gPool8p61_pool61Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0176 : BasePool := (.leaf ⟨((-2797, 9596, 440), (9604,
    2803,
    -80), (-200, 400,
    -9995)), 1, 4, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0177 : BasePool := (.leaf ⟨((-2555, -8780, 4060), (-6820,
    4613, 5684), (-6860, -1316,
    -7163)), 1, 5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0178 : BasePool := (.node gPool8p61_pool61Part0176
    gPool8p61_pool61Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0179 : BasePool := (.node gPool8p61_pool61Part0175
    gPool8p61_pool61Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0180 : BasePool := (.leaf ⟨((-9275, 892, -3644), (-3700,
    -3781, 8492),
    (-620, 9220, 3835)), 1, 5, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0181 : BasePool := (.leaf ⟨((6395, -7372, 2204), (2660,
    -571, -9628), (7220,
    6740, 1595)), 1, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0182 : BasePool := (.node gPool8p61_pool61Part0180
    gPool8p61_pool61Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0183 : BasePool := (.leaf ⟨((8845, 2320, 4060), (-3760,
    8693, 3224), (-2780,
    -4376, 8557)), 1, 5, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0184 : BasePool := (.leaf ⟨((-3955, -8272, 4004), (-6160,
    5621, 5528), (-6820, -280,
    -7315)), 1, 5, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0185 : BasePool := (.node gPool8p61_pool61Part0183
    gPool8p61_pool61Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0186 : BasePool := (.node gPool8p61_pool61Part0182
    gPool8p61_pool61Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0187 : BasePool := (.node gPool8p61_pool61Part0179
    gPool8p61_pool61Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0188 : BasePool := (.node gPool8p61_pool61Part0172
    gPool8p61_pool61Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0189 : BasePool := (.node gPool8p61_pool61Part0157
    gPool8p61_pool61Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0190 : BasePool := (.leaf ⟨((3115, 3112, -8984),
    (6920, 5741, 4388), (6520, -7580, -365)), 1, 5, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0191 : BasePool := (.leaf ⟨((8645, 980, 4940), (-4060,
    7163, 5684), (-2980, -6916, 6587)), 1, 5, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0192 : BasePool := (.node gPool8p61_pool61Part0190
    gPool8p61_pool61Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0193 : BasePool := (.leaf ⟨((3245, -5044, -8008),
    (3380, 8525, -4000), (8840, -1408, 4469)), 1, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0194 : BasePool := (.leaf ⟨((-8645, 52, -5036), (-4540,
    -4411, 7748), (-2180, 8980, 3835)), 1, 6, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0195 : BasePool := (.node gPool8p61_pool61Part0193
    gPool8p61_pool61Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0196 : BasePool := (.node gPool8p61_pool61Part0192
    gPool8p61_pool61Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0197 : BasePool := (.leaf ⟨((7405, 1660, 6520),
    (-5380, 7283, 4256), (-4040, -6656, 6283)), 1, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0198 : BasePool := (.leaf ⟨((-5995, 5120, -6160),
    (-8000, -3443, 4924), (400, 7876, 6157)), 1, 6, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0199 : BasePool := (.node gPool8p61_pool61Part0197
    gPool8p61_pool61Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0200 : BasePool := (.leaf ⟨((4795, -140, -8780),
    (-8260, 3323, -4564), (2980, 9436, 1477)), 1, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0201 : BasePool := (.leaf ⟨((5485, -6488, 5284), (3080,
    -4309, -8488), (7780, 6280, -365)), 1, 6, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0202 : BasePool := (.node gPool8p61_pool61Part0200
    gPool8p61_pool61Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0203 : BasePool := (.node gPool8p61_pool61Part0199
    gPool8p61_pool61Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0204 : BasePool := (.node gPool8p61_pool61Part0196
    gPool8p61_pool61Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0205 : BasePool := (.leaf ⟨((3205,
    5212, -7916), (9260, 59, 3788), (2020, -8540, -4805)), 1, 6, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0206 : BasePool := (.leaf ⟨((-1165, 6416,
    -7588), (-1520, 7435, 6520), (9820, 1912, 109)), 1, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0207 : BasePool := (.node gPool8p61_pool61Part0205
    gPool8p61_pool61Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0208 : BasePool := (.leaf ⟨((1165, -944,
    9892), (-3280, 9365, 1280), (-9380, -3392, 781)), 1, 6, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0209 : BasePool := (.leaf ⟨((4997, -5380, 6796),
    (-4820, 4795, 7340), (-7204, -6940, -197)), 2, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0210 : BasePool := (.node gPool8p61_pool61Part0208
    gPool8p61_pool61Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0211 : BasePool := (.node gPool8p61_pool61Part0207
    gPool8p61_pool61Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0212 : BasePool := (.leaf ⟨((781, -1280,
    -9892), (3392, 9365, -944), (9380, -3280, 1165)), 2, 2, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0213 : BasePool := (.leaf ⟨((3955, 6820, -6160),
    (4004, -7315, -5528), (-8272, -280, -5621)), 2, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0214 : BasePool := (.node gPool8p61_pool61Part0212
    gPool8p61_pool61Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0215 : BasePool := (.leaf ⟨((-83, 4840, 8756),
    (7480, 5845, -3160), (-6644, 6520, -3667)), 2, 2, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0216 : BasePool := (.leaf ⟨((4619, -5200, 7192),
    (-2192, -8525, -4756), (8600, 620, -5075)), 2, 2, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0217 : BasePool := (.node gPool8p61_pool61Part0215
    gPool8p61_pool61Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0218 : BasePool := (.node gPool8p61_pool61Part0214
    gPool8p61_pool61Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0219 : BasePool := (.node gPool8p61_pool61Part0211
    gPool8p61_pool61Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0220 : BasePool := (.node gPool8p61_pool61Part0204
    gPool8p61_pool61Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0221 : BasePool := (.leaf ⟨((-9493, 1760, -2624), (-1760,
    3955, 9020), (2624, 9020, -3443)), 2, 2, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0222 : BasePool := (.leaf ⟨((563, -2320, -9716), (-4880,
    -8555, 1760), (-8716, 4640, -1613)), 2, 2, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0223 : BasePool := (.node gPool8p61_pool61Part0221
    gPool8p61_pool61Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0224 : BasePool := (.leaf ⟨((-5555, -4880, 6740), (-8144,
    1525, -5608), (1708, -8600, -4819)), 2, 3, 1,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0225 : BasePool := (.leaf ⟨((-9005, -20, -4360), (1516,
    -9395, -3088), (-4088, -3440, 8459)), 2, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0226 : BasePool := (.node gPool8p61_pool61Part0224
    gPool8p61_pool61Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0227 : BasePool := (.node gPool8p61_pool61Part0223
    gPool8p61_pool61Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0228 : BasePool := (.leaf ⟨((5515, -5720, 6080), (7064,
    -685, -7052), (4448, 8180, 3661)), 2, 3, 3,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0229 : BasePool := (.leaf ⟨((-5573, -1100, -8236), (4420,
    8005, -4060), (7036, -5900, -3973)), 2, 3, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0230 : BasePool := (.node gPool8p61_pool61Part0228
    gPool8p61_pool61Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0231 : BasePool := (.leaf ⟨((2803, -80, -9604), (-400,
    9995,
    -200), (9596, 440, 2797)), 2, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0232 : BasePool := (.leaf ⟨((-1805, 5380, 8240), (5884,
    -6125, 5288), (7888, 5800, -2059)), 2, 3, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0233 : BasePool := (.node gPool8p61_pool61Part0231
    gPool8p61_pool61Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0234 : BasePool := (.node gPool8p61_pool61Part0230
    gPool8p61_pool61Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0235 : BasePool := (.node gPool8p61_pool61Part0227
    gPool8p61_pool61Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0236 : BasePool := (.leaf ⟨((-4205, -3080, 8540), (1624,
    -9515, -2632), (8932, 280, 4499)),
    2, 3, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0237 : BasePool := (.leaf ⟨((-3277, 4640, 8236), (4640,
    -6805, 5680), (8236, 5680, 77)), 2, 3, 15,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0238 : BasePool := (.node gPool8p61_pool61Part0236
    gPool8p61_pool61Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0239 : BasePool := (.leaf ⟨((5075, 6380, 5800), (1516,
    5965,
    -7888), (-8488, 4880, 2059)), 2, 3, 16,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0240 : BasePool := (.leaf ⟨((1675, 1120, 9800), (9856,
    205,
    -1708), (-392, 9940, -1069)), 2, 3, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0241 : BasePool := (.node gPool8p61_pool61Part0239
    gPool8p61_pool61Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0242 : BasePool := (.node gPool8p61_pool61Part0238
    gPool8p61_pool61Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0243 : BasePool := (.leaf ⟨((-3445, -8320, 4360), (9376,
    -2765, 2132), (-568, 4820, 8749)), 2, 3,
    18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0244 : BasePool := (.leaf ⟨((-5573, 4420, -7036), (1100,
    -8005, -5900), (-8236, -4060, 3973)), 2, 3, 20,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0245 : BasePool := (.node gPool8p61_pool61Part0243
    gPool8p61_pool61Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0246 : BasePool := (.leaf ⟨((3917, 8000, -4556), (4960,
    -6005, -6280), (-7756, 200, -6317)), 2, 3,
    20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0247 : BasePool := (.leaf ⟨((-3149, -1760, 9332), (-832,
    9845, 1576), (-9460, -280, -3245)), 2, 3, 21,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0248 : BasePool := (.node gPool8p61_pool61Part0246
    gPool8p61_pool61Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0249 : BasePool := (.node gPool8p61_pool61Part0245
    gPool8p61_pool61Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0250 : BasePool := (.node gPool8p61_pool61Part0242
    gPool8p61_pool61Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0251 : BasePool := (.node gPool8p61_pool61Part0235
    gPool8p61_pool61Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0252 : BasePool := (.node gPool8p61_pool61Part0220
    gPool8p61_pool61Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0253 : BasePool := (.node gPool8p61_pool61Part0189
    gPool8p61_pool61Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0254 : BasePool := (.node gPool8p61_pool61Part0126
    gPool8p61_pool61Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0255 : BasePool := (.leaf ⟨((-7637, -1880, -6184),
    (5240, -7405, -4220), (-3784, -6460, 6637)), 2, 3, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0256 : BasePool := (.leaf ⟨((-2989, 7220, -6248),
    (-4148, 4915, 7664), (8600, 4880, 1525)), 2, 3, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0257 : BasePool := (.node gPool8p61_pool61Part0255
    gPool8p61_pool61Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0258 : BasePool := (.leaf ⟨((-5387, -6800,
    -4984), (8240, -2995, -4820), (1784, -6700, 7213)), 2, 3, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0259 : BasePool := (.leaf ⟨((3731, -9208,
    1180), (-9160, -3445, 2080), (-1508, -1856, -9715)), 2, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0260 : BasePool := (.node gPool8p61_pool61Part0258
    gPool8p61_pool61Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0261 : BasePool := (.node gPool8p61_pool61Part0257
    gPool8p61_pool61Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0262 : BasePool := (.leaf ⟨((2605, 4360, -8620), (-8408,
    5419, 200), (4756, 7192, 5075)), 2, 4, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0263 : BasePool := (.leaf ⟨((1421,
    -928, -9860), (4960, -8555, 1520), (-8572, -5104, -755)), 2, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0264 : BasePool := (.node gPool8p61_pool61Part0262
    gPool8p61_pool61Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0265 : BasePool := (.leaf ⟨((-8851, -2332, -4040),
    (-2660,
    -4595, 8480), (-3832, 8576, 3445)), 2, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0266 : BasePool := (.leaf ⟨((-7435, -2320, 6280), (-6128,
    -1421, -7780), (2696, -9628, -365)), 2, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0267 : BasePool := (.node gPool8p61_pool61Part0265
    gPool8p61_pool61Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0268 : BasePool := (.node gPool8p61_pool61Part0264
    gPool8p61_pool61Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0269 : BasePool := (.node gPool8p61_pool61Part0261
    gPool8p61_pool61Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0270 : BasePool := (.leaf ⟨((-2197, -5104, 8320), (-9104,
    4147, 140), (-3520, -7540, -5555)), 2, 4,
    10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0271 : BasePool := (.leaf ⟨((-3917, 7756, -4960), (-4556,
    -6317, -6280), (-8000, -200, 6005)), 2, 4, 10,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0272 : BasePool := (.node gPool8p61_pool61Part0270
    gPool8p61_pool61Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0273 : BasePool := (.leaf ⟨((7795, 1540, 6080), (-2948,
    -7661, 5720), (5536, -6248, -5515)), 2, 4,
    14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0274 : BasePool := (.leaf ⟨((-2933, -9056, 3080), (5056,
    1267, 8540), (-8120, 4060, 4205)), 2, 4, 15,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0275 : BasePool := (.node gPool8p61_pool61Part0273
    gPool8p61_pool61Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0276 : BasePool := (.node gPool8p61_pool61Part0272
    gPool8p61_pool61Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0277 : BasePool := (.leaf ⟨((2317, -5456, 8060), (5456,
    -6133, -5720), (8060, 5720, 1555)),
    2, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0278 : BasePool := (.leaf ⟨((-3541, -1912, 9160), (8600,
    -4525, 2380), (3688, 8716, 3245)), 2, 4,
    17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0279 : BasePool := (.node gPool8p61_pool61Part0277
    gPool8p61_pool61Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0280 : BasePool := (.leaf ⟨((-6061, -5452, 5800), (3700,
    4525, 8120), (-7048, 7064, -725)), 2,
    4, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0281 : BasePool := (.leaf ⟨((-4045, 6560, -6380), (-8128,
    629, 5800), (4204, 7528, 5075)), 2, 4, 21,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0282 : BasePool := (.node gPool8p61_pool61Part0280
    gPool8p61_pool61Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0283 : BasePool := (.node gPool8p61_pool61Part0279
    gPool8p61_pool61Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0284 : BasePool := (.node gPool8p61_pool61Part0276
    gPool8p61_pool61Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0285 : BasePool := (.node gPool8p61_pool61Part0269
    gPool8p61_pool61Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0286 : BasePool := (.leaf ⟨((-3973, 9164, 580), (8764,
    3973,
    -2740), (-2740,
    -580, -9605)), 2, 4, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0287 : BasePool := (.leaf ⟨((-9325, 200, -3620), (-3608,
    469, 9320), (356, 9992,
    -365)), 2, 4, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0288 : BasePool := (.node gPool8p61_pool61Part0286
    gPool8p61_pool61Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0289 : BasePool := (.leaf ⟨((-3661, -4448, -8180), (6080,
    5515, -5720), (7052,
    -7064, 685)), 4, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0290 : BasePool := (.leaf ⟨((7795, 1760, 6020), (-2752,
    9589, 760), (-5636, -2248,
    7955)), 4, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0291 : BasePool := (.node gPool8p61_pool61Part0289
    gPool8p61_pool61Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0292 : BasePool := (.node gPool8p61_pool61Part0288
    gPool8p61_pool61Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0293 : BasePool := (.leaf ⟨((-8683, -944, -4880), (3056,
    6733, -6740),
    (3920, -7340, -5555)), 4, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0294 : BasePool := (.leaf ⟨((9589, -2248, 1760), (760,
    7955,
    6020), (-2752,
    -5636, 7795)), 4, 1, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0295 : BasePool := (.node gPool8p61_pool61Part0293
    gPool8p61_pool61Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0296 : BasePool := (.leaf ⟨((4027, -8764, 2660), (-1036,
    -3323, -9380),
    (9100, 3500, -2245)), 4, 1, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0297 : BasePool := (.leaf ⟨((-8435, -2980, -4480), (3292,
    3731, -8680),
    (4256, -8792, -2165)), 4, 1, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0298 : BasePool := (.node gPool8p61_pool61Part0296
    gPool8p61_pool61Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0299 : BasePool := (.node gPool8p61_pool61Part0295
    gPool8p61_pool61Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0300 : BasePool := (.node gPool8p61_pool61Part0292
    gPool8p61_pool61Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0301 : BasePool := (.leaf ⟨((9019, -1708, 3980),
    (-580, 8635, 5020), (-4292, -4756, 7685)), 4, 1, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0302 : BasePool := (.leaf ⟨((-43, 760, 9976), (6040,
    7955, -580), (-7976, 6020, -493)), 4, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0303 : BasePool := (.node gPool8p61_pool61Part0301
    gPool8p61_pool61Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0304 : BasePool := (.leaf ⟨((2059, -5800, -7888), (8488,
    5075, -1516), (4880, -6380, 5965)), 4, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0305 : BasePool := (.leaf ⟨((77, 5680, 8236), (5680,
    -6805,
    4640), (8236, 4640, -3277)), 4, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0306 : BasePool := (.node gPool8p61_pool61Part0304
    gPool8p61_pool61Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0307 : BasePool := (.node gPool8p61_pool61Part0303
    gPool8p61_pool61Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0308 : BasePool := (.leaf ⟨((-7021, -3080, -6428),
    (-2072, 9515, -2296), (6820, -280, -7315)), 4, 2, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0309 : BasePool := (.leaf ⟨((4309, 3080, -8488),
    (-6488, -5485, -5284), (-6280, 7780, -365)), 4, 2, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0310 : BasePool := (.node gPool8p61_pool61Part0308
    gPool8p61_pool61Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0311 : BasePool := (.leaf ⟨((1019, 8980,
    -4292), (8708, 1285, 4756), (4820, -4220, -7685)), 4, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0312 : BasePool := (.leaf ⟨((-7675, 5380, -3500),
    (-5524, -8315, -668), (-3268, 1420, 9349)), 4, 3, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0313 : BasePool := (.node gPool8p61_pool61Part0311
    gPool8p61_pool61Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0314 : BasePool := (.node gPool8p61_pool61Part0310
    gPool8p61_pool61Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0315 : BasePool := (.node gPool8p61_pool61Part0307
    gPool8p61_pool61Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0316 : BasePool := (.node gPool8p61_pool61Part0300
    gPool8p61_pool61Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0317 : BasePool := (.node gPool8p61_pool61Part0285
    gPool8p61_pool61Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0318 : BasePool := (.leaf ⟨((3307, -1120, -9376), (-4640,
    -8845, -580), (-8224, 4540, -3443)), 4, 3, 3,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0319 : BasePool := (.leaf ⟨((5677, 200, -8236), (-6520,
    -6005, -4640), (-5036, 8000, -3277)), 4, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0320 : BasePool := (.node gPool8p61_pool61Part0318
    gPool8p61_pool61Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0321 : BasePool := (.leaf ⟨((955, 7220, 6860), (-8324,
    -3205, 4532), (5468, -6140, 5701)), 4, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0322 : BasePool := (.leaf ⟨((6643, 5840, 4676), (-7280,
    3605, 5840), (1724, -7280, 6643)), 4, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0323 : BasePool := (.node gPool8p61_pool61Part0321
    gPool8p61_pool61Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0324 : BasePool := (.node gPool8p61_pool61Part0320
    gPool8p61_pool61Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0325 : BasePool := (.leaf ⟨((-3277, -4640, 8236), (-4640,
    -6805, -5680), (8236, -5680, 77)), 4, 3,
    12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0326 : BasePool := (.leaf ⟨((1301, -4640, -8768), (32,
    8845,
    -4676), (9920, 580, 1165)), 4, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0327 : BasePool := (.node gPool8p61_pool61Part0325
    gPool8p61_pool61Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0328 : BasePool := (.leaf ⟨((8557, -4060, 3224), (-2780,
    -8845, -3760), (4376, 2320, -8693)), 4, 3, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0329 : BasePool := (.leaf ⟨((4309, -6280, 6488), (8488,
    365,
    -5284), (3080, 7780, 5485)), 4, 3, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0330 : BasePool := (.node gPool8p61_pool61Part0328
    gPool8p61_pool61Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0331 : BasePool := (.node gPool8p61_pool61Part0327
    gPool8p61_pool61Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0332 : BasePool := (.node gPool8p61_pool61Part0324
    gPool8p61_pool61Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0333 : BasePool := (.leaf ⟨((-9965, 680, -580), (56,
    6955,
    7192), (892, 7160, -6931)), 4, 3,
    21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0334 : BasePool := (.leaf ⟨((-1715, -2320, -9580),
    (-4336,
    -8555, 2848), (-8852, 4640, 461)), 4, 3, 22,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0335 : BasePool := (.node gPool8p61_pool61Part0333
    gPool8p61_pool61Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0336 : BasePool := (.leaf ⟨((2827, 4880, 8264), (-5680,
    7795, -2660), (-7736, -3940, 4973)), 4, 3,
    22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0337 : BasePool := (.leaf ⟨((7085, -6920, 1420), (-7064,
    -6955, 1352), (52, -1960, -9811)), 4, 3, 24,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0338 : BasePool := (.node gPool8p61_pool61Part0336
    gPool8p61_pool61Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0339 : BasePool := (.node gPool8p61_pool61Part0335
    gPool8p61_pool61Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0340 : BasePool := (.leaf ⟨((-8645, -3748, -3364), (1460,
    -8261, 5452), (-4820, 4220,
    7685)), 4, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0341 : BasePool := (.leaf ⟨((755, -4220, 9040), (-7300,
    -6413, -2384), (6800, -6416,
    -3563)), 4, 5, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0342 : BasePool := (.node gPool8p61_pool61Part0340
    gPool8p61_pool61Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0343 : BasePool := (.leaf ⟨((-5365, -3632, 7624), (-2320,
    -8051, -5468), (8120,
    -4700, 3475)), 4, 5, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0344 : BasePool := (.leaf ⟨((2605, 620, -9640), (2540,
    -9677, 64), (-9320, -2464,
    -2677)), 4, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0345 : BasePool := (.node gPool8p61_pool61Part0343
    gPool8p61_pool61Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0346 : BasePool := (.node gPool8p61_pool61Part0342
    gPool8p61_pool61Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0347 : BasePool := (.node gPool8p61_pool61Part0339
    gPool8p61_pool61Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0348 : BasePool := (.node gPool8p61_pool61Part0332
    gPool8p61_pool61Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0349 : BasePool := (.leaf ⟨((2245, -9100, 3500), (8260,
    -133, -5644), (5180, 4156, 7483)), 4, 5, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0350 : BasePool := (.leaf ⟨((5365, 6728, -5104), (-7480,
    979,
    -6572), (-3920, 7340, 5555)), 4, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0351 : BasePool := (.node gPool8p61_pool61Part0349
    gPool8p61_pool61Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0352 : BasePool := (.leaf ⟨((-755, 9920, -1060), (8800,
    1163,
    4616), (4700, -584, -8813)), 4, 6, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0353 : BasePool := (.leaf ⟨((-7015, -6670, 2530), (230,
    3335, 9430),
    (-7130, 6670, -2185)), 2, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0354 : BasePool := (.node gPool8p61_pool61Part0352
    gPool8p61_pool61Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0355 : BasePool := (.node gPool8p61_pool61Part0351
    gPool8p61_pool61Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0356 : BasePool := (.leaf ⟨((-7015, -2530, 6670), (7130,
    -2185, 6670), (-230, 9430, 3335)), 2, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0357 : BasePool := (.leaf ⟨((-4393, 7130, -5474), (6026,
    -2185,
    -7682), (-6670, -6670, -3335)), 2, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0358 : BasePool := (.node gPool8p61_pool61Part0356
    gPool8p61_pool61Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0359 : BasePool := (.leaf ⟨((-8075, -5600, 1880), (-1120,
    -1675, -9800), (5800, -8120, 725)), 2, 0, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0360 : BasePool := (.leaf ⟨((-873, 1890, -9786), (1386,
    -9705,
    -1998), (-9870, -1530, 585)), 0, 3, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0361 : BasePool := (.node gPool8p61_pool61Part0359
    gPool8p61_pool61Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0362 : BasePool := (.node gPool8p61_pool61Part0358
    gPool8p61_pool61Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0363 : BasePool := (.node gPool8p61_pool61Part0355
    gPool8p61_pool61Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0364 : BasePool := (.leaf ⟨((4235, -4480,
    7880), (-5120, 5995, 6160), (-7480, -6640, 245)), 1, 0, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0365 : BasePool := (.leaf ⟨((4165, -8780, -2380),
    (3980, -595, 9160), (-8180, -4760, 3245)), 2, 0, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0366 : BasePool := (.node gPool8p61_pool61Part0364
    gPool8p61_pool61Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0367 : BasePool := (.leaf ⟨((5075, 7880, -3500),
    (5800, -6125, -5380), (-6380, 700, -7675)), 2, 0, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0368 : BasePool := (.leaf ⟨((-4805, -8540, -2020),
    (-4060, 4205, -8120), (7780, -3080, -5485)), 2, 0, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0369 : BasePool := (.node gPool8p61_pool61Part0367
    gPool8p61_pool61Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0370 : BasePool := (.node gPool8p61_pool61Part0366
    gPool8p61_pool61Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0371 : BasePool := (.leaf ⟨((-6345,
    -7470, 2010), (4122, -1065, 9054), (-6546, 6570, 3753)), 0, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0372 : BasePool := (.leaf ⟨((5751, 2430,
    -7818), (6390, -7305, 2430), (-5118, -6390, -5751)), 0, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0373 : BasePool := (.node gPool8p61_pool61Part0371
    gPool8p61_pool61Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0374 : BasePool := (.leaf ⟨((5655,
    2610, 7830), (1674, -9657, 2010), (8082, 174, -5895)), 0, 4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0375 : BasePool := (.leaf ⟨((-855, 8910,
    -4470), (2790, 4521, 8478), (9570, -522, -2871)), 0, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0376 : BasePool := (.node gPool8p61_pool61Part0374
    gPool8p61_pool61Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0377 : BasePool := (.node gPool8p61_pool61Part0373
    gPool8p61_pool61Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0378 : BasePool := (.node gPool8p61_pool61Part0370
    gPool8p61_pool61Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0379 : BasePool := (.node gPool8p61_pool61Part0363
    gPool8p61_pool61Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0380 : BasePool := (.node gPool8p61_pool61Part0348
    gPool8p61_pool61Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0381 : BasePool := (.node gPool8p61_pool61Part0317
    gPool8p61_pool61Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0382 : BasePool := (.leaf ⟨((7545, -1926, 6282), (2610,
    9657, -174), (-6030, 1770, 7785)),
    0, 5, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0383 : BasePool := (.leaf ⟨((3255, 1890, 9270), (-8550,
    -3609, 3738), (4050, -9138, 441)), 0, 5,
    23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0384 : BasePool := (.node gPool8p61_pool61Part0382
    gPool8p61_pool61Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0385 : BasePool := (.leaf ⟨((585, -9786, 1998), (-9870,
    -873, -1386), (1530, -1890, -9705)), 0,
    6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0386 : BasePool := (.leaf ⟨((-7545, -4014, 5202), (-6390,
    6327, -4386), (-1530, -6630, -7335)), 0, 6,
    14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0387 : BasePool := (.node gPool8p61_pool61Part0385
    gPool8p61_pool61Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0388 : BasePool := (.node gPool8p61_pool61Part0384
    gPool8p61_pool61Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0389 : BasePool := (.leaf ⟨((4525, -8120, 3700), (7064,
    725,
    -7048), (5452, 5800,
    6061)), 1, 2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0390 : BasePool := (.leaf ⟨((-1715, 9580, 2320), (1684,
    2605, -9512), (-9712, -1240,
    -2059)), 1, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0391 : BasePool := (.node gPool8p61_pool61Part0389
    gPool8p61_pool61Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0392 : BasePool := (.leaf ⟨((5435, -8380, -580), (-7444,
    -5125, 4292), (-3892,
    -1900, -9019)), 1, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0393 : BasePool := (.leaf ⟨((-1229, 8620, -4928), (428,
    -4915, -8704), (-9920,
    -1280, 235)), 1, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0394 : BasePool := (.node gPool8p61_pool61Part0392
    gPool8p61_pool61Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0395 : BasePool := (.node gPool8p61_pool61Part0391
    gPool8p61_pool61Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0396 : BasePool := (.node gPool8p61_pool61Part0388
    gPool8p61_pool61Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0397 : BasePool := (.leaf ⟨((1421, -928, 9860), (-8320,
    -5515, 680), (5372, -8296, -1555)), 1, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0398 : BasePool := (.leaf ⟨((2797, -2696, 9220), (3304,
    -8747,
    -3560), (9020, 4040, -1555)), 1, 4, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0399 : BasePool := (.node gPool8p61_pool61Part0397
    gPool8p61_pool61Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0400 : BasePool := (.leaf ⟨((5075, -8584, 812), (3880,
    3115,
    8680), (-7700, -4088, 4909)), 1, 6, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0401 : BasePool := (.leaf ⟨((965, 3476, 9332), (-4220,
    8635,
    -2780),
    (-9020, -3668, 2299)), 1, 6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0402 : BasePool := (.node gPool8p61_pool61Part0400
    gPool8p61_pool61Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0403 : BasePool := (.node gPool8p61_pool61Part0399
    gPool8p61_pool61Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0404 : BasePool := (.leaf ⟨((-3245, -9464, 52), (-5720,
    2005, 7960), (-7540, 2552, -6061)), 1, 6, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0405 : BasePool := (.leaf ⟨((-773, 9940, 836), (-1660,
    -955,
    9820), (9836, 620, 1723)), 2, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0406 : BasePool := (.node gPool8p61_pool61Part0404
    gPool8p61_pool61Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0407 : BasePool := (.leaf ⟨((-6643, 7280, -1724), (-5840,
    -3605,
    7280), (4676, 5840, 6643)), 2, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0408 : BasePool := (.leaf ⟨((-6149, -620, 7868), (-7132,
    -3835, -5876),
    (3380, -9220, 1915)), 2, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0409 : BasePool := (.node gPool8p61_pool61Part0407
    gPool8p61_pool61Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0410 : BasePool := (.node gPool8p61_pool61Part0406
    gPool8p61_pool61Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0411 : BasePool := (.node gPool8p61_pool61Part0403
    gPool8p61_pool61Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0412 : BasePool := (.node gPool8p61_pool61Part0396
    gPool8p61_pool61Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0413 : BasePool := (.leaf ⟨((-7435, -6280,
    2320), (-2696, -365, -9628), (6128, -7780, -1421)), 2, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0414 : BasePool := (.leaf ⟨((-5125, -5380,
    6700), (-596, 8005, 5972), (-8572, 2660, -4421)), 2, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0415 : BasePool := (.node gPool8p61_pool61Part0413
    gPool8p61_pool61Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0416 : BasePool := (.leaf ⟨((7405,
    -4220, 5240), (-4, -7795, -6272), (6728, 4640, -5771)), 2, 2, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0417 : BasePool := (.leaf ⟨((7685, 4220,
    -4820), (-4756, -1285, -8708), (-4292, 8980, 1019)), 2, 2, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0418 : BasePool := (.node gPool8p61_pool61Part0416
    gPool8p61_pool61Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0419 : BasePool := (.node gPool8p61_pool61Part0415
    gPool8p61_pool61Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0420 : BasePool := (.leaf ⟨((-3725, 8380, -4000), (836,
    4595, 8848), (9248, 2960, -2411)), 2, 2, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0421 : BasePool := (.leaf ⟨((6125, -5380, 5800), (6724,
    7405, -232), (-4168, 4040, 8149)), 2, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0422 : BasePool := (.node gPool8p61_pool61Part0420
    gPool8p61_pool61Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0423 : BasePool := (.leaf ⟨((-1525, -9880, 400), (1256,
    -595, -9908), (9808, -1460, 1331)), 2, 3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0424 : BasePool := (.leaf ⟨((-6131, -1340, -7792), (4292,
    -8845, -1856), (-6640, -4480, 5995)), 2, 3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0425 : BasePool := (.node gPool8p61_pool61Part0423
    gPool8p61_pool61Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0426 : BasePool := (.node gPool8p61_pool61Part0422
    gPool8p61_pool61Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0427 : BasePool := (.node gPool8p61_pool61Part0419
    gPool8p61_pool61Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0428 : BasePool := (.leaf ⟨((7315, 6520, -2020), (-5624,
    7435, 3632), (3868, -1520, 9101)), 2, 3,
    15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0429 : BasePool := (.leaf ⟨((8435, -5380, -80), (-1796,
    -2675, -9472), (5072, 8000, -3221)), 2, 3, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0430 : BasePool := (.node gPool8p61_pool61Part0428
    gPool8p61_pool61Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0431 : BasePool := (.leaf ⟨((-2555, 2020, -9460), (-1396,
    9605, 2428), (9572, 1940, -2171)), 2, 3,
    19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0432 : BasePool := (.leaf ⟨((5435, 3620, -7580), (-6356,
    7675, -892), (5492, 5300, 6469)), 2, 3, 22,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0433 : BasePool := (.node gPool8p61_pool61Part0431
    gPool8p61_pool61Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0434 : BasePool := (.node gPool8p61_pool61Part0430
    gPool8p61_pool61Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0435 : BasePool := (.leaf ⟨((2411, -8848, 4000), (2960,
    4595, 8380), (-9248, -836, 3725)),
    2, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0436 : BasePool := (.leaf ⟨((-1421, 9628, -2320), (7780,
    -365, -6280), (-6128, -2696, -7435)), 2,
    4, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0437 : BasePool := (.node gPool8p61_pool61Part0435
    gPool8p61_pool61Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0438 : BasePool := (.leaf ⟨((4147, 5104, -7540), (-304,
    -8203, -5720), (-9100, 2600, -3245)),
    2, 4, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0439 : BasePool := (.leaf ⟨((-4019, -7792, 4820), (-3440,
    -3595, -8680), (8492, -5144, -1235)), 4,
    1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0440 : BasePool := (.node gPool8p61_pool61Part0438
    gPool8p61_pool61Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0441 : BasePool := (.node gPool8p61_pool61Part0437
    gPool8p61_pool61Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0442 : BasePool := (.node gPool8p61_pool61Part0434
    gPool8p61_pool61Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0443 : BasePool := (.node gPool8p61_pool61Part0427
    gPool8p61_pool61Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0444 : BasePool := (.node gPool8p61_pool61Part0412
    gPool8p61_pool61Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0445 : BasePool := (.leaf ⟨((-5653, 496, -8240), (7504,
    -3853,
    -5380), (-3440, -9220, 1805)), 4, 1, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0446 : BasePool := (.leaf ⟨((-1675, -5600, -8120),
    (-8512,
    -3341,
    4060), (-4984, 7588, -4205)), 4, 1, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0447 : BasePool := (.node gPool8p61_pool61Part0445
    gPool8p61_pool61Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0448 : BasePool := (.leaf ⟨((4019, -8660, 2992), (-1492,
    2605, 9544), (-9040, -4280, -245)), 4, 2, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0449 : BasePool := (.leaf ⟨((-2285, -5380, 8120), (-9596,
    2675, -928), (-1672, -8000, -5771)), 4, 2, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0450 : BasePool := (.node gPool8p61_pool61Part0448
    gPool8p61_pool61Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0451 : BasePool := (.node gPool8p61_pool61Part0447
    gPool8p61_pool61Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0452 : BasePool := (.leaf ⟨((-4205, -1624,
    -8932), (-8680, -2165, 4480), (-2660, 9632, -499)), 4, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0453 : BasePool := (.leaf ⟨((5755, -6700, 4700),
    (8060, 3643, -4676), (1420, 6476, 7493)), 4, 5, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0454 : BasePool := (.node gPool8p61_pool61Part0452
    gPool8p61_pool61Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0455 : BasePool := (.leaf ⟨((4045, 3980, 8240),
    (-6380, 7685, -580), (-6560, -5020, 5645)), 4, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0456 : BasePool := (.leaf ⟨((-9495, 1770, 2610), (2850,
    8361, 4698), (-1350, 5202, -8439)), 0, 5, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0457 : BasePool := (.node gPool8p61_pool61Part0455
    gPool8p61_pool61Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0458 : BasePool := (.node gPool8p61_pool61Part0454
    gPool8p61_pool61Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0459 : BasePool := (.node gPool8p61_pool61Part0451
    gPool8p61_pool61Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0460 : BasePool := (.leaf ⟨((8075,
    -3968, -4376), (5600, 7501, 3532), (1880, -5300, 8275)), 4, 6, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0461 : BasePool := (.leaf ⟨((9715, 2320,
    -580), (1856, -8845, -4292), (-1508, 4060, -9019)), 2, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0462 : BasePool := (.node gPool8p61_pool61Part0460
    gPool8p61_pool61Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0463 : BasePool := (.leaf ⟨((1817, 1610,
    -9706), (-2806, 9545, 1058), (9430, 2530, 2185)), 1, 3, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0464 : BasePool := (.leaf ⟨((3245, -9460, 280),
    (-6860, -2555, -6820), (6520, 2020, -7315)), 2, 0, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0465 : BasePool := (.node gPool8p61_pool61Part0463
    gPool8p61_pool61Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0466 : BasePool := (.node gPool8p61_pool61Part0462
    gPool8p61_pool61Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0467 : BasePool := (.leaf ⟨((4045,
    -8240, 3980), (6560, 5645, 5020), (-6380, 580, 7685)), 2, 0, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0468 : BasePool := (.leaf ⟨((9139, -980,
    -3952), (4052, 1235, 9064), (-400, -9880, 1525)), 2, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0469 : BasePool := (.node gPool8p61_pool61Part0467
    gPool8p61_pool61Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0470 : BasePool := (.leaf ⟨((6355,
    -1940, -7480), (-5972, -7379, -3160), (-4904, 6472, -5845)), 2, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0471 : BasePool := (.leaf ⟨((-6085,
    5180, -6020), (-532, 7301, 6820), (7924, 4468, -4165)), 2, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0472 : BasePool := (.node gPool8p61_pool61Part0470
    gPool8p61_pool61Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0473 : BasePool := (.node gPool8p61_pool61Part0469
    gPool8p61_pool61Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0474 : BasePool := (.node gPool8p61_pool61Part0466
    gPool8p61_pool61Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0475 : BasePool := (.node gPool8p61_pool61Part0459
    gPool8p61_pool61Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0476 : BasePool := (.leaf ⟨((2885, 20, 9580), (4388,
    8891,
    -1340), (-8516, 4588, 2555)), 2, 4, 19,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0477 : BasePool := (.leaf ⟨((-4499, -280, -8932), (2632,
    9515, -1624), (8540, -3080, -4205)), 4, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0478 : BasePool := (.node gPool8p61_pool61Part0476
    gPool8p61_pool61Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0479 : BasePool := (.leaf ⟨((9845, -1240, 1280), (1240,
    -395, -9920), (1280, 9920, -235)), 1, 0, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0480 : BasePool := (.leaf ⟨((1525, -7664, -6248), (-4880,
    4915, -7220), (8600, 4148, -2989)), 1, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0481 : BasePool := (.node gPool8p61_pool61Part0479
    gPool8p61_pool61Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0482 : BasePool := (.node gPool8p61_pool61Part0478
    gPool8p61_pool61Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0483 : BasePool := (.leaf ⟨((-3245, -9400, 1100), (-9160,
    2827, -2864), (2380, -1936, -9523)), 4,
    5, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0484 : BasePool := (.leaf ⟨((-6061, -7540, 2552), (52,
    -3245, -9464), (7960, -5720, 2005)), 1, 2, 8,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0485 : BasePool := (.node gPool8p61_pool61Part0483
    gPool8p61_pool61Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0486 : BasePool := (.leaf ⟨((-5645, 5020, -6560), (-6244,
    -7795, -592), (-5408, 3760, 7531)), 1, 2,
    13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0487 : BasePool := (.leaf ⟨((-133, -8260, -5644), (9100,
    2245, -3500), (4156, -5180, 7483)), 1, 2, 13,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0488 : BasePool := (.node gPool8p61_pool61Part0486
    gPool8p61_pool61Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0489 : BasePool := (.node gPool8p61_pool61Part0485
    gPool8p61_pool61Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0490 : BasePool := (.node gPool8p61_pool61Part0482
    gPool8p61_pool61Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0491 : BasePool := (.leaf ⟨((5299, -7700, 3568), (-8468,
    -5075, 1624), (560, -3880,
    -9205)), 1, 3, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0492 : BasePool := (.leaf ⟨((-9995, -440, -80), (328,
    -8429,
    5380), (-304, 5372, 8435)),
    1, 4, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0493 : BasePool := (.node gPool8p61_pool61Part0491
    gPool8p61_pool61Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0494 : BasePool := (.leaf ⟨((9779, 1900, 928), (1172,
    -8525,
    5104), (1760, -4880, -8555)),
    4, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0495 : BasePool := (.leaf ⟨((-5555, 3520, 7540), (4880,
    -5965, 6380), (6740, 7220, 1595)), 1, 0, 22,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0496 : BasePool := (.node gPool8p61_pool61Part0494
    gPool8p61_pool61Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0497 : BasePool := (.node gPool8p61_pool61Part0493
    gPool8p61_pool61Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0498 : BasePool := (.leaf ⟨((-4885, 8480, -2080), (2080,
    3445, 9160), (8480, 4040, -3445)),
    1, 0, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0499 : BasePool := (.leaf ⟨((-6955, -4360, -5720),
    (-7160,
    3445, 6080), (-680, 8320, -5515)), 2, 0,
    13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0500 : BasePool := (.node gPool8p61_pool61Part0498
    gPool8p61_pool61Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0501 : BasePool := (.leaf ⟨((-9369, 1890, -2958), (-3510,
    -5145, 7830), (-42, 8370, 5481)), 0,
    3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0502 : BasePool := (.leaf ⟨((5075, -3880, 7700), (5800,
    -5075, -6380), (6380, 7700, -325)), 1, 0, 19,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0503 : BasePool := (.node gPool8p61_pool61Part0501
    gPool8p61_pool61Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0504 : BasePool := (.node gPool8p61_pool61Part0500
    gPool8p61_pool61Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0505 : BasePool := (.node gPool8p61_pool61Part0497
    gPool8p61_pool61Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0506 : BasePool := (.node gPool8p61_pool61Part0490
    gPool8p61_pool61Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0507 : BasePool := (.node gPool8p61_pool61Part0475
    gPool8p61_pool61Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0508 : BasePool := (.node gPool8p61_pool61Part0444
    gPool8p61_pool61Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0509 : BasePool := (.node gPool8p61_pool61Part0381
    gPool8p61_pool61Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p61_pool61Part0510 : BasePool := (.node gPool8p61_pool61Part0254
    gPool8p61_pool61Part0509)

/-- Generated certificate root. -/
noncomputable def pool61 : BasePool := gPool8p61_pool61Part0510

theorem pool61_ok : poolValid 23 29 dirs23 dirs29 pool61 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
