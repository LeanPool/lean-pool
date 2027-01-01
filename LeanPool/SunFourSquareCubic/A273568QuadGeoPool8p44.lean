/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p44 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool44` for the quad geo pool8p44 case. -/
noncomputable abbrev gPool8p44_pool44Part0000 : BasePool := (.leaf ⟨((-3703, 4646, 8050), (1610,
    8855, -4370), (-9154, -322, -4025)), 2, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0001 : BasePool := (.leaf ⟨((1127, 2530, 9614), (-9614,
    -2185,
    1702), (2530, -9430, 2185)), 3, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0002 : BasePool := (.node gPool8p44_pool44Part0000
    gPool8p44_pool44Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0003 : BasePool := (.leaf ⟨((-8119, -230, -5842), (5750,
    1495,
    -8050), (1058, -9890, -1081)), 3, 2, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0004 : BasePool := (.leaf ⟨((-2185, 6670, 7130), (-7682,
    3335,
    -5474), (-6026, -6670, 4393)), 3, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0005 : BasePool := (.node gPool8p44_pool44Part0003
    gPool8p44_pool44Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0006 : BasePool := (.node gPool8p44_pool44Part0002
    gPool8p44_pool44Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0007 : BasePool := (.leaf ⟨((7337, 5566, 3910),
    (-6670, 7015, 2530), (-1334, -4462, 8855)), 4, 1, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0008 : BasePool := (.leaf ⟨((-8119, -1058, -5750),
    (5842, -1081, -8050), (230, -9890, 1495)), 4, 4, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0009 : BasePool := (.node gPool8p44_pool44Part0007
    gPool8p44_pool44Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0010 : BasePool := (.leaf ⟨((-5415, 3870, 7470),
    (-6930, 2985, -6570), (-4770, -8730, 1065)), 0, 0, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0011 : BasePool := (.leaf ⟨((5075, 3500, 7880),
    (6380, -7675, -700), (5800, 5380, -6125)), 1, 0, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0012 : BasePool := (.node gPool8p44_pool44Part0010
    gPool8p44_pool44Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0013 : BasePool := (.node gPool8p44_pool44Part0009
    gPool8p44_pool44Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0014 : BasePool := (.node gPool8p44_pool44Part0006
    gPool8p44_pool44Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0015 : BasePool := (.leaf ⟨((5995, -8000, -400), (8000,
    6005, -200), (400, -200, 9995)), 2, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0016 : BasePool := (.leaf ⟨((-595,
    9880, 1460), (-8680, -1235, 4820), (4940, -980, 8645)), 3, 0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0017 : BasePool := (.node gPool8p44_pool44Part0015
    gPool8p44_pool44Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0018 : BasePool := (.leaf ⟨((3725,
    -8380, -4000), (-7900, -5125, 3380), (-4880, 1900, -8525)), 1, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0019 : BasePool := (.leaf ⟨((1595,
    9860, -580), (-9860, 1555, -680), (-580, 680, 9965)), 1, 0, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0020 : BasePool := (.node gPool8p44_pool44Part0018
    gPool8p44_pool44Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0021 : BasePool := (.node gPool8p44_pool44Part0017
    gPool8p44_pool44Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0022 : BasePool := (.leaf ⟨((2605, -620, 9640), (-8980,
    -3835, 2180), (3560, -9220, -1555)), 1, 0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0023 : BasePool := (.leaf ⟨((755, -7300, -6800), (4700,
    -5755, 6700), (-8800, -3700, 2995)), 2, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0024 : BasePool := (.node gPool8p44_pool44Part0022
    gPool8p44_pool44Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0025 : BasePool := (.leaf ⟨((-9605, -2780, -340), (-2020,
    6035, 7720), (-1940, 7480, -6355)), 2, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0026 : BasePool := (.leaf ⟨((2555, -9460, 2020), (6860,
    3245, 6520), (-6820, -280, 7315)), 2, 0, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0027 : BasePool := (.node gPool8p44_pool44Part0025
    gPool8p44_pool44Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0028 : BasePool := (.node gPool8p44_pool44Part0024
    gPool8p44_pool44Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0029 : BasePool := (.node gPool8p44_pool44Part0021
    gPool8p44_pool44Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0030 : BasePool := (.node gPool8p44_pool44Part0014
    gPool8p44_pool44Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0031 : BasePool := (.leaf ⟨((2605, 9580, -1240), (8620,
    -2885, -4180), (-4360, 20, -9005)),
    2, 0, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0032 : BasePool := (.leaf ⟨((4205, 8120, -4060), (-8680,
    2285, -4420), (-2660, 5380, 8005)), 1, 0,
    3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0033 : BasePool := (.node gPool8p44_pool44Part0031
    gPool8p44_pool44Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0034 : BasePool := (.leaf ⟨((-4165, 8180, 3980), (2380,
    -3245, 9160), (8780, 4760, -595)), 1, 0,
    11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0035 : BasePool := (.leaf ⟨((2995, 3700, 8800), (-6700,
    -5755, 4700), (6800, -7300, 755)), 1, 0, 13,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0036 : BasePool := (.node gPool8p44_pool44Part0034
    gPool8p44_pool44Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0037 : BasePool := (.node gPool8p44_pool44Part0033
    gPool8p44_pool44Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0038 : BasePool := (.leaf ⟨((4165, 6820, -6020), (-9020,
    3955, -1760), (1180, 6160, 7795)),
    1, 0, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0039 : BasePool := (.leaf ⟨((3205, -7220, -6140), (-8620,
    -4915, 1280), (-3940, 4880, -7795)), 1,
    0, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0040 : BasePool := (.node gPool8p44_pool44Part0038
    gPool8p44_pool44Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0041 : BasePool := (.leaf ⟨((8845, 2320, 4060), (-1120,
    9485, -2980), (-4540, 2180, 8645)),
    1, 0, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0042 : BasePool := (.leaf ⟨((1715, -9580, 2320), (8780,
    2555, 4060), (-4480, 1340, 8845)), 2, 0,
    18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0043 : BasePool := (.node gPool8p44_pool44Part0041
    gPool8p44_pool44Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0044 : BasePool := (.node gPool8p44_pool44Part0040
    gPool8p44_pool44Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0045 : BasePool := (.node gPool8p44_pool44Part0037
    gPool8p44_pool44Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0046 : BasePool := (.leaf ⟨((-9005, -4180, 1240), (20,
    -2885, -9580), (4360,
    -8620, 2605)), 3, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0047 : BasePool := (.leaf ⟨((1805, -2780, -9440), (-5380,
    -8315, 1420), (-8240,
    4820, -2995)), 4, 0, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0048 : BasePool := (.node gPool8p44_pool44Part0046
    gPool8p44_pool44Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0049 : BasePool := (.leaf ⟨((9395, 2080, 2740), (2320,
    -9715, -580), (2540,
    1180, -9605)), 4, 0, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0050 : BasePool := (.leaf ⟨((-2439, -9570, 1602), (-8490,
    1305, -5130), (4698,
    -2610, -8439)), 0, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0051 : BasePool := (.node gPool8p44_pool44Part0049
    gPool8p44_pool44Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0052 : BasePool := (.node gPool8p44_pool44Part0048
    gPool8p44_pool44Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0053 : BasePool := (.leaf ⟨((4455, -8730, 2010), (-1602,
    -2985,
    -9414), (8814, 3870, -2727)), 0, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0054 : BasePool := (.leaf ⟨((-4953, -4950, -7146), (4446,
    5625,
    -6978), (7470, -6630, -585)), 0, 3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0055 : BasePool := (.node gPool8p44_pool44Part0053
    gPool8p44_pool44Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0056 : BasePool := (.leaf ⟨((9657, 2610, 174), (1674,
    -5655,
    -8082), (-2010, 7830, -5895)), 0, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0057 : BasePool := (.leaf ⟨((1257, -8910, 4374), (4374,
    4455, 7818),
    (-8910, 930, 4455)), 0, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0058 : BasePool := (.node gPool8p44_pool44Part0056
    gPool8p44_pool44Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0059 : BasePool := (.node gPool8p44_pool44Part0055
    gPool8p44_pool44Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0060 : BasePool := (.node gPool8p44_pool44Part0052
    gPool8p44_pool44Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0061 : BasePool := (.node gPool8p44_pool44Part0045
    gPool8p44_pool44Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0062 : BasePool := (.node gPool8p44_pool44Part0030
    gPool8p44_pool44Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0063 : BasePool := (.leaf ⟨((-279,
    9222, 3870), (6222, -2871, 7290), (7830, 2610, -5655)), 0, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0064 : BasePool := (.leaf ⟨((-9705, -1998,
    -1386), (1530, -585, -9870), (1890, -9786, 873)), 0, 6, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0065 : BasePool := (.node gPool8p44_pool44Part0063
    gPool8p44_pool44Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0066 : BasePool := (.leaf ⟨((-5515,
    6080, 5720), (8320, 3445, 4360), (680, 7160, -6955)), 1, 0, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0067 : BasePool := (.leaf ⟨((-4525, 8600,
    -2380), (8120, 5075, 2900), (3700, -620, -9275)), 1, 0, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0068 : BasePool := (.node gPool8p44_pool44Part0066
    gPool8p44_pool44Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0069 : BasePool := (.node gPool8p44_pool44Part0065
    gPool8p44_pool44Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0070 : BasePool := (.leaf ⟨((-595, -9160, -3980), (4760,
    3245, -8180), (8780, -2380, 4165)), 2, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0071 : BasePool := (.leaf ⟨((1595, -9860, -580), (1060,
    755,
    -9920), (9820, 1520, 1165)), 3, 0, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0072 : BasePool := (.node gPool8p44_pool44Part0070
    gPool8p44_pool44Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0073 : BasePool := (.leaf ⟨((-7785, -3630, -5130),
    (-5034,
    -1287, 8550), (-3762, 9234, -825)), 0, 1, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0074 : BasePool := (.leaf ⟨((855, -8910, 4470), (-8406,
    1767, 5130), (-5358, -4194, -7335)), 0, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0075 : BasePool := (.node gPool8p44_pool44Part0073
    gPool8p44_pool44Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0076 : BasePool := (.node gPool8p44_pool44Part0072
    gPool8p44_pool44Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0077 : BasePool := (.node gPool8p44_pool44Part0069
    gPool8p44_pool44Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0078 : BasePool := (.leaf ⟨((-1929, -5922, 7830), (-378,
    -7929, -6090), (9810, -1470, 1305)), 0, 1,
    11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0079 : BasePool := (.leaf ⟨((9705, 1890, 1530), (1386,
    873,
    -9870), (-1998, 9786, 585)), 0, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0080 : BasePool := (.node gPool8p44_pool44Part0078
    gPool8p44_pool44Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0081 : BasePool := (.leaf ⟨((-3465, 6330, 6930), (-4386,
    -7623, 4770), (8298, -1386, 5415)), 0, 1, 18,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0082 : BasePool := (.leaf ⟨((-5625, -8250, 630), (-2334,
    2313, 9450), (-7938, 5166, -3225)), 0, 1, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0083 : BasePool := (.node gPool8p44_pool44Part0081
    gPool8p44_pool44Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0084 : BasePool := (.node gPool8p44_pool44Part0080
    gPool8p44_pool44Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0085 : BasePool := (.leaf ⟨((-1305, 9570, 2610), (7302,
    -855, 6786), (6714, 2790, -6873)), 0, 2, 1,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0086 : BasePool := (.leaf ⟨((3177, 6630, 6786), (-8814,
    -585, 4698), (3510, -7470, 5655)), 0, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0087 : BasePool := (.node gPool8p44_pool44Part0085
    gPool8p44_pool44Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0088 : BasePool := (.leaf ⟨((2439, -8490, -4698), (-9570,
    -1305, -2610), (1602, 5130, -8439)), 0, 2, 7,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0089 : BasePool := (.leaf ⟨((6087, 6030, 5166), (7434,
    -6615, -1038), (2790, 4470, -8505)), 0, 2, 15,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0090 : BasePool := (.node gPool8p44_pool44Part0088
    gPool8p44_pool44Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0091 : BasePool := (.node gPool8p44_pool44Part0087
    gPool8p44_pool44Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0092 : BasePool := (.node gPool8p44_pool44Part0084
    gPool8p44_pool44Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0093 : BasePool := (.node gPool8p44_pool44Part0077
    gPool8p44_pool44Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0094 : BasePool := (.leaf ⟨((6009, 990, 7938), (-7830,
    -1305, 6090), (1638,
    -9870, -9)), 0, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0095 : BasePool := (.leaf ⟨((7065, -1470, 6930), (2982,
    9495, -1026), (-6426, 2790,
    7143)), 0, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0096 : BasePool := (.node gPool8p44_pool44Part0094
    gPool8p44_pool44Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0097 : BasePool := (.leaf ⟨((-903, -9810, -1746), (-3654,
    -1305, 9222), (-9270,
    1470, -3465)), 0, 3, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0098 : BasePool := (.leaf ⟨((-5751, -5250, -6282),
    (-3930,
    8505, -3510), (7182,
    450, -6951)), 0, 3, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0099 : BasePool := (.node gPool8p44_pool44Part0097
    gPool8p44_pool44Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0100 : BasePool := (.node gPool8p44_pool44Part0096
    gPool8p44_pool44Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0101 : BasePool := (.leaf ⟨((4599, -8550, 2418), (8370,
    3255,
    -4410), (2982, 4050, 8649)), 0, 3, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0102 : BasePool := (.leaf ⟨((6009, 1638, 7830), (-7938,
    9,
    6090),
    (990, -9870, 1305)), 0, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0103 : BasePool := (.node gPool8p44_pool44Part0101
    gPool8p44_pool44Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0104 : BasePool := (.leaf ⟨((-8841, -4662, 450), (3762,
    -7641, -5250),
    (2790, -4470, 8505)), 0, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0105 : BasePool := (.leaf ⟨((-729, -9978, -90), (-9678,
    729,
    -2430), (2430,
    -90, -9705)), 0, 4, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0106 : BasePool := (.node gPool8p44_pool44Part0104
    gPool8p44_pool44Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0107 : BasePool := (.node gPool8p44_pool44Part0103
    gPool8p44_pool44Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0108 : BasePool := (.node gPool8p44_pool44Part0100
    gPool8p44_pool44Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0109 : BasePool := (.leaf ⟨((-4887, -2034, -8490),
    (-8730,
    1065, 4770), (-66, 9738, -2295)), 0, 4, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0110 : BasePool := (.leaf ⟨((1305, 8730, -4710), (-2610,
    -4281,
    -8658), (-9570, 2358, 1719)), 0, 5, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0111 : BasePool := (.node gPool8p44_pool44Part0109
    gPool8p44_pool44Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0112 : BasePool := (.leaf ⟨((5625, 8274, -18), (-8250,
    5607,
    -774), (-630, 450, 9975)), 0, 5, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0113 : BasePool := (.leaf ⟨((8505, 1902, 4914), (-3930,
    8505, 3510),
    (-3510, -4914, 7977)), 0, 6, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0114 : BasePool := (.node gPool8p44_pool44Part0112
    gPool8p44_pool44Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0115 : BasePool := (.node gPool8p44_pool44Part0111
    gPool8p44_pool44Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0116 : BasePool := (.leaf ⟨((5415, -8298, -1386), (-6930,
    -3465, -6330), (4770, 4386, -7623)), 0, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0117 : BasePool := (.leaf ⟨((1305, -6966, -7062), (-2610,
    -7113, 6534), (-9570, 990, -2745)), 0, 6, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0118 : BasePool := (.node gPool8p44_pool44Part0116
    gPool8p44_pool44Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0119 : BasePool := (.leaf ⟨((-2985, 8334, -4662),
    (-6570, -5337, -5334), (-6930, 1470, 7065)), 0, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0120 : BasePool := (.leaf ⟨((-7315, -2020, -6520),
    (6820, -2555, -6860), (-280, -9460, 3245)), 1, 0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0121 : BasePool := (.node gPool8p44_pool44Part0119
    gPool8p44_pool44Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0122 : BasePool := (.node gPool8p44_pool44Part0118
    gPool8p44_pool44Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0123 : BasePool := (.node gPool8p44_pool44Part0115
    gPool8p44_pool44Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0124 : BasePool := (.node gPool8p44_pool44Part0108
    gPool8p44_pool44Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0125 : BasePool := (.node gPool8p44_pool44Part0093
    gPool8p44_pool44Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0126 : BasePool := (.node gPool8p44_pool44Part0062
    gPool8p44_pool44Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0127 : BasePool := (.leaf ⟨((3205, -8620, -3940), (-7220,
    -4915, 4880), (-6140, 1280, -7795)), 4,
    0, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0128 : BasePool := (.leaf ⟨((3245, 9460, 280), (6860,
    -2555,
    6820), (6520, -2020, -7315)), 4, 0, 8,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0129 : BasePool := (.node gPool8p44_pool44Part0127
    gPool8p44_pool44Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0130 : BasePool := (.leaf ⟨((9485, 2980, 1120), (-2180,
    8645, -4540), (-2320, 4060, 8845)), 4, 0,
    13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0131 : BasePool := (.leaf ⟨((-5645, -5020, 6560), (580,
    7685, 6380), (-8240, 3980, -4045)), 4, 0, 16,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0132 : BasePool := (.node gPool8p44_pool44Part0130
    gPool8p44_pool44Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0133 : BasePool := (.node gPool8p44_pool44Part0129
    gPool8p44_pool44Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0134 : BasePool := (.leaf ⟨((297, -8154, -5790), (-2610,
    -5655, 7830), (-9654, 1278,
    -2295)), 0, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0135 : BasePool := (.leaf ⟨((2361, 9198, -3150), (9702,
    -2439, 150), (-630, -3090,
    -9495)), 0, 1, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0136 : BasePool := (.node gPool8p44_pool44Part0134
    gPool8p44_pool44Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0137 : BasePool := (.leaf ⟨((3225, -9450, -630), (5166,
    2313, -8250), (7938, 2334,
    5625)), 0, 1, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0138 : BasePool := (.leaf ⟨((-153, 9846, -1770), (7470,
    -1065, -6570), (-6654, -1422,
    -7335)), 0, 1, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0139 : BasePool := (.node gPool8p44_pool44Part0137
    gPool8p44_pool44Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0140 : BasePool := (.node gPool8p44_pool44Part0136
    gPool8p44_pool44Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0141 : BasePool := (.node gPool8p44_pool44Part0133
    gPool8p44_pool44Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0142 : BasePool := (.leaf ⟨((1575, -8370, -5250), (-5562,
    -5145,
    6534), (-8166, 1890, -5463)), 0, 2, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0143 : BasePool := (.leaf ⟨((-6873, -2790, -6714), (6786,
    855,
    -7302), (2610, -9570, 1305)), 0, 2, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0144 : BasePool := (.node gPool8p44_pool44Part0142
    gPool8p44_pool44Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0145 : BasePool := (.leaf ⟨((-8439, -5130, -1602), (2610,
    -1305, -9570), (4698, -8490, 2439)), 0, 2, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0146 : BasePool := (.leaf ⟨((3063, -8910, -3366), (3366,
    -2295, 9138), (-8910, -3930, 2295)), 0, 2, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0147 : BasePool := (.node gPool8p44_pool44Part0145
    gPool8p44_pool44Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0148 : BasePool := (.node gPool8p44_pool44Part0144
    gPool8p44_pool44Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0149 : BasePool := (.leaf ⟨((1575, -9870,
    -450), (822, 585, -9954), (9846, 1530, 903)), 0, 2, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0150 : BasePool := (.leaf ⟨((-2361, 630, -9702),
    (-3150, -9495, 150), (-9198, 3090, 2439)), 0, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0151 : BasePool := (.node gPool8p44_pool44Part0149
    gPool8p44_pool44Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0152 : BasePool := (.leaf ⟨((1929, -9810, 378),
    (-7830, -1305, 6090), (-5922, -1470, -7929)), 0, 3, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0153 : BasePool := (.leaf ⟨((-153, -9846, -1770),
    (-7470, -1065, 6570), (-6654, 1422, -7335)), 0, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0154 : BasePool := (.node gPool8p44_pool44Part0152
    gPool8p44_pool44Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0155 : BasePool := (.node gPool8p44_pool44Part0151
    gPool8p44_pool44Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0156 : BasePool := (.node gPool8p44_pool44Part0148
    gPool8p44_pool44Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0157 : BasePool := (.node gPool8p44_pool44Part0141
    gPool8p44_pool44Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0158 : BasePool := (.leaf ⟨((7785, 1770, 6030), (174,
    -9657,
    2610), (6282, -1926, -7545)), 0, 4, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0159 : BasePool := (.leaf ⟨((-6615, 7434, -1038), (6030,
    6087, 5166), (4470, 2790, -8505)), 0, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0160 : BasePool := (.node gPool8p44_pool44Part0158
    gPool8p44_pool44Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0161 : BasePool := (.leaf ⟨((2745, 8250, -4950), (-9570,
    2871, -522), (990, 4878, 8679)), 0, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0162 : BasePool := (.leaf ⟨((-1305,
    9222, -3654), (1470, -3465, -9270), (-9810, -1746, -903)), 0, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0163 : BasePool := (.node gPool8p44_pool44Part0161
    gPool8p44_pool44Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0164 : BasePool := (.node gPool8p44_pool44Part0160
    gPool8p44_pool44Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0165 : BasePool := (.leaf ⟨((-825, 9234, 3762), (-8550,
    1287, -5034), (-5130, -3630, 7785)), 0, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0166 : BasePool := (.leaf ⟨((-2295, 8490, 4770), (-9330,
    -3321, 1422), (2790, -4122, 8679)), 0, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0167 : BasePool := (.node gPool8p44_pool44Part0165
    gPool8p44_pool44Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0168 : BasePool := (.leaf ⟨((2745, 7062, 6534), (9570,
    -1305, -2610), (-990, 6966, -7113)), 0, 6, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0169 : BasePool := (.leaf ⟨((-8775, -4806, -42), (-3150,
    5817, -7506), (3630, -6570, -6615)), 0, 6, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0170 : BasePool := (.node gPool8p44_pool44Part0168
    gPool8p44_pool44Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0171 : BasePool := (.node gPool8p44_pool44Part0167
    gPool8p44_pool44Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0172 : BasePool := (.node gPool8p44_pool44Part0164
    gPool8p44_pool44Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0173 : BasePool := (.leaf ⟨((-2985, 9306, 2142), (6930,
    567,
    7194), (6570, 3630, -6615)), 0, 6, 14,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0174 : BasePool := (.leaf ⟨((903, 3654, 9270), (-9810,
    -1305, 1470), (1746, -9222, 3465)), 0, 1, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0175 : BasePool := (.node gPool8p44_pool44Part0173
    gPool8p44_pool44Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0176 : BasePool := (.leaf ⟨((825, -8550, -5130), (-1026,
    -5193, 8490), (-9918, -174, -1305)), 0, 1, 22,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0177 : BasePool := (.leaf ⟨((1575, 8370, -5250), (6282,
    3255, 7074), (7626, -4410, -4743)), 0, 3, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0178 : BasePool := (.node gPool8p44_pool44Part0176
    gPool8p44_pool44Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0179 : BasePool := (.node gPool8p44_pool44Part0175
    gPool8p44_pool44Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0180 : BasePool := (.leaf ⟨((-9225, -3714, 1098), (-150,
    3177, 9486), (-3870, 8730, -2985)), 0, 5,
    3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0181 : BasePool := (.leaf ⟨((-4455, 8814, 1602), (2010,
    2727, -9414), (-8730, -3870, -2985)), 0, 5, 13,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0182 : BasePool := (.node gPool8p44_pool44Part0180
    gPool8p44_pool44Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0183 : BasePool := (.leaf ⟨((-6615, -3078, -6846), (6030,
    3255, -7290), (4470, -8946, -297)), 0, 6,
    2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0184 : BasePool := (.leaf ⟨((-8845, -4060, -2320),
    (-4388,
    5491, 7120), (-1616, 7312, -6635)), 1, 1, 1,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0185 : BasePool := (.node gPool8p44_pool44Part0183
    gPool8p44_pool44Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0186 : BasePool := (.node gPool8p44_pool44Part0182
    gPool8p44_pool44Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0187 : BasePool := (.node gPool8p44_pool44Part0179
    gPool8p44_pool44Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0188 : BasePool := (.node gPool8p44_pool44Part0172
    gPool8p44_pool44Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0189 : BasePool := (.node gPool8p44_pool44Part0157
    gPool8p44_pool44Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0190 : BasePool := (.leaf ⟨((-2989, 4148, 8600), (7220,
    -4915, 4880),
    (6248, 7664, -1525)), 1, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0191 : BasePool := (.leaf ⟨((5491, -6212, -5600), (-6460,
    -7405, 1880),
    (-5312, 2584, -8075)), 1, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0192 : BasePool := (.node gPool8p44_pool44Part0190
    gPool8p44_pool44Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0193 : BasePool := (.leaf ⟨((6667, -5744, -4760), (944,
    -5683,
    8180), (-7400, -5900, -3245)), 1, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0194 : BasePool := (.leaf ⟨((-6899, 7168, 1060), (-1280,
    235,
    -9920), (-7132, -6976, 755)), 1, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0195 : BasePool := (.node gPool8p44_pool44Part0193
    gPool8p44_pool44Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0196 : BasePool := (.node gPool8p44_pool44Part0192
    gPool8p44_pool44Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0197 : BasePool := (.leaf ⟨((5971, 6328, -4940),
    (3880, 3115, 8680), (7028, -7096, -595)), 1, 1, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0198 : BasePool := (.leaf ⟨((781, -3392, -9380), (-1280,
    -9365, 3280), (-9892, 944, -1165)), 1, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0199 : BasePool := (.node gPool8p44_pool44Part0197
    gPool8p44_pool44Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0200 : BasePool := (.leaf ⟨((2285, -4420, -8680),
    (3268, -8051, 4960), (-9176, -3968, -395)), 1, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0201 : BasePool := (.leaf ⟨((-1805, -8240, 5380),
    (7888, 2059, 5800), (-5884, 5288, 6125)), 1, 1, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0202 : BasePool := (.node gPool8p44_pool44Part0200
    gPool8p44_pool44Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0203 : BasePool := (.node gPool8p44_pool44Part0199
    gPool8p44_pool44Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0204 : BasePool := (.node gPool8p44_pool44Part0196
    gPool8p44_pool44Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0205 : BasePool := (.leaf ⟨((-5419, 8408, 200), (-4360,
    -2605, -8620), (-7192, -4756, 5075)), 1, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0206 : BasePool := (.leaf ⟨((1291, -8912, 4360), (9040,
    -755, -4220), (4088, 4484, 7955)), 1, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0207 : BasePool := (.node gPool8p44_pool44Part0205
    gPool8p44_pool44Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0208 : BasePool := (.leaf ⟨((-4619, -2192, -8600), (5200,
    -8525, -620), (-7192, -4756, 5075)), 1, 1, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0209 : BasePool := (.leaf ⟨((-2797, 6404, 7160), (9404,
    3347, 680), (-1960, 6920, -6955)), 1, 1, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0210 : BasePool := (.node gPool8p44_pool44Part0208
    gPool8p44_pool44Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0211 : BasePool := (.node gPool8p44_pool44Part0207
    gPool8p44_pool44Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0212 : BasePool := (.leaf ⟨((-5515, -8320, 680), (-928,
    1421, 9860), (-8296, 5372, -1555)), 1, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0213 : BasePool := (.leaf ⟨((3835, 8980, -2180), (-7748,
    4411, 4540), (5036, -52, 8645)), 1, 1, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0214 : BasePool := (.node gPool8p44_pool44Part0212
    gPool8p44_pool44Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0215 : BasePool := (.leaf ⟨((-2995, 9440, -1420), (-1088,
    1141, 9880), (9484, 3112, 685)), 1, 1, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0216 : BasePool := (.leaf ⟨((517, 9820, -1844), (7540,
    -1595, -6380), (-6556, -1060, -7483)), 1, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0217 : BasePool := (.node gPool8p44_pool44Part0215
    gPool8p44_pool44Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0218 : BasePool := (.node gPool8p44_pool44Part0214
    gPool8p44_pool44Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0219 : BasePool := (.node gPool8p44_pool44Part0211
    gPool8p44_pool44Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0220 : BasePool := (.node gPool8p44_pool44Part0204
    gPool8p44_pool44Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0221 : BasePool := (.leaf ⟨((-6283, -6520, 4256), (4040,
    -7405, -5380), (6656, -1660,
    7283)), 1, 2, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0222 : BasePool := (.leaf ⟨((-8525, -4880, 1900), (-304,
    4085, 9128), (-5228, 7720, -3629)),
    1, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0223 : BasePool := (.node gPool8p44_pool44Part0221
    gPool8p44_pool44Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0224 : BasePool := (.leaf ⟨((6931, 5800, -4292), (-5608,
    8075, 1856), (4540, 1120, 8845)),
    1, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0225 : BasePool := (.leaf ⟨((5555, -8320, 140), (8224,
    5515,
    1432), (-1268, -680, 9901)), 1, 2, 12,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0226 : BasePool := (.node gPool8p44_pool44Part0224
    gPool8p44_pool44Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0227 : BasePool := (.node gPool8p44_pool44Part0223
    gPool8p44_pool44Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0228 : BasePool := (.leaf ⟨((7571, 5720, -3172), (-728,
    -4085, -9104), (-6500, 7120,
    -2675)), 1, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0229 : BasePool := (.leaf ⟨((3629, 980, 9272), (5972,
    -7885,
    -1504), (7160, 6080,
    -3445)), 1, 2, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0230 : BasePool := (.node gPool8p44_pool44Part0228
    gPool8p44_pool44Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0231 : BasePool := (.leaf ⟨((-7955, -5180, 3160), (3004,
    1165, 9472), (-5272,
    8480, 629)), 1, 2, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0232 : BasePool := (.leaf ⟨((-9965, 580, -680), (-196,
    -8845, -4672), (-872, -4640,
    8821)), 1, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0233 : BasePool := (.node gPool8p44_pool44Part0231
    gPool8p44_pool44Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0234 : BasePool := (.node gPool8p44_pool44Part0230
    gPool8p44_pool44Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0235 : BasePool := (.node gPool8p44_pool44Part0227
    gPool8p44_pool44Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0236 : BasePool := (.leaf ⟨((-2699, 5320, 8032), (8968,
    4435, 76),
    (-3520, 7220, -5965)), 1, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0237 : BasePool := (.leaf ⟨((-7237, -6700, -1684), (3620,
    -5755, 7340),
    (-5884, 4700, 6587)), 1, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0238 : BasePool := (.node gPool8p44_pool44Part0236
    gPool8p44_pool44Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0239 : BasePool := (.leaf ⟨((1555, 7480, 6460), (9656,
    245,
    -2608),
    (-2108, 6640, -7181)), 1, 3, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0240 : BasePool := (.leaf ⟨((-5611, 7280, -3952), (-6448,
    -6835, -3436),
    (-5200, 620, 8525)), 1, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0241 : BasePool := (.node gPool8p44_pool44Part0239
    gPool8p44_pool44Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0242 : BasePool := (.node gPool8p44_pool44Part0238
    gPool8p44_pool44Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0243 : BasePool := (.leaf ⟨((-1453, 9800, -1396), (-7720,
    -2005, -6040), (-6196, 200, 7853)), 1, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0244 : BasePool := (.leaf ⟨((9811, 1960, 52), (-1352,
    6955,
    -7064), (-1420, 6920, 7085)), 1, 3, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0245 : BasePool := (.node gPool8p44_pool44Part0243
    gPool8p44_pool44Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0246 : BasePool := (.leaf ⟨((-1363, 8120, 5684), (-9800,
    -245, -2000), (-1484, -5840, 7987)), 1, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0247 : BasePool := (.leaf ⟨((-1709, 6712, -7220), (-4840,
    -6955, -5320), (-8588, 2584, 4435)), 1, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0248 : BasePool := (.node gPool8p44_pool44Part0246
    gPool8p44_pool44Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0249 : BasePool := (.node gPool8p44_pool44Part0245
    gPool8p44_pool44Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0250 : BasePool := (.node gPool8p44_pool44Part0242
    gPool8p44_pool44Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0251 : BasePool := (.node gPool8p44_pool44Part0235
    gPool8p44_pool44Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0252 : BasePool := (.node gPool8p44_pool44Part0220
    gPool8p44_pool44Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0253 : BasePool := (.node gPool8p44_pool44Part0189
    gPool8p44_pool44Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0254 : BasePool := (.node gPool8p44_pool44Part0126
    gPool8p44_pool44Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0255 : BasePool := (.leaf ⟨((-7435, -6520, 1520), (1912,
    109, 9820), (-6416, 7588, 1165)), 1, 4, 4,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0256 : BasePool := (.leaf ⟨((-6125, 5800, 5380), (-5288,
    2059, -8240), (-5884, -7888, 1805)), 1, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0257 : BasePool := (.node gPool8p44_pool44Part0255
    gPool8p44_pool44Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0258 : BasePool := (.leaf ⟨((-1211, 9748, 1900), (5380,
    -965, 8380), (8348, 2036, -5125)), 1, 4, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0259 : BasePool := (.leaf ⟨((-1421, 9628, 2320), (7780,
    -365, 6280), (6128, 2696, -7435)), 1, 4, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0260 : BasePool := (.node gPool8p44_pool44Part0258
    gPool8p44_pool44Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0261 : BasePool := (.node gPool8p44_pool44Part0257
    gPool8p44_pool44Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0262 : BasePool := (.leaf ⟨((4619, -7192, -5200), (-8600,
    -5075, -620), (-2192, 4756, -8525)), 1,
    4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0263 : BasePool := (.leaf ⟨((-493, -9976, -580), (-7976,
    43,
    6040), (-6020, 760, -7955)), 1, 4, 13,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0264 : BasePool := (.node gPool8p44_pool44Part0262
    gPool8p44_pool44Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0265 : BasePool := (.leaf ⟨((-4843, 7424, 4640), (8576,
    2957, 4220), (1760, 6020, -7795)), 1, 4, 15,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0266 : BasePool := (.leaf ⟨((-2629, -6028, -7540), (700,
    7675, -6380), (9628, -2204, -1595)), 1, 4, 17,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0267 : BasePool := (.node gPool8p44_pool44Part0265
    gPool8p44_pool44Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0268 : BasePool := (.node gPool8p44_pool44Part0264
    gPool8p44_pool44Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0269 : BasePool := (.node gPool8p44_pool44Part0261
    gPool8p44_pool44Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0270 : BasePool := (.leaf ⟨((-6349, -7168, 2900), (-5600,
    1675, -8120), (5332, -6776,
    -5075)), 1, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0271 : BasePool := (.leaf ⟨((-5165, -6380, -5720), (748,
    -6989, 7120), (-8536, 3248,
    4085)), 1, 4, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0272 : BasePool := (.node gPool8p44_pool44Part0270
    gPool8p44_pool44Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0273 : BasePool := (.leaf ⟨((-7685, 580, -6380), (6388,
    -59,
    -7700), (-484, -9988,
    -325)), 1, 4, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0274 : BasePool := (.leaf ⟨((4147, 1504, 8980), (6496,
    -7403, -1760), (6380, 6560,
    -4045)), 1, 4, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0275 : BasePool := (.node gPool8p44_pool44Part0273
    gPool8p44_pool44Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0276 : BasePool := (.node gPool8p44_pool44Part0272
    gPool8p44_pool44Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0277 : BasePool := (.leaf ⟨((4045, -6560, -6380), (-1760,
    -7403, 6496),
    (-8980, -1504, -4147)), 1, 5, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0278 : BasePool := (.leaf ⟨((-3445, 8480, 4040), (-6080,
    1267, -7844),
    (-7160, -5156, 4717)), 1, 5, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0279 : BasePool := (.node gPool8p44_pool44Part0277
    gPool8p44_pool44Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0280 : BasePool := (.leaf ⟨((-4595, 8848, -836), (-2960,
    -2411,
    -9248), (-8380, -4000, 3725)), 1, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0281 : BasePool := (.leaf ⟨((-9365, -2768, 2176), (80,
    -6349,
    -7732), (3520, -7220, 5965)), 1, 5, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0282 : BasePool := (.node gPool8p44_pool44Part0280
    gPool8p44_pool44Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0283 : BasePool := (.node gPool8p44_pool44Part0279
    gPool8p44_pool44Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0284 : BasePool := (.node gPool8p44_pool44Part0276
    gPool8p44_pool44Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0285 : BasePool := (.node gPool8p44_pool44Part0269
    gPool8p44_pool44Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0286 : BasePool := (.leaf ⟨((-3115,
    9272, -2104), (1880, 2771, 9428), (9320, 2540, -2605)), 1, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0287 : BasePool := (.leaf ⟨((5845, -7016,
    -4088), (-8120, -5075, -2900), (-40, 5012, -8659)), 1, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0288 : BasePool := (.node gPool8p44_pool44Part0286
    gPool8p44_pool44Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0289 : BasePool := (.leaf ⟨((-2605,
    -9496, 1772), (6920, -3115, -6520), (6740, -472, 7379)), 1, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0290 : BasePool := (.leaf ⟨((8005, 4420,
    4060), (-1100, -5573, 8236), (5900, -7036, -3973)), 1, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0291 : BasePool := (.node gPool8p44_pool44Part0289
    gPool8p44_pool44Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0292 : BasePool := (.node gPool8p44_pool44Part0288
    gPool8p44_pool44Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0293 : BasePool := (.leaf ⟨((5845, -7784, -2312), (-7880,
    -6125, 700), (-1960, 1412, -9709)), 1, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0294 : BasePool := (.leaf ⟨((-4085, -728, -9104), (5720,
    7571, -3172), (7120, -6500, -2675)), 1, 5, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0295 : BasePool := (.node gPool8p44_pool44Part0293
    gPool8p44_pool44Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0296 : BasePool := (.leaf ⟨((-2555, -8516, 4588), (9580,
    -2885, -20), (1340, 4388, 8891)), 1, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0297 : BasePool := (.leaf ⟨((1595, 9860, -580), (-7220,
    763,
    -6884), (-6740, 1516, 7237)), 1, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0298 : BasePool := (.node gPool8p44_pool44Part0296
    gPool8p44_pool44Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0299 : BasePool := (.node gPool8p44_pool44Part0295
    gPool8p44_pool44Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0300 : BasePool := (.node gPool8p44_pool44Part0292
    gPool8p44_pool44Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0301 : BasePool := (.leaf ⟨((5165, 3476, 7832), (-4180,
    9005, -1240), (-7480, -2632, 6101)), 1, 6,
    5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0302 : BasePool := (.leaf ⟨((-755, -9764, -2048), (9820,
    -365, -1880), (1760, -2152, 9611)), 1, 6, 7,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0303 : BasePool := (.node gPool8p44_pool44Part0301
    gPool8p44_pool44Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0304 : BasePool := (.leaf ⟨((5165, -1144, 8492), (-7480,
    4235, 5120), (-4180, -8992, 1331)), 1, 6,
    11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0305 : BasePool := (.leaf ⟨((4085, -8848, 2264), (-4880,
    -4211, -7652), (7720, 2020, -6035)), 1, 6, 12,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0306 : BasePool := (.node gPool8p44_pool44Part0304
    gPool8p44_pool44Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0307 : BasePool := (.node gPool8p44_pool44Part0303
    gPool8p44_pool44Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0308 : BasePool := (.leaf ⟨((-2765, 4672, 8404), (-8320,
    3221, -4528), (-4820, -8240, 2995)),
    1, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0309 : BasePool := (.leaf ⟨((-9485, -3164, 352), (2980,
    -8435, 4480), (-1120, 4352, 8939)), 1, 6,
    13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0310 : BasePool := (.node gPool8p44_pool44Part0308
    gPool8p44_pool44Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0311 : BasePool := (.leaf ⟨((1235, 9836, 1352), (-980,
    -1235, 9880), (9880, -1352, 811)), 1, 6,
    15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0312 : BasePool := (.leaf ⟨((-3115, 9368, -1624), (-5320,
    -301, 8468), (7880, 3500, 5075)), 1, 6, 17,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0313 : BasePool := (.node gPool8p44_pool44Part0311
    gPool8p44_pool44Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0314 : BasePool := (.node gPool8p44_pool44Part0310
    gPool8p44_pool44Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0315 : BasePool := (.node gPool8p44_pool44Part0307
    gPool8p44_pool44Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0316 : BasePool := (.node gPool8p44_pool44Part0300
    gPool8p44_pool44Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0317 : BasePool := (.node gPool8p44_pool44Part0285
    gPool8p44_pool44Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0318 : BasePool := (.leaf ⟨((5555, 3920, 7340), (-4880,
    8683, -944),
    (-6740, -3056, 6733)), 1, 6, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0319 : BasePool := (.leaf ⟨((-2245, -8260, 5180), (9100,
    133, 4156),
    (-3500, 5644, 7483)), 1, 6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0320 : BasePool := (.node gPool8p44_pool44Part0318
    gPool8p44_pool44Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0321 : BasePool := (.leaf ⟨((-365, -8984, -4388), (-6520,
    -3115,
    6920), (-7580, 3112, -5741)), 1, 6, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0322 : BasePool := (.leaf ⟨((-4085, 7720, 4880), (-9128,
    -3629,
    -1900), (304, -5228, 8525)), 2, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0323 : BasePool := (.node gPool8p44_pool44Part0321
    gPool8p44_pool44Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0324 : BasePool := (.node gPool8p44_pool44Part0320
    gPool8p44_pool44Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0325 : BasePool := (.leaf ⟨((-8723, -764, -4840),
    (-2236, -8173, 5320), (-4360, 5720, 6955)), 2, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0326 : BasePool := (.leaf ⟨((307, -7424, -6700), (3776,
    6293, -6800), (9260, -2320, 2995)), 2, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0327 : BasePool := (.node gPool8p44_pool44Part0325
    gPool8p44_pool44Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0328 : BasePool := (.leaf ⟨((7213, 4984, 4820), (-1784,
    -5387, 8240), (6700, -6800, -2995)), 2, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0329 : BasePool := (.leaf ⟨((139, -9848, 1760), (4040,
    -1555,
    -9020), (9152, 836, 3955)), 2, 1, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0330 : BasePool := (.node gPool8p44_pool44Part0328
    gPool8p44_pool44Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0331 : BasePool := (.node gPool8p44_pool44Part0327
    gPool8p44_pool44Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0332 : BasePool := (.node gPool8p44_pool44Part0324
    gPool8p44_pool44Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0333 : BasePool := (.leaf ⟨((1555, -9860,
    680), (-5372, -1421, -8320), (8296, 928, -5515)), 2, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0334 : BasePool := (.leaf ⟨((9541, -812, 2900),
    (-1540, -9595, 2380), (2588, -2716, -9275)), 2, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0335 : BasePool := (.node gPool8p44_pool44Part0333
    gPool8p44_pool44Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0336 : BasePool := (.leaf ⟨((-6355, -6040,
    -4820), (2488, 4309, -8680), (7316, -6712, -1235)), 2, 1, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0337 : BasePool := (.leaf ⟨((-6293, -7424,
    -2320), (-6976, 6707, -2540), (3440, 20, -9395)), 2, 1, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0338 : BasePool := (.node gPool8p44_pool44Part0336
    gPool8p44_pool44Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0339 : BasePool := (.node gPool8p44_pool44Part0335
    gPool8p44_pool44Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0340 : BasePool := (.leaf ⟨((-1421, 8320, 5372), (-928,
    -5515, 8296), (9860, 680, 1555)), 2, 2, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0341 : BasePool := (.leaf ⟨((-5845,
    8120, 40), (-7016, -5075, 5012), (4088, 2900, 8659)), 2, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0342 : BasePool := (.node gPool8p44_pool44Part0340
    gPool8p44_pool44Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0343 : BasePool := (.leaf ⟨((2387,
    7880, -5684), (-40, -5845, -8120), (-9716, 1960, -1363)), 2, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0344 : BasePool := (.leaf ⟨((5075, 8120,
    -2900), (-6776, 1675, -7168), (-5332, 5600, 6349)), 2, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0345 : BasePool := (.node gPool8p44_pool44Part0343
    gPool8p44_pool44Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0346 : BasePool := (.node gPool8p44_pool44Part0342
    gPool8p44_pool44Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0347 : BasePool := (.node gPool8p44_pool44Part0339
    gPool8p44_pool44Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0348 : BasePool := (.node gPool8p44_pool44Part0332
    gPool8p44_pool44Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0349 : BasePool := (.leaf ⟨((7675, 5380, 3500), (4684,
    -965,
    -8788), (-4388, 8380, -3259)), 2, 2, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0350 : BasePool := (.leaf ⟨((-6443, 6280, 4376), (3560,
    -2605, 8980), (6776, 7340, -557)), 2, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0351 : BasePool := (.node gPool8p44_pool44Part0349
    gPool8p44_pool44Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0352 : BasePool := (.leaf ⟨((2059, -4880, -8488), (7888,
    5965, -1516), (5800, -6380, 5075)), 2, 2, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0353 : BasePool := (.leaf ⟨((-4165, 9020, 1180), (724,
    -965,
    9932), (9068, 4220, -251)), 2, 2, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0354 : BasePool := (.node gPool8p44_pool44Part0352
    gPool8p44_pool44Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0355 : BasePool := (.node gPool8p44_pool44Part0351
    gPool8p44_pool44Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0356 : BasePool := (.leaf ⟨((-5125, -5620, -6500), (-284,
    7675, -6412), (8588, -3100, -4091)), 2, 2, 22,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0357 : BasePool := (.leaf ⟨((-8173, -5320, 2236), (-5720,
    6955, -4360), (764, -4840, -8723)), 2, 2, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0358 : BasePool := (.node gPool8p44_pool44Part0356
    gPool8p44_pool44Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0359 : BasePool := (.leaf ⟨((-6989, -6860, 2048), (-5452,
    3245, -7736), (4640, -6520, -6005)), 2, 2, 22,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0360 : BasePool := (.leaf ⟨((-2797, -1960, -9404), (7160,
    -6955, -680), (-6404, -6920, 3347)), 2, 3, 5,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0361 : BasePool := (.node gPool8p44_pool44Part0359
    gPool8p44_pool44Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0362 : BasePool := (.node gPool8p44_pool44Part0358
    gPool8p44_pool44Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0363 : BasePool := (.node gPool8p44_pool44Part0355
    gPool8p44_pool44Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0364 : BasePool := (.leaf ⟨((1163, 9920, -584), (8800,
    -755,
    4700), (4616, -1060,
    -8813)), 2, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0365 : BasePool := (.leaf ⟨((-2675, 5380, 8000), (9596,
    2285, 1672), (-928, 8120, -5771)),
    2, 3, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0366 : BasePool := (.node gPool8p44_pool44Part0364
    gPool8p44_pool44Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0367 : BasePool := (.leaf ⟨((-9715, -2020, -1280),
    (-2204,
    5485, 8072), (-928, 8120,
    -5771)), 2, 3, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0368 : BasePool := (.leaf ⟨((-6349, -4960, 5932), (-2432,
    -6005, -7624), (7340, -6280,
    2605)), 2, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0369 : BasePool := (.node gPool8p44_pool44Part0367
    gPool8p44_pool44Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0370 : BasePool := (.node gPool8p44_pool44Part0366
    gPool8p44_pool44Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0371 : BasePool := (.leaf ⟨((4973, -8680, -164), (-6040,
    -3595, 7120),
    (-6236, -3440, -7027)), 2, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0372 : BasePool := (.leaf ⟨((-8909, -3500, 2912), (812,
    5075, 8584),
    (-4480, 7880, -4235)), 2, 3, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0373 : BasePool := (.node gPool8p44_pool44Part0371
    gPool8p44_pool44Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0374 : BasePool := (.leaf ⟨((-9979, -700, 172), (428,
    -7675,
    -6404), (580, -6380, 7685)), 2, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0375 : BasePool := (.leaf ⟨((1285, -4220, -8980), (4756,
    -7685,
    4292), (-8708, -4820, 1019)), 2, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0376 : BasePool := (.node gPool8p44_pool44Part0374
    gPool8p44_pool44Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0377 : BasePool := (.node gPool8p44_pool44Part0373
    gPool8p44_pool44Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0378 : BasePool := (.node gPool8p44_pool44Part0370
    gPool8p44_pool44Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0379 : BasePool := (.node gPool8p44_pool44Part0363
    gPool8p44_pool44Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0380 : BasePool := (.node gPool8p44_pool44Part0348
    gPool8p44_pool44Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0381 : BasePool := (.node gPool8p44_pool44Part0317
    gPool8p44_pool44Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0382 : BasePool := (.leaf ⟨((-6061, -7540, -2552), (52,
    -3245, 9464), (-7960, 5720, 2005)), 2, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0383 : BasePool := (.leaf ⟨((-3781, -3700, -8492), (892,
    -9275, 3644), (-9220, 620, 3835)), 2, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0384 : BasePool := (.node gPool8p44_pool44Part0382
    gPool8p44_pool44Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0385 : BasePool := (.leaf ⟨((5621, -6160, -5528), (-8272,
    -3955, -4004), (280, 6820, -7315)), 2, 3, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0386 : BasePool := (.leaf ⟨((-6349, -5068, -5840),
    (-6860,
    205, 7280), (-3568, 8624, -3605)), 2, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0387 : BasePool := (.node gPool8p44_pool44Part0385
    gPool8p44_pool44Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0388 : BasePool := (.node gPool8p44_pool44Part0384
    gPool8p44_pool44Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0389 : BasePool := (.leaf ⟨((-1235, 8680, 4820), (6712,
    4309, -6040), (-7316, 2488, -6355)), 2, 4,
    4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0390 : BasePool := (.leaf ⟨((8939, -352, 4480), (-1120,
    9485, 2980), (-4352, -3164, 8435)), 2, 4, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0391 : BasePool := (.node gPool8p44_pool44Part0389
    gPool8p44_pool44Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0392 : BasePool := (.leaf ⟨((-6443, -4376, -6280),
    (-6776,
    -557, 7340), (-3560, 8980, -2605)), 2, 4, 5,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0393 : BasePool := (.leaf ⟨((-251, -9932, -1180), (4220,
    965, -9020), (9068, -724, 4165)), 2, 4, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0394 : BasePool := (.node gPool8p44_pool44Part0392
    gPool8p44_pool44Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0395 : BasePool := (.node gPool8p44_pool44Part0391
    gPool8p44_pool44Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0396 : BasePool := (.node gPool8p44_pool44Part0388
    gPool8p44_pool44Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0397 : BasePool := (.leaf ⟨((9107, 824, 4060), (-3176,
    -4907, 8120), (2660, -8680, -4205)),
    2, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0398 : BasePool := (.leaf ⟨((3851, -4168, -8240), (9160,
    595, 3980), (-1168, -9076, 4045)), 2, 4,
    15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0399 : BasePool := (.node gPool8p44_pool44Part0397
    gPool8p44_pool44Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0400 : BasePool := (.leaf ⟨((-8581, -2092, -4700),
    (-3940,
    -3205, 8620), (-3308, 9244, 1925)),
    2, 4, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0401 : BasePool := (.leaf ⟨((-3115, 9320, -1880), (8312,
    1709, -5300), (-4616, -3212, -8275)), 2,
    4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0402 : BasePool := (.node gPool8p44_pool44Part0400
    gPool8p44_pool44Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0403 : BasePool := (.node gPool8p44_pool44Part0399
    gPool8p44_pool44Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0404 : BasePool := (.leaf ⟨((365, 7580, 6520), (4388,
    5741,
    -6920), (-8984, 3112,
    -3115)), 2, 4, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0405 : BasePool := (.leaf ⟨((-3347, -6404, 6920), (9404,
    -2797, 1960), (680, 7160,
    6955)), 2, 4, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0406 : BasePool := (.node gPool8p44_pool44Part0404
    gPool8p44_pool44Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0407 : BasePool := (.leaf ⟨((-365, 9820, 1880), (-668,
    -1901, 9800), (9976, 232,
    725)), 2, 4, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0408 : BasePool := (.leaf ⟨((-6101, -7832, -1240),
    (-7480,
    5165, 4180), (-2632, 3476,
    -9005)), 2, 4, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0409 : BasePool := (.node gPool8p44_pool44Part0407
    gPool8p44_pool44Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0410 : BasePool := (.node gPool8p44_pool44Part0406
    gPool8p44_pool44Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0411 : BasePool := (.node gPool8p44_pool44Part0403
    gPool8p44_pool44Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0412 : BasePool := (.node gPool8p44_pool44Part0396
    gPool8p44_pool44Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0413 : BasePool := (.leaf ⟨((-4165, -2380, -8780),
    (-8092, 5381, 2380), (4156, 8092, -4165)), 2, 4, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0414 : BasePool := (.leaf ⟨((2171, 9572, -1940), (9460,
    -2555, -2020), (-2428, -1396, -9605)), 2, 4, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0415 : BasePool := (.node gPool8p44_pool44Part0413
    gPool8p44_pool44Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0416 : BasePool := (.leaf ⟨((2125, 9772, -304),
    (-6700, 1229, -7328), (-7120, 1760, 6805)), 2, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0417 : BasePool := (.leaf ⟨((1235, 9836, -1352), (-980,
    -1235, -9880), (-9880, 1352, 811)), 2, 5, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0418 : BasePool := (.node gPool8p44_pool44Part0416
    gPool8p44_pool44Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0419 : BasePool := (.node gPool8p44_pool44Part0415
    gPool8p44_pool44Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0420 : BasePool := (.leaf ⟨((-2675, -9596,
    -928), (-5380, 2285, -8120), (8000, -1672, -5771)), 2, 5, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0421 : BasePool := (.leaf ⟨((1595, -9628,
    -2204), (6740, -571, 7372), (-7220, -2660, 6395)), 2, 5, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0422 : BasePool := (.node gPool8p44_pool44Part0420
    gPool8p44_pool44Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0423 : BasePool := (.leaf ⟨((8525, 2192,
    4756), (5200, -4619, -7192), (620, 8600, -5075)), 2, 5, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0424 : BasePool := (.leaf ⟨((1595, 9860, 580),
    (-7220, 763, 6884), (6740, -1516, 7237)), 2, 5, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0425 : BasePool := (.node gPool8p44_pool44Part0423
    gPool8p44_pool44Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0426 : BasePool := (.node gPool8p44_pool44Part0422
    gPool8p44_pool44Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0427 : BasePool := (.node gPool8p44_pool44Part0419
    gPool8p44_pool44Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0428 : BasePool := (.leaf ⟨((4205, 2660, 8680), (4060,
    -9107, 824), (8120, 3176, -4907)), 2, 5, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0429 : BasePool := (.leaf ⟨((8645,
    4940, -980), (-2980, 6587, 6916), (4060, -5684, 7163)), 2, 5, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0430 : BasePool := (.node gPool8p44_pool44Part0428
    gPool8p44_pool44Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0431 : BasePool := (.leaf ⟨((7675,
    6028, 2204), (700, 2629, -9628), (-6380, 7540, 1595)), 2, 5, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0432 : BasePool := (.leaf ⟨((-5075, -2552,
    -8236), (-8600, 811, 5048), (-620, 9640, -2605)), 2, 5, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0433 : BasePool := (.node gPool8p44_pool44Part0431
    gPool8p44_pool44Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0434 : BasePool := (.node gPool8p44_pool44Part0430
    gPool8p44_pool44Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0435 : BasePool := (.leaf ⟨((-5125, 8588, -284), (-6500,
    -4091, -6412), (-5620, -3100, 7675)), 2, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0436 : BasePool := (.leaf ⟨((-8645, -5036, -52), (-2180,
    3835, -8980), (4540, -7748, -4411)), 2, 6, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0437 : BasePool := (.node gPool8p44_pool44Part0435
    gPool8p44_pool44Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0438 : BasePool := (.leaf ⟨((2995, -1280, -9460), (-8800,
    -4213, -2216), (-3700, 8984, -2387)), 2, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0439 : BasePool := (.leaf ⟨((1675, 9856, 392), (-1120,
    -205,
    9940), (9800, -1708, 1069)), 2, 6, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0440 : BasePool := (.node gPool8p44_pool44Part0438
    gPool8p44_pool44Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0441 : BasePool := (.node gPool8p44_pool44Part0437
    gPool8p44_pool44Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0442 : BasePool := (.node gPool8p44_pool44Part0434
    gPool8p44_pool44Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0443 : BasePool := (.node gPool8p44_pool44Part0427
    gPool8p44_pool44Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0444 : BasePool := (.node gPool8p44_pool44Part0412
    gPool8p44_pool44Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0445 : BasePool := (.leaf ⟨((-2285, -8744, 4292), (-8120,
    -725, -5800), (5380,
    -4808, -6931)), 2, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0446 : BasePool := (.leaf ⟨((-5995, -6160, -5120), (400,
    6157, -7876), (8000,
    -4924, -3443)), 2, 6, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0447 : BasePool := (.node gPool8p44_pool44Part0445
    gPool8p44_pool44Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0448 : BasePool := (.leaf ⟨((5555, 8144, 1708), (-4880,
    1525, 8600),
    (6740, -5608, 4819)), 2, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0449 : BasePool := (.leaf ⟨((4165, 6508, 6356), (-6020,
    -3269, 7292), (6820,
    -6860, 2555)), 2, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0450 : BasePool := (.node gPool8p44_pool44Part0448
    gPool8p44_pool44Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0451 : BasePool := (.node gPool8p44_pool44Part0447
    gPool8p44_pool44Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0452 : BasePool := (.leaf ⟨((365, 9692, -2456), (-3620,
    2419,
    9008), (9320, 560, 3595)), 2, 6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0453 : BasePool := (.leaf ⟨((8645, 2324, 4468), (-2980,
    -4795, 8260),
    (4060, -8468, -3451)), 2, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0454 : BasePool := (.node gPool8p44_pool44Part0452
    gPool8p44_pool44Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0455 : BasePool := (.leaf ⟨((-9365, -2768, -2176), (80,
    -6349,
    7732), (-3520, 7220, 5965)), 2, 6, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0456 : BasePool := (.leaf ⟨((-1555, 3560, 9220), (4040,
    8747, -2696),
    (-9020, 3304, -2797)), 2, 6, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0457 : BasePool := (.node gPool8p44_pool44Part0455
    gPool8p44_pool44Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0458 : BasePool := (.node gPool8p44_pool44Part0454
    gPool8p44_pool44Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0459 : BasePool := (.node gPool8p44_pool44Part0451
    gPool8p44_pool44Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0460 : BasePool := (.leaf ⟨((2005, -9464, 2552),
    (5720, 3245, 7540), (-7960, -52, 6061)), 2, 6, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0461 : BasePool := (.leaf ⟨((1235, 9880, 980), (1352,
    811,
    -9880), (-9836, 1352, -1235)), 3, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0462 : BasePool := (.node gPool8p44_pool44Part0460
    gPool8p44_pool44Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0463 : BasePool := (.leaf ⟨((-6469, -5492, 5300), (-7580,
    5435, -3620), (-892, -6356, -7675)), 3, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0464 : BasePool := (.leaf ⟨((-133, -9644, 2660), (9956,
    133,
    980), (-980, 2660, 9595)), 3, 1, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0465 : BasePool := (.node gPool8p44_pool44Part0463
    gPool8p44_pool44Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0466 : BasePool := (.node gPool8p44_pool44Part0462
    gPool8p44_pool44Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0467 : BasePool := (.leaf ⟨((-3835, 9220, 620), (-8492,
    -3781, 3700), (3644, 892, 9275)), 3, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0468 : BasePool := (.leaf ⟨((-4411, 52, -8980), (-4540,
    -8645,
    2180), (-7748, 5036, 3835)), 3, 1, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0469 : BasePool := (.node gPool8p44_pool44Part0467
    gPool8p44_pool44Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0470 : BasePool := (.leaf ⟨((301, 8468, 5320), (-3500,
    5075,
    -7880), (-9368, -1624, 3115)), 3, 1, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0471 : BasePool := (.leaf ⟨((-5701, -5468, 6140), (6860,
    955, 7220),
    (-4532, 8324, 3205)), 3, 1, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0472 : BasePool := (.node gPool8p44_pool44Part0470
    gPool8p44_pool44Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0473 : BasePool := (.node gPool8p44_pool44Part0469
    gPool8p44_pool44Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0474 : BasePool := (.node gPool8p44_pool44Part0466
    gPool8p44_pool44Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0475 : BasePool := (.node gPool8p44_pool44Part0459
    gPool8p44_pool44Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0476 : BasePool := (.leaf ⟨((-5365, -3920,
    -7480), (7888, -5491, -2780), (-3016, -7388, 6035)), 3, 1, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0477 : BasePool := (.leaf ⟨((139, 9152,
    -4040), (-1760, -3955, -9020), (-9848, 836, 1555)), 3, 1, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0478 : BasePool := (.node gPool8p44_pool44Part0476
    gPool8p44_pool44Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0479 : BasePool := (.leaf ⟨((-6587,
    7340, 1684), (4700, 5755, -6700), (-5884, -3620, -7237)), 3, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0480 : BasePool := (.leaf ⟨((5491, -6460,
    -5312), (-6212, -7405, 2584), (-5600, 1880, -8075)), 3, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0481 : BasePool := (.node gPool8p44_pool44Part0479
    gPool8p44_pool44Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0482 : BasePool := (.node gPool8p44_pool44Part0478
    gPool8p44_pool44Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0483 : BasePool := (.leaf ⟨((9541, 2900, -812), (2588,
    -9275, -2716), (-1540, 2380, -9595)), 3, 2, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0484 : BasePool := (.leaf ⟨((-773, -3940, -9164), (9460,
    -3205, 580), (-3164, -8620, 3973)), 3, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0485 : BasePool := (.node gPool8p44_pool44Part0483
    gPool8p44_pool44Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0486 : BasePool := (.leaf ⟨((-3277, -4640, -8236), (8000,
    -6005, 200), (-5036, -6520, 5677)), 3, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0487 : BasePool := (.leaf ⟨((811, -9640, -2552), (5048,
    2605, -8236), (8600, -620, 5075)), 3, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0488 : BasePool := (.node gPool8p44_pool44Part0486
    gPool8p44_pool44Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0489 : BasePool := (.node gPool8p44_pool44Part0485
    gPool8p44_pool44Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0490 : BasePool := (.node gPool8p44_pool44Part0482
    gPool8p44_pool44Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0491 : BasePool := (.leaf ⟨((-5075, 620, -8600), (4756,
    8525, -2192), (7192, -5200, -4619)),
    3, 2, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0492 : BasePool := (.leaf ⟨((371, 5680, 8228), (6128,
    -6635,
    4304), (7900, 4880, -3725)), 3, 2,
    18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0493 : BasePool := (.node gPool8p44_pool44Part0491
    gPool8p44_pool44Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0494 : BasePool := (.leaf ⟨((811, -9880, -1352), (-1352,
    1235, -9836), (9880, 980, -1235)), 3,
    2, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0495 : BasePool := (.leaf ⟨((3853, -2080, -8996), (-8320,
    3445, -4360), (4004, 9160, -403)), 3, 2,
    24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0496 : BasePool := (.node gPool8p44_pool44Part0494
    gPool8p44_pool44Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0497 : BasePool := (.node gPool8p44_pool44Part0493
    gPool8p44_pool44Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0498 : BasePool := (.leaf ⟨((-133, 9100, -4156), (-8260,
    2245, 5180), (5644, 3500,
    7483)), 3, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0499 : BasePool := (.leaf ⟨((2171, 9460, -2428), (9572,
    -2555, -1396), (-1940, -2020,
    -9605)), 3, 3, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0500 : BasePool := (.node gPool8p44_pool44Part0498
    gPool8p44_pool44Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0501 : BasePool := (.leaf ⟨((-9043, -200, -4276), (-4280,
    245, 9040), (-76, 10000,
    -307)), 3, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0502 : BasePool := (.leaf ⟨((5771, -8120, -928), (1672,
    2285, -9596), (8000, 5380, 2675)),
    3, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0503 : BasePool := (.node gPool8p44_pool44Part0501
    gPool8p44_pool44Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0504 : BasePool := (.node gPool8p44_pool44Part0500
    gPool8p44_pool44Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0505 : BasePool := (.node gPool8p44_pool44Part0497
    gPool8p44_pool44Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0506 : BasePool := (.node gPool8p44_pool44Part0490
    gPool8p44_pool44Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0507 : BasePool := (.node gPool8p44_pool44Part0475
    gPool8p44_pool44Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0508 : BasePool := (.node gPool8p44_pool44Part0444
    gPool8p44_pool44Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0509 : BasePool := (.node gPool8p44_pool44Part0381
    gPool8p44_pool44Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p44_pool44Part0510 : BasePool := (.node gPool8p44_pool44Part0254
    gPool8p44_pool44Part0509)

/-- Generated certificate root. -/
noncomputable def pool44 : BasePool := gPool8p44_pool44Part0510

theorem pool44_ok : poolValid 23 29 dirs23 dirs29 pool44 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
