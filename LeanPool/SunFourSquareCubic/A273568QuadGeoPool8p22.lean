/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p22 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool22` for the quad geo pool8p22 case. -/
noncomputable abbrev gPool8p22_pool22Part0000 : BasePool := (.leaf ⟨((-9595, -2660, 980), (2828,
    -9221, 2660), (196, 2828, 9595)), 3, 1, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0001 : BasePool := (.leaf ⟨((4211, 8848, -2020), (4880,
    -4085,
    -7720), (-7652, 2264, -6035)), 3, 1, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0002 : BasePool := (.node gPool8p22_pool22Part0000
    gPool8p22_pool22Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0003 : BasePool := (.leaf ⟨((-8909, -4480, -812), (-2912,
    4235, 8584), (-3500, 7880, -5075)), 3, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0004 : BasePool := (.leaf ⟨((-2765, -8320, -4820), (9376,
    -3445,
    568), (-2132, -4360, 8749)), 3, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0005 : BasePool := (.node gPool8p22_pool22Part0003
    gPool8p22_pool22Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0006 : BasePool := (.node gPool8p22_pool22Part0002
    gPool8p22_pool22Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0007 : BasePool := (.leaf ⟨((-7685, -580, -6380),
    (-1324, -9605, 2468), (-6268, 2740, 7301)), 3, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0008 : BasePool := (.leaf ⟨((-9395, 3380, 640), (2764,
    8525, -4448), (-2048, -4000, -8939)), 3, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0009 : BasePool := (.node gPool8p22_pool22Part0007
    gPool8p22_pool22Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0010 : BasePool := (.leaf ⟨((-5653, -3440, -7504),
    (8240, -1805, -5380), (496, -9220, 3853)), 3, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0011 : BasePool := (.leaf ⟨((7829, 6160, -928), (-5872,
    7795, 2204), (2080, -1180, 9715)), 3, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0012 : BasePool := (.node gPool8p22_pool22Part0010
    gPool8p22_pool22Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0013 : BasePool := (.node gPool8p22_pool22Part0009
    gPool8p22_pool22Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0014 : BasePool := (.node gPool8p22_pool22Part0006
    gPool8p22_pool22Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0015 : BasePool := (.leaf ⟨((-9293,
    -3700, -224), (-1420, 2995, 9440), (-3424, 8800, -3307)), 3, 2, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0016 : BasePool := (.leaf ⟨((-1331, -400,
    -9908), (9808, -1525, -1256), (-1460, -9880, 595)), 3, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0017 : BasePool := (.node gPool8p22_pool22Part0015
    gPool8p22_pool22Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0018 : BasePool := (.leaf ⟨((-9221,
    2660, -2828), (-2828, -9595, 196), (-2660, 980, 9595)), 3, 2, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0019 : BasePool := (.leaf ⟨((-5645, -5020,
    -6560), (6244, -7795, 592), (-5408, -3760, 7531)), 3, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0020 : BasePool := (.node gPool8p22_pool22Part0018
    gPool8p22_pool22Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0021 : BasePool := (.node gPool8p22_pool22Part0017
    gPool8p22_pool22Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0022 : BasePool := (.leaf ⟨((-7315, 280, -6820), (-2296,
    -9515, 2072), (-6428, 3080, 7021)), 3, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0023 : BasePool := (.leaf ⟨((9845, 280, 1760), (-1576,
    -3245, 9332), (832, -9460, -3149)), 3, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0024 : BasePool := (.node gPool8p22_pool22Part0022
    gPool8p22_pool22Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0025 : BasePool := (.leaf ⟨((-7445, 1280, -6560), (6016,
    -2995, -7412), (-2912, -9460, 1459)), 3, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0026 : BasePool := (.leaf ⟨((-4885, -8480, -2080),
    (-5536,
    1165, 8252), (-6752, 5180, -5261)), 3, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0027 : BasePool := (.node gPool8p22_pool22Part0025
    gPool8p22_pool22Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0028 : BasePool := (.node gPool8p22_pool22Part0024
    gPool8p22_pool22Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0029 : BasePool := (.node gPool8p22_pool22Part0021
    gPool8p22_pool22Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0030 : BasePool := (.node gPool8p22_pool22Part0014
    gPool8p22_pool22Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0031 : BasePool := (.leaf ⟨((4915, 1280, 8620), (-8704,
    235,
    4928), (428, -9920, 1229)), 3,
    2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0032 : BasePool := (.leaf ⟨((8315, 1420, -5380), (-5116,
    5755, -6388), (2188, 8060, 5509)), 3, 2, 15,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0033 : BasePool := (.node gPool8p22_pool22Part0031
    gPool8p22_pool22Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0034 : BasePool := (.leaf ⟨((-3563, -9040, -2384), (6800,
    -755, -7300), (6416, -4220, 6413)), 3, 2,
    15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0035 : BasePool := (.leaf ⟨((2771, -1880, 9428), (-9272,
    -3115, 2104), (2540, -9320, -2605)), 3, 2, 15,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0036 : BasePool := (.node gPool8p22_pool22Part0034
    gPool8p22_pool22Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0037 : BasePool := (.node gPool8p22_pool22Part0033
    gPool8p22_pool22Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0038 : BasePool := (.leaf ⟨((1915, 3380, 9220), (-7844,
    -5125, 3508), (5908, -7900, 1669)),
    3, 2, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0039 : BasePool := (.leaf ⟨((-7237, -6740, -1516), (580,
    1595, -9860), (6884, -7220, -763)), 3, 2,
    17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0040 : BasePool := (.node gPool8p22_pool22Part0038
    gPool8p22_pool22Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0041 : BasePool := (.leaf ⟨((-9107, 2660, -3176), (-4060,
    -4205, 8120), (824, 8680, 4907)), 3, 2,
    18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0042 : BasePool := (.leaf ⟨((-7685, 3980, 5020), (3364,
    -4165, 8452), (5452, 8180, 1861)), 3, 2, 18,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0043 : BasePool := (.node gPool8p22_pool22Part0041
    gPool8p22_pool22Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0044 : BasePool := (.node gPool8p22_pool22Part0040
    gPool8p22_pool22Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0045 : BasePool := (.node gPool8p22_pool22Part0037
    gPool8p22_pool22Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0046 : BasePool := (.leaf ⟨((9715, -580, 2320), (956,
    -7955,
    -5992), (2192, 6040,
    -7669)), 3, 2, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0047 : BasePool := (.leaf ⟨((9715, -580, 2320), (2236,
    5645,
    -7952), (-848, 8240, 5611)),
    3, 2, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0048 : BasePool := (.node gPool8p22_pool22Part0046
    gPool8p22_pool22Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0049 : BasePool := (.leaf ⟨((8917, -3160, 3256), (-4360,
    -7955, 4220), (1256, -5180,
    -8467)), 3, 2, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0050 : BasePool := (.leaf ⟨((1019, 8980, 4292), (8708,
    1285,
    -4756), (-4820, 4220,
    -7685)), 3, 2, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0051 : BasePool := (.node gPool8p22_pool22Part0049
    gPool8p22_pool22Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0052 : BasePool := (.node gPool8p22_pool22Part0048
    gPool8p22_pool22Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0053 : BasePool := (.leaf ⟨((8389, -1060, -5348), (-5452,
    -1595, -8236),
    (20, 9820, -1915)), 3, 2, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0054 : BasePool := (.leaf ⟨((-8261, 1460, 5452), (-3748,
    -8645, -3364), (4220,
    -4820, 7685)), 3, 2, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0055 : BasePool := (.node gPool8p22_pool22Part0053
    gPool8p22_pool22Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0056 : BasePool := (.leaf ⟨((-9019, 1900, -3892), (4292,
    5125, -7444), (580,
    -8380, -5435)), 3, 2, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0057 : BasePool := (.leaf ⟨((9037, -3916, -1760), (3916,
    5837, 7120), (-1760,
    -7120, 6805)), 3, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0058 : BasePool := (.node gPool8p22_pool22Part0056
    gPool8p22_pool22Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0059 : BasePool := (.node gPool8p22_pool22Part0055
    gPool8p22_pool22Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0060 : BasePool := (.node gPool8p22_pool22Part0052
    gPool8p22_pool22Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0061 : BasePool := (.node gPool8p22_pool22Part0045
    gPool8p22_pool22Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0062 : BasePool := (.node gPool8p22_pool22Part0030
    gPool8p22_pool22Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0063 : BasePool := (.leaf ⟨((-7237, 1516,
    6740), (6884, 763, 7220), (580, 9860, -1595)), 3, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0064 : BasePool := (.leaf ⟨((7885, -5680, 2380),
    (4432, 2549, -8600), (4276, 7832, 4525)), 3, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0065 : BasePool := (.node gPool8p22_pool22Part0063
    gPool8p22_pool22Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0066 : BasePool := (.leaf ⟨((-6035, -7720, 2020),
    (6712, -3541, 6520), (-4316, 5288, 7315)), 3, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0067 : BasePool := (.leaf ⟨((-5387, -4984, -6800),
    (-1784, -7213, 6700), (-8240, 4820, 2995)), 3, 4, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0068 : BasePool := (.node gPool8p22_pool22Part0066
    gPool8p22_pool22Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0069 : BasePool := (.node gPool8p22_pool22Part0065
    gPool8p22_pool22Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0070 : BasePool := (.leaf ⟨((-6061,
    -2552, -7540), (-7960, 2005, 5720), (52, 9464, -3245)), 3, 4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0071 : BasePool := (.leaf ⟨((-4843, -8576,
    1760), (7424, -2957, 6020), (-4640, 4220, 7795)), 3, 4, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0072 : BasePool := (.node gPool8p22_pool22Part0070
    gPool8p22_pool22Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0073 : BasePool := (.leaf ⟨((8429, 5128,
    -1660), (-4840, 5845, -6520), (-2372, 6296, 7405)), 3, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0074 : BasePool := (.leaf ⟨((9515, 280, 3080),
    (2632, 4499, -8540), (-1624, 8932, 4205)), 3, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0075 : BasePool := (.node gPool8p22_pool22Part0073
    gPool8p22_pool22Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0076 : BasePool := (.node gPool8p22_pool22Part0072
    gPool8p22_pool22Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0077 : BasePool := (.node gPool8p22_pool22Part0069
    gPool8p22_pool22Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0078 : BasePool := (.leaf ⟨((3853, 8996, 2080), (4004,
    403,
    -9160), (-8320, 4360, -3445)), 3, 4, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0079 : BasePool := (.leaf ⟨((-5837, -4684, 6640), (8116,
    -3763, 4480), (400, 8000, 5995)), 3, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0080 : BasePool := (.node gPool8p22_pool22Part0078
    gPool8p22_pool22Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0081 : BasePool := (.leaf ⟨((1211, -8348, -5380), (-1900,
    5125, -8380), (9748, 2036, -965)), 3, 4, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0082 : BasePool := (.leaf ⟨((-9491, 188, 3160), (580,
    -9715,
    2320), (3112, 2384, 9205)), 3, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0083 : BasePool := (.node gPool8p22_pool22Part0081
    gPool8p22_pool22Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0084 : BasePool := (.node gPool8p22_pool22Part0080
    gPool8p22_pool22Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0085 : BasePool := (.leaf ⟨((-3571, -2372, -9040), (580,
    -9715, 2320), (-9328, 304, 3605)), 3, 4, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0086 : BasePool := (.leaf ⟨((1285, 4220, 8980), (-7028,
    6779, -2180), (-7004, -6028, 3835)), 3, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0087 : BasePool := (.node gPool8p22_pool22Part0085
    gPool8p22_pool22Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0088 : BasePool := (.leaf ⟨((5645, 6940, -4480), (4892,
    -7181, -4960), (-6656, 608, -7445)), 3, 4, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0089 : BasePool := (.leaf ⟨((3205, 9260, 2020), (-5212,
    -59,
    8540), (7916, -3788, 4805)), 3, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0090 : BasePool := (.node gPool8p22_pool22Part0088
    gPool8p22_pool22Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0091 : BasePool := (.node gPool8p22_pool22Part0087
    gPool8p22_pool22Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0092 : BasePool := (.node gPool8p22_pool22Part0084
    gPool8p22_pool22Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0093 : BasePool := (.node gPool8p22_pool22Part0077
    gPool8p22_pool22Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0094 : BasePool := (.leaf ⟨((-4165, -8180, 3980), (8452,
    -1861, 5020), (-3364, 5452,
    7685)), 3, 4, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0095 : BasePool := (.leaf ⟨((-3539, 4652, -8120), (-9260,
    -2995, 2320), (-1352, 8336,
    5365)), 3, 4, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0096 : BasePool := (.node gPool8p22_pool22Part0094
    gPool8p22_pool22Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0097 : BasePool := (.leaf ⟨((5515, 680, 8320), (1432,
    -9901,
    -140), (8224, 1268,
    -5555)), 3, 4, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0098 : BasePool := (.leaf ⟨((-6773, -7336, 640), (-7064,
    6227, -3380), (2080, -2740,
    -9395)), 3, 4, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0099 : BasePool := (.node gPool8p22_pool22Part0097
    gPool8p22_pool22Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0100 : BasePool := (.node gPool8p22_pool22Part0096
    gPool8p22_pool22Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0101 : BasePool := (.leaf ⟨((-5485, -8120, -2020),
    (-8072,
    5771, -1280),
    (2204, 928, -9715)), 3, 4, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0102 : BasePool := (.leaf ⟨((-5555, 6740, -4880), (-1708,
    4819, 8600), (8144,
    5608, -1525)), 3, 4, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0103 : BasePool := (.node gPool8p22_pool22Part0101
    gPool8p22_pool22Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0104 : BasePool := (.leaf ⟨((-7021, -2072, -6820),
    (-3080,
    9515, 280),
    (6428, 2296, -7315)), 3, 4, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0105 : BasePool := (.leaf ⟨((-4525, -8600, -2380), (1912,
    -3541, 9160),
    (-8716, 3688, 3245)), 3, 4, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0106 : BasePool := (.node gPool8p22_pool22Part0104
    gPool8p22_pool22Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0107 : BasePool := (.node gPool8p22_pool22Part0103
    gPool8p22_pool22Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0108 : BasePool := (.node gPool8p22_pool22Part0100
    gPool8p22_pool22Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0109 : BasePool := (.leaf ⟨((6283, 6656, -4040),
    (4256, -7283, -5380), (-6520, 1660, -7405)), 3, 4, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0110 : BasePool := (.leaf ⟨((-9197, 3896, 580),
    (3704, 8053, 4640), (1340, 4480, -8845)), 3, 4, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0111 : BasePool := (.node gPool8p22_pool22Part0109
    gPool8p22_pool22Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0112 : BasePool := (.leaf ⟨((-8149, 232, -5800),
    (-4360, 6355, 6380), (3832, 7724, -5075)), 3, 4, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0113 : BasePool := (.leaf ⟨((-8435, 1796, -5072),
    (-5380, -2675, 8000), (80, 9472, 3221)), 3, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0114 : BasePool := (.node gPool8p22_pool22Part0112
    gPool8p22_pool22Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0115 : BasePool := (.node gPool8p22_pool22Part0111
    gPool8p22_pool22Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0116 : BasePool := (.leaf ⟨((-9365, 3392,
    -944), (-1280, -781, 9892), (3280, 9380, 1165)), 3, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0117 : BasePool := (.leaf ⟨((7675, -5524, 3268),
    (5380, 8315, 1420), (-3500, 668, 9349)), 3, 5, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0118 : BasePool := (.node gPool8p22_pool22Part0116
    gPool8p22_pool22Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0119 : BasePool := (.leaf ⟨((-8435, 4352, -3164),
    (-4480, -8939, -352), (-2980, 1120, 9485)), 3, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0120 : BasePool := (.leaf ⟨((9355, -1408, 3256), (-1760,
    6131, 7708), (-3080, -7780, 5485)), 3, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0121 : BasePool := (.node gPool8p22_pool22Part0119
    gPool8p22_pool22Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0122 : BasePool := (.node gPool8p22_pool22Part0118
    gPool8p22_pool22Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0123 : BasePool := (.node gPool8p22_pool22Part0115
    gPool8p22_pool22Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0124 : BasePool := (.node gPool8p22_pool22Part0108
    gPool8p22_pool22Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0125 : BasePool := (.node gPool8p22_pool22Part0093
    gPool8p22_pool22Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0126 : BasePool := (.node gPool8p22_pool22Part0062
    gPool8p22_pool22Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0127 : BasePool := (.leaf ⟨((-725, 9512, 3016), (-9800,
    -109, -2012), (-1880, -3100, 9325)), 3, 5, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0128 : BasePool := (.leaf ⟨((9715, 1508, -1856), (2020,
    -9331, 2992), (-1280, -3280, -9365)), 3, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0129 : BasePool := (.node gPool8p22_pool22Part0127
    gPool8p22_pool22Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0130 : BasePool := (.leaf ⟨((-9605, -1180, -2540),
    (-2540,
    7493, 6124), (1180, 6524, -7493)), 3, 5, 12,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0131 : BasePool := (.leaf ⟨((5075, 5332, 6776), (2900,
    6349,
    -7168), (-8120, 5600, 1675)), 3, 5, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0132 : BasePool := (.node gPool8p22_pool22Part0130
    gPool8p22_pool22Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0133 : BasePool := (.node gPool8p22_pool22Part0129
    gPool8p22_pool22Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0134 : BasePool := (.leaf ⟨((9715, 956, -2192), (-580,
    -7955, -6040), (-2320, 5992, -7669)), 3, 5,
    13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0135 : BasePool := (.leaf ⟨((-2605, 1492, -9544), (8660,
    -4019, -2992), (-4280, -9040, -245)), 3, 5, 14,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0136 : BasePool := (.node gPool8p22_pool22Part0134
    gPool8p22_pool22Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0137 : BasePool := (.leaf ⟨((6955, -5320, 4840), (5720,
    8173, 764), (-4360, 2236, 8723)), 3, 5, 14,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0138 : BasePool := (.leaf ⟨((8315, -3452, 4364), (4820,
    8389, -2548), (-2780, 4220, 8635)), 3, 5, 16,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0139 : BasePool := (.node gPool8p22_pool22Part0137
    gPool8p22_pool22Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0140 : BasePool := (.node gPool8p22_pool22Part0136
    gPool8p22_pool22Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0141 : BasePool := (.node gPool8p22_pool22Part0133
    gPool8p22_pool22Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0142 : BasePool := (.leaf ⟨((955, 9716, 2188), (-9820,
    1285,
    -1420), (-1660, -2012,
    9659)), 3, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0143 : BasePool := (.leaf ⟨((8275, 4616, -3212), (1880,
    3115, 9320), (5300, -8312, 1709)),
    3, 5, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0144 : BasePool := (.node gPool8p22_pool22Part0142
    gPool8p22_pool22Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0145 : BasePool := (.leaf ⟨((8555, -4640, -2320), (-4960,
    -8627, -1036), (-1520, 2036,
    -9677)), 3, 5, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0146 : BasePool := (.leaf ⟨((-3445, 568, -9376), (-4360,
    8749, 2132), (8320, 4820,
    -2765)), 3, 5, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0147 : BasePool := (.node gPool8p22_pool22Part0145
    gPool8p22_pool22Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0148 : BasePool := (.node gPool8p22_pool22Part0144
    gPool8p22_pool22Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0149 : BasePool := (.leaf ⟨((3835, 8492, -3644), (-9220,
    3781, -892),
    (620, 3700, 9275)), 3, 5, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0150 : BasePool := (.leaf ⟨((5755, 8180, -260), (-7300,
    4987, -4684), (-3700,
    2884, 8837)), 3, 5, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0151 : BasePool := (.node gPool8p22_pool22Part0149
    gPool8p22_pool22Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0152 : BasePool := (.leaf ⟨((-8845, -2960, 3620), (-2320,
    -3947, -8896),
    (4060, -8704, 2803)), 3, 5, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0153 : BasePool := (.leaf ⟨((3245, 9160, -2380), (-9400,
    2827, -1936),
    (-1100, 2864, 9523)), 3, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0154 : BasePool := (.node gPool8p22_pool22Part0152
    gPool8p22_pool22Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0155 : BasePool := (.node gPool8p22_pool22Part0151
    gPool8p22_pool22Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0156 : BasePool := (.node gPool8p22_pool22Part0148
    gPool8p22_pool22Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0157 : BasePool := (.node gPool8p22_pool22Part0141
    gPool8p22_pool22Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0158 : BasePool := (.leaf ⟨((8075, 4864,
    -3352), (-1120, 6835, 7220), (5800, -5452, 6061)), 3, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0159 : BasePool := (.leaf ⟨((-9605, 452, 2764),
    (-340, -9989, 452), (2780, 340, 9605)), 3, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0160 : BasePool := (.node gPool8p22_pool22Part0158
    gPool8p22_pool22Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0161 : BasePool := (.leaf ⟨((9965, -56, -892),
    (680, 6955, 7160), (580, -7192, 6931)), 3, 6, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0162 : BasePool := (.leaf ⟨((-8845, -3620, 2960), (-4060,
    2803, -8704), (2320, -8896, -3947)), 3, 6, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0163 : BasePool := (.node gPool8p22_pool22Part0161
    gPool8p22_pool22Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0164 : BasePool := (.node gPool8p22_pool22Part0160
    gPool8p22_pool22Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0165 : BasePool := (.leaf ⟨((-5485, -4376,
    -7132), (8120, -725, -5800), (2020, -8968, 3949)), 3, 6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0166 : BasePool := (.leaf ⟨((8005, -4420, 4060),
    (1100, -5573, -8236), (5900, 7036, -3973)), 3, 6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0167 : BasePool := (.node gPool8p22_pool22Part0165
    gPool8p22_pool22Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0168 : BasePool := (.leaf ⟨((-7315, -5624,
    -3868), (-6520, 7435, 1520), (2020, 3632, -9101)), 3, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0169 : BasePool := (.leaf ⟨((-245, 9968, -824),
    (6160, -499, -7868), (-7880, -700, -6125)), 3, 6, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0170 : BasePool := (.node gPool8p22_pool22Part0168
    gPool8p22_pool22Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0171 : BasePool := (.node gPool8p22_pool22Part0167
    gPool8p22_pool22Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0172 : BasePool := (.node gPool8p22_pool22Part0164
    gPool8p22_pool22Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0173 : BasePool := (.leaf ⟨((3595, 9320, -560), (7960,
    -3373, -5036), (-4880, 1364, -8627)), 3, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0174 : BasePool := (.leaf ⟨((9715, 1856, -1508), (-1280,
    9365, 3280), (2020, -2992, 9331)), 3, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0175 : BasePool := (.node gPool8p22_pool22Part0173
    gPool8p22_pool22Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0176 : BasePool := (.leaf ⟨((8075, -5312, -2584), (5600,
    5491, 6212), (-1880, -6460, 7405)), 3, 6, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0177 : BasePool := (.leaf ⟨((-4165, -1844, -8908), (1180,
    9605, -2540), (9020, -2108, -3781)), 3, 6, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0178 : BasePool := (.node gPool8p22_pool22Part0176
    gPool8p22_pool22Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0179 : BasePool := (.node gPool8p22_pool22Part0175
    gPool8p22_pool22Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0180 : BasePool := (.leaf ⟨((-7405, -1880, -6460),
    (-5240,
    7637, 3784), (4220, 6184, -6637)), 3, 6, 20,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0181 : BasePool := (.leaf ⟨((6125, 5884, 5288), (5380,
    1805,
    -8240), (-5800, 7888, -2059)), 3, 6, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0182 : BasePool := (.node gPool8p22_pool22Part0180
    gPool8p22_pool22Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0183 : BasePool := (.leaf ⟨((4525, -3256, 8308), (8120,
    5365, -2320), (-3700, 7792, 5069)), 3, 6, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0184 : BasePool := (.leaf ⟨((8845, 32, -4676), (-4640,
    1301,
    -8768), (580, 9920, 1165)), 3, 6, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0185 : BasePool := (.node gPool8p22_pool22Part0183
    gPool8p22_pool22Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0186 : BasePool := (.node gPool8p22_pool22Part0182
    gPool8p22_pool22Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0187 : BasePool := (.node gPool8p22_pool22Part0179
    gPool8p22_pool22Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0188 : BasePool := (.node gPool8p22_pool22Part0172
    gPool8p22_pool22Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0189 : BasePool := (.node gPool8p22_pool22Part0157
    gPool8p22_pool22Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0190 : BasePool := (.leaf ⟨((5755, -5116, 6388), (1420,
    8315, 5380), (-8060,
    -2188, 5509)), 3, 6, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0191 : BasePool := (.leaf ⟨((-8315, -5524, -668), (5380,
    -7675, -3500), (1420,
    -3268, 9349)), 3, 6, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0192 : BasePool := (.node gPool8p22_pool22Part0190
    gPool8p22_pool22Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0193 : BasePool := (.leaf ⟨((-1595, -9724, 1732), (6380,
    325, 7700),
    (-7540, 2332, 6149)), 3, 6, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0194 : BasePool := (.leaf ⟨((-955, -7580, -6460), (7220,
    -4997, 4796),
    (-6860, -4204, 5947)), 3, 6, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0195 : BasePool := (.node gPool8p22_pool22Part0193
    gPool8p22_pool22Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0196 : BasePool := (.node gPool8p22_pool22Part0192
    gPool8p22_pool22Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0197 : BasePool := (.leaf ⟨((-8077, 5764, -1280), (-5636,
    -8173, -1240), (-1760, -280, 9845)), 4, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0198 : BasePool := (.leaf ⟨((-4205, 2660, -8680), (8932,
    -499,
    -4480), (-1624, -9632, -2165)), 4, 1, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0199 : BasePool := (.node gPool8p22_pool22Part0197
    gPool8p22_pool22Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0200 : BasePool := (.leaf ⟨((-5845, 40, -8120), (4088,
    8659, -2900), (7016, -5012, -5075)), 4, 1, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0201 : BasePool := (.leaf ⟨((3373, 1364, 9320), (-5036,
    8627,
    560), (-7960, -4880, 3595)), 4, 1, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0202 : BasePool := (.node gPool8p22_pool22Part0200
    gPool8p22_pool22Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0203 : BasePool := (.node gPool8p22_pool22Part0199
    gPool8p22_pool22Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0204 : BasePool := (.node gPool8p22_pool22Part0196
    gPool8p22_pool22Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0205 : BasePool := (.leaf ⟨((-1555, -4040,
    -9020), (9848, 139, -1760), (836, -9152, 3955)), 4, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0206 : BasePool := (.leaf ⟨((4987, -484, 8660),
    (1516, -9787, -1420), (8540, 2020, -4805)), 4, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0207 : BasePool := (.node gPool8p22_pool22Part0205
    gPool8p22_pool22Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0208 : BasePool := (.leaf ⟨((5677, 5036,
    -6520), (8236, -3277, 4640), (200, -8000, -6005)), 4, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0209 : BasePool := (.leaf ⟨((-9349, 3268, 1420),
    (-3500, -7675, -5380), (-668, -5524, 8315)), 4, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0210 : BasePool := (.node gPool8p22_pool22Part0208
    gPool8p22_pool22Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0211 : BasePool := (.node gPool8p22_pool22Part0207
    gPool8p22_pool22Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0212 : BasePool := (.leaf ⟨((6227,
    7336, 2740), (7064, -6773, 2080), (3380, 640, -9395)), 4, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0213 : BasePool := (.leaf ⟨((-7829, 6128,
    -1120), (4880, 4915, -7220), (-3872, -6196, -6835)), 4, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0214 : BasePool := (.node gPool8p22_pool22Part0212
    gPool8p22_pool22Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0215 : BasePool := (.leaf ⟨((1421,
    -7472, -6500), (-2320, -6635, 7120), (-9628, 496, -2675)), 4, 1, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0216 : BasePool := (.leaf ⟨((-5435,
    -8380, -580), (1652, -389, -9860), (8236, -5452, 1595)), 4, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0217 : BasePool := (.node gPool8p22_pool22Part0215
    gPool8p22_pool22Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0218 : BasePool := (.node gPool8p22_pool22Part0214
    gPool8p22_pool22Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0219 : BasePool := (.node gPool8p22_pool22Part0211
    gPool8p22_pool22Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0220 : BasePool := (.node gPool8p22_pool22Part0204
    gPool8p22_pool22Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0221 : BasePool := (.leaf ⟨((9275, 3700, -620), (3748,
    -9211, 1100), (-164, -1252, -9925)), 4, 1,
    15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0222 : BasePool := (.leaf ⟨((4411, 7748, -4540), (-8980,
    3835, -2180), (52, 5036, 8645)), 4, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0223 : BasePool := (.node gPool8p22_pool22Part0221
    gPool8p22_pool22Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0224 : BasePool := (.leaf ⟨((-763, -6884, -7220), (-1516,
    7237, -6740), (9860, 580, -1595)), 4, 1, 16,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0225 : BasePool := (.leaf ⟨((-9019, -4292, 580), (-1900,
    5125, 8380), (-3892, 7444, -5435)), 4, 1, 17,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0226 : BasePool := (.node gPool8p22_pool22Part0224
    gPool8p22_pool22Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0227 : BasePool := (.node gPool8p22_pool22Part0223
    gPool8p22_pool22Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0228 : BasePool := (.leaf ⟨((9613, -2716, 560), (2716,
    8813,
    -3880), (560, 3880, 9205)), 4,
    1, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0229 : BasePool := (.leaf ⟨((-5515, -5720, -6080),
    (-6248,
    7661, -1540), (5536, 2948, -7795)), 4, 1,
    20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0230 : BasePool := (.node gPool8p22_pool22Part0228
    gPool8p22_pool22Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0231 : BasePool := (.leaf ⟨((7675, 3500, -5380), (-4388,
    -3259, -8380), (-4684, 8788, -965)), 4,
    1, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0232 : BasePool := (.leaf ⟨((-9901, -1268, -680), (-140,
    5555, -8320), (1432, -8224, -5515)), 4, 1,
    21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0233 : BasePool := (.node gPool8p22_pool22Part0231
    gPool8p22_pool22Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0234 : BasePool := (.node gPool8p22_pool22Part0230
    gPool8p22_pool22Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0235 : BasePool := (.node gPool8p22_pool22Part0227
    gPool8p22_pool22Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0236 : BasePool := (.leaf ⟨((2797, -3304, 9020), (-2696,
    8747, 4040), (-9220,
    -3560, 1555)), 4, 1, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0237 : BasePool := (.leaf ⟨((-5509, 2188, -8060), (5380,
    8315, -1420), (6388,
    -5116, -5755)), 4, 1, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0238 : BasePool := (.node gPool8p22_pool22Part0236
    gPool8p22_pool22Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0239 : BasePool := (.leaf ⟨((-6451, -7568, -1100), (6160,
    -5995, 5120),
    (-4532, 2624, 8525)), 4, 1, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0240 : BasePool := (.leaf ⟨((-4165, 1180, -9020), (9068,
    -251, -4220),
    (-724, -9932, -965)), 4, 1, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0241 : BasePool := (.node gPool8p22_pool22Part0239
    gPool8p22_pool22Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0242 : BasePool := (.node gPool8p22_pool22Part0238
    gPool8p22_pool22Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0243 : BasePool := (.leaf ⟨((4987, -2884, 8180), (4684,
    8837,
    260), (-7300, 3700, 5755)), 4, 1, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0244 : BasePool := (.leaf ⟨((5611, 848, 8240), (-2320,
    9715,
    580),
    (-7952, -2236, 5645)), 4, 1, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0245 : BasePool := (.node gPool8p22_pool22Part0243
    gPool8p22_pool22Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0246 : BasePool := (.leaf ⟨((5381, 5908, -6020), (-8260,
    2245,
    -5180), (-1708, 7756, 6085)), 4, 1, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0247 : BasePool := (.leaf ⟨((-5243, 3476, -7780), (7676,
    5893,
    -2540), (3700, -7300, -5755)), 4, 1, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0248 : BasePool := (.node gPool8p22_pool22Part0246
    gPool8p22_pool22Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0249 : BasePool := (.node gPool8p22_pool22Part0245
    gPool8p22_pool22Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0250 : BasePool := (.node gPool8p22_pool22Part0242
    gPool8p22_pool22Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0251 : BasePool := (.node gPool8p22_pool22Part0235
    gPool8p22_pool22Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0252 : BasePool := (.node gPool8p22_pool22Part0220
    gPool8p22_pool22Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0253 : BasePool := (.node gPool8p22_pool22Part0189
    gPool8p22_pool22Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0254 : BasePool := (.node gPool8p22_pool22Part0126
    gPool8p22_pool22Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0255 : BasePool := (.leaf ⟨((7085, -6920, 1420), (1928,
    3829, 9040), (-6796, -6128, 4045)), 4, 1, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0256 : BasePool := (.leaf ⟨((1019, -4820, -8708), (-4292,
    7685, -4756), (8980, 4220, -1285)), 4, 2, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0257 : BasePool := (.node gPool8p22_pool22Part0255
    gPool8p22_pool22Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0258 : BasePool := (.leaf ⟨((8693, 2320, -4376), (-3760,
    8845, -2780), (3224, 4060, 8557)), 4, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0259 : BasePool := (.leaf ⟨((-2299, -2780, -9332),
    (-3668,
    -8635, 3476), (-9020, 4220, 965)), 4, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0260 : BasePool := (.node gPool8p22_pool22Part0258
    gPool8p22_pool22Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0261 : BasePool := (.node gPool8p22_pool22Part0257
    gPool8p22_pool22Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0262 : BasePool := (.leaf ⟨((-9925, -620, -1100), (1156,
    -955, -9892), (508, -9940, 1019)), 4, 2,
    4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0263 : BasePool := (.leaf ⟨((-2989, -8780, -3752),
    (-9548,
    2765, 1136), (40, 3920, -9205)), 4, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0264 : BasePool := (.node gPool8p22_pool22Part0262
    gPool8p22_pool22Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0265 : BasePool := (.leaf ⟨((4619, 5200, 7192), (2192,
    -8525, 4756), (8600, -620, -5075)), 4, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0266 : BasePool := (.leaf ⟨((5075, -6380, 5800), (-7724,
    -6355, -232), (3832, -4360, -8149)), 4, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0267 : BasePool := (.node gPool8p22_pool22Part0265
    gPool8p22_pool22Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0268 : BasePool := (.node gPool8p22_pool22Part0264
    gPool8p22_pool22Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0269 : BasePool := (.node gPool8p22_pool22Part0261
    gPool8p22_pool22Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0270 : BasePool := (.leaf ⟨((-7381, -4760, 4792), (-3592,
    -3245, -8756), (5720, -8180,
    685)), 4, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0271 : BasePool := (.leaf ⟨((-5365, 2320, -8120), (8336,
    2995, -4652), (1352, -9260,
    -3539)), 4, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0272 : BasePool := (.node gPool8p22_pool22Part0270
    gPool8p22_pool22Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0273 : BasePool := (.leaf ⟨((-8581, -4700, 2092), (-3308,
    1925, -9244), (3940,
    -8620, -3205)), 4, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0274 : BasePool := (.leaf ⟨((6955, 5720, -4360), (-6136,
    1555, -7748), (-3752,
    8060, 4589)), 4, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0275 : BasePool := (.node gPool8p22_pool22Part0273
    gPool8p22_pool22Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0276 : BasePool := (.node gPool8p22_pool22Part0272
    gPool8p22_pool22Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0277 : BasePool := (.leaf ⟨((4819, 8600, -1708), (5608,
    -1525,
    8144), (6740, -4880, -5555)), 4, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0278 : BasePool := (.leaf ⟨((-773, -9940, 836), (1660,
    -955,
    -9820),
    (9836, -620, 1723)), 4, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0279 : BasePool := (.node gPool8p22_pool22Part0277
    gPool8p22_pool22Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0280 : BasePool := (.leaf ⟨((-10003, 40, 196), (40,
    -9205,
    3920),
    (196, 3920, 9203)), 4, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0281 : BasePool := (.leaf ⟨((9467, -1100, -3044), (-2660,
    -8005, -5380),
    (-1844, 5900, -7867)), 4, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0282 : BasePool := (.node gPool8p22_pool22Part0280
    gPool8p22_pool22Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0283 : BasePool := (.node gPool8p22_pool22Part0279
    gPool8p22_pool22Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0284 : BasePool := (.node gPool8p22_pool22Part0276
    gPool8p22_pool22Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0285 : BasePool := (.node gPool8p22_pool22Part0269
    gPool8p22_pool22Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0286 : BasePool := (.leaf ⟨((-4165, -8780,
    2380), (4156, -4165, -8092), (8092, -2380, 5381)), 4, 2, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0287 : BasePool := (.leaf ⟨((-1165, -9920,
    580), (6944, -395, 7192), (-7108, 1240, 6931)), 4, 2, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0288 : BasePool := (.node gPool8p22_pool22Part0286
    gPool8p22_pool22Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0289 : BasePool := (.leaf ⟨((-9293, -1420,
    -3424), (3700, -2995, -8800), (224, -9440, 3307)), 4, 2, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0290 : BasePool := (.leaf ⟨((-7885, -6080,
    -980), (-1504, 3445, -9272), (5972, -7160, -3629)), 4, 2, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0291 : BasePool := (.node gPool8p22_pool22Part0289
    gPool8p22_pool22Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0292 : BasePool := (.node gPool8p22_pool22Part0288
    gPool8p22_pool22Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0293 : BasePool := (.leaf ⟨((4525, -2380, 8600), (4276,
    -7885, -4432), (7832, 5680, -2549)), 4, 2, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0294 : BasePool := (.leaf ⟨((3781, 9020, 2108), (-8908,
    4165, -1844), (-2540, -1180, 9605)), 4, 2, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0295 : BasePool := (.node gPool8p22_pool22Part0293
    gPool8p22_pool22Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0296 : BasePool := (.leaf ⟨((4613, 6820, -5684), (8780,
    -2555, 4060), (1316, -6860, -7163)), 4, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0297 : BasePool := (.leaf ⟨((-7085, -5620, 4280), (-4684,
    8275, 3112), (-5288, 200, -8491)), 4, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0298 : BasePool := (.node gPool8p22_pool22Part0296
    gPool8p22_pool22Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0299 : BasePool := (.node gPool8p22_pool22Part0295
    gPool8p22_pool22Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0300 : BasePool := (.node gPool8p22_pool22Part0292
    gPool8p22_pool22Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0301 : BasePool := (.leaf ⟨((2419, 3620, 9008), (-9692,
    365,
    2456), (560, -9320, 3595)), 4, 3, 1,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0302 : BasePool := (.leaf ⟨((-5837, -6640, -4684), (400,
    -5995, 8000), (-8116, 4480, 3763)), 4, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0303 : BasePool := (.node gPool8p22_pool22Part0301
    gPool8p22_pool22Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0304 : BasePool := (.leaf ⟨((5365, 8120, -2320), (-3256,
    4525, 8308), (7792, -3700, 5069)), 4, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0305 : BasePool := (.leaf ⟨((2285, 8680, 4420), (-9176,
    395,
    3968), (3268, -4960, 8051)), 4, 3, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0306 : BasePool := (.node gPool8p22_pool22Part0304
    gPool8p22_pool22Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0307 : BasePool := (.node gPool8p22_pool22Part0303
    gPool8p22_pool22Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0308 : BasePool := (.leaf ⟨((-4165, -3980, -8180),
    (-3364,
    -7685, 5452), (-8452, 5020, 1861)), 4, 3, 14,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0309 : BasePool := (.leaf ⟨((4973, 8680, -164), (6040,
    -3595, -7120), (-6236, 3440, -7027)), 4, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0310 : BasePool := (.node gPool8p22_pool22Part0308
    gPool8p22_pool22Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0311 : BasePool := (.leaf ⟨((-6349, -5600, 5332), (-7168,
    1675, -6776), (2900, -8120, -5075)), 4, 3, 15,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0312 : BasePool := (.leaf ⟨((-8051, -2320, 5468), (-3632,
    -5365, -7624), (4700, -8120, 3475)), 4, 3, 17,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0313 : BasePool := (.node gPool8p22_pool22Part0311
    gPool8p22_pool22Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0314 : BasePool := (.node gPool8p22_pool22Part0310
    gPool8p22_pool22Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0315 : BasePool := (.node gPool8p22_pool22Part0307
    gPool8p22_pool22Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0316 : BasePool := (.node gPool8p22_pool22Part0300
    gPool8p22_pool22Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0317 : BasePool := (.node gPool8p22_pool22Part0285
    gPool8p22_pool22Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0318 : BasePool := (.leaf ⟨((4147, 140, 9104), (7540,
    5555,
    -3520),
    (-5104, 8320, 2197)), 4, 3, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0319 : BasePool := (.leaf ⟨((-5485, 2020, -8120), (2204,
    9715, 928), (8072,
    -1280, -5771)), 4, 3, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0320 : BasePool := (.node gPool8p22_pool22Part0318
    gPool8p22_pool22Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0321 : BasePool := (.leaf ⟨((-6971, -6700, -2572),
    (-1828,
    5125, -8396),
    (6940, -5380, -4795)), 4, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0322 : BasePool := (.leaf ⟨((4819, 8120, 3308), (-8392,
    5365, -944), (-2540,
    -2320, 9395)), 4, 3, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0323 : BasePool := (.node gPool8p22_pool22Part0321
    gPool8p22_pool22Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0324 : BasePool := (.node gPool8p22_pool22Part0320
    gPool8p22_pool22Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0325 : BasePool := (.leaf ⟨((5491, 5600, 6212), (-5312,
    8075,
    -2584), (-6460, -1880, 7405)), 4, 3, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0326 : BasePool := (.leaf ⟨((1805, 9220, -3440), (6404,
    1555,
    7528), (7472, -3560, -5621)), 4, 3, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0327 : BasePool := (.node gPool8p22_pool22Part0325
    gPool8p22_pool22Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0328 : BasePool := (.leaf ⟨((-3829, -6920, -6128), (1928,
    -7085, 6796), (-9040, 1420, 4045)), 4, 3, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0329 : BasePool := (.leaf ⟨((-1861, -8660, -4652), (-452,
    4805, -8764), (9820, -1420, -1285)), 4, 3, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0330 : BasePool := (.node gPool8p22_pool22Part0328
    gPool8p22_pool22Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0331 : BasePool := (.node gPool8p22_pool22Part0327
    gPool8p22_pool22Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0332 : BasePool := (.node gPool8p22_pool22Part0324
    gPool8p22_pool22Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0333 : BasePool := (.leaf ⟨((7085,
    -4280, 5620), (-3016, 5365, 7888), (-6388, -7280, 2509)), 4, 3, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0334 : BasePool := (.leaf ⟨((-6035,
    -7480, 2780), (-3016, 5365, 7888), (-7388, 3920, -5491)), 4, 3, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0335 : BasePool := (.node gPool8p22_pool22Part0333
    gPool8p22_pool22Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0336 : BasePool := (.leaf ⟨((3851, -200, 9232), (-8632,
    3475, 3676), (-3280, -9380, 1165)), 4, 3, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0337 : BasePool := (.leaf ⟨((1165, 5180, 8480), (8252,
    -5261, 2080), (5536, 6752, -4885)), 4, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0338 : BasePool := (.node gPool8p22_pool22Part0336
    gPool8p22_pool22Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0339 : BasePool := (.node gPool8p22_pool22Part0335
    gPool8p22_pool22Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0340 : BasePool := (.leaf ⟨((9349, 668, 3500), (-1420,
    -8315, 5380), (3268, -5524, -7675)), 4, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0341 : BasePool := (.leaf ⟨((6451, 4532, -6160), (1100,
    -8525, -5120), (-7568, 2624, -5995)), 4, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0342 : BasePool := (.node gPool8p22_pool22Part0340
    gPool8p22_pool22Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0343 : BasePool := (.leaf ⟨((-6635, -2320, -7120),
    (-7472,
    1421, 6500), (-496, 9628, -2675)), 4, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0344 : BasePool := (.leaf ⟨((4147, 9104, 140), (5104,
    -2197,
    -8320), (-7540, 3520, -5555)), 4, 4, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0345 : BasePool := (.node gPool8p22_pool22Part0343
    gPool8p22_pool22Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0346 : BasePool := (.node gPool8p22_pool22Part0342
    gPool8p22_pool22Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0347 : BasePool := (.node gPool8p22_pool22Part0339
    gPool8p22_pool22Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0348 : BasePool := (.node gPool8p22_pool22Part0332
    gPool8p22_pool22Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0349 : BasePool := (.leaf ⟨((-9677, -64, 2540), (-2464,
    2677, -9320), (-620, -9640, -2605)),
    4, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0350 : BasePool := (.leaf ⟨((-5965, -4880, -6380),
    (-7888,
    2059, 5800), (-1516, 8488, -5075)), 4,
    4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0351 : BasePool := (.node gPool8p22_pool22Part0349
    gPool8p22_pool22Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0352 : BasePool := (.leaf ⟨((-8747, -3304, 3560), (2696,
    2797, 9220), (-4040, 9020, -1555)),
    4, 4, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0353 : BasePool := (.leaf ⟨((8693, -3224, 3760), (-4376,
    -8557, 2780), (2320, -4060, -8845)), 4,
    4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0354 : BasePool := (.node gPool8p22_pool22Part0352
    gPool8p22_pool22Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0355 : BasePool := (.node gPool8p22_pool22Part0351
    gPool8p22_pool22Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0356 : BasePool := (.leaf ⟨((-6955, -7160, -680), (7192,
    -6931, -580), (-56, -892,
    9965)), 4, 4, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0357 : BasePool := (.leaf ⟨((3731, -1508, 9160), (1180,
    -9715, -2080), (9208, 1856,
    -3445)), 4, 4, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0358 : BasePool := (.node gPool8p22_pool22Part0356
    gPool8p22_pool22Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0359 : BasePool := (.leaf ⟨((5755, 8060, -1420), (-6388,
    5509, 5380), (5116,
    -2188, 8315)), 4, 4, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0360 : BasePool := (.leaf ⟨((-7685, -5020, 3980), (5452,
    -1861, 8180), (-3364,
    8452, 4165)), 4, 4, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0361 : BasePool := (.node gPool8p22_pool22Part0359
    gPool8p22_pool22Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0362 : BasePool := (.node gPool8p22_pool22Part0358
    gPool8p22_pool22Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0363 : BasePool := (.node gPool8p22_pool22Part0355
    gPool8p22_pool22Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0364 : BasePool := (.leaf ⟨((-2165, -4480, -8680), (9632,
    499, -2660), (1624, -8932, 4205)), 4, 4, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0365 : BasePool := (.leaf ⟨((5933, 8056, -20), (7256,
    -5333,
    4360), (3500, -2600, -9005)), 4, 4, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0366 : BasePool := (.node gPool8p22_pool22Part0364
    gPool8p22_pool22Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0367 : BasePool := (.leaf ⟨((493, -1624, 9860), (-6824,
    7157,
    1520), (-7300, -6800, -755)), 4, 4, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0368 : BasePool := (.leaf ⟨((9979, 428, -580), (-700,
    7675,
    -6380),
    (172, 6404, 7685)), 4, 4, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0369 : BasePool := (.node gPool8p22_pool22Part0367
    gPool8p22_pool22Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0370 : BasePool := (.node gPool8p22_pool22Part0366
    gPool8p22_pool22Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0371 : BasePool := (.leaf ⟨((8045, -2660, 5320), (5852,
    1939,
    -7880), (1064, 9448, 3115)), 4, 4, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0372 : BasePool := (.leaf ⟨((-245, -7480, -6640), (200,
    6637, -7484),
    (10000, -316, -13)), 4, 5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0373 : BasePool := (.node gPool8p22_pool22Part0371
    gPool8p22_pool22Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0374 : BasePool := (.leaf ⟨((8075, 5608, -1856), (-5800,
    6931, -4292),
    (-1120, 4540, 8845)), 4, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0375 : BasePool := (.leaf ⟨((-4805, -6076, 6332), (-5620,
    7675, 3100), (-6740,
    -2068, -7099)), 4, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0376 : BasePool := (.node gPool8p22_pool22Part0374
    gPool8p22_pool22Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0377 : BasePool := (.node gPool8p22_pool22Part0373
    gPool8p22_pool22Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0378 : BasePool := (.node gPool8p22_pool22Part0370
    gPool8p22_pool22Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0379 : BasePool := (.node gPool8p22_pool22Part0363
    gPool8p22_pool22Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0380 : BasePool := (.node gPool8p22_pool22Part0348
    gPool8p22_pool22Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0381 : BasePool := (.node gPool8p22_pool22Part0317
    gPool8p22_pool22Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0382 : BasePool := (.leaf ⟨((-5075,
    -7192, -4756), (8600, -4619, -2192), (-620, -5200, 8525)), 4, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0383 : BasePool := (.leaf ⟨((9005, -2600,
    -3500), (1240, 9227, -3664), (4180, 2864, 8627)), 4, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0384 : BasePool := (.node gPool8p22_pool22Part0382
    gPool8p22_pool22Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0385 : BasePool := (.leaf ⟨((-1805,
    -7888, -5884), (8240, 2059, -5288), (5380, -5800, 6125)), 4, 5, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0386 : BasePool := (.leaf ⟨((-8525, 3788,
    -3616), (1100, -5459, -8312), (-5120, -7480, 4235)), 4, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0387 : BasePool := (.node gPool8p22_pool22Part0385
    gPool8p22_pool22Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0388 : BasePool := (.node gPool8p22_pool22Part0384
    gPool8p22_pool22Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0389 : BasePool := (.leaf ⟨((-205, -6860, -7280), (6860,
    5203, -5096), (7280, -5096, 4597)), 4, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0390 : BasePool := (.leaf ⟨((-8635, 5044, -308), (-580,
    -1595, -9860), (-5020, -8492, 1669)), 4, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0391 : BasePool := (.node gPool8p22_pool22Part0389
    gPool8p22_pool22Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0392 : BasePool := (.leaf ⟨((-725, -232, -9976), (-9800,
    1901, 668), (1880, 9820, -365)), 4, 5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0393 : BasePool := (.leaf ⟨((-9845, -280, 1760), (1240,
    -8173, 5636), (1280, 5764, 8077)), 4, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0394 : BasePool := (.node gPool8p22_pool22Part0392
    gPool8p22_pool22Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0395 : BasePool := (.node gPool8p22_pool22Part0391
    gPool8p22_pool22Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0396 : BasePool := (.node gPool8p22_pool22Part0388
    gPool8p22_pool22Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0397 : BasePool := (.leaf ⟨((-3835, -5036, -7748), (2180,
    -8645, 4540), (-8980, 52, 4411)), 4, 5,
    13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0398 : BasePool := (.leaf ⟨((-1555, -5720, -8060),
    (-5720,
    -6133, 5456), (-8060, 5456, -2317)), 4, 5,
    15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0399 : BasePool := (.node gPool8p22_pool22Part0397
    gPool8p22_pool22Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0400 : BasePool := (.leaf ⟨((-755, -7132, -6976), (-1060,
    -6899, 7168), (-9920, 1280, -235)), 4,
    5, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0401 : BasePool := (.leaf ⟨((-3955, -9020, -1760), (9020,
    -3443, -2624), (1760, -2624, 9493)), 4, 5,
    16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0402 : BasePool := (.node gPool8p22_pool22Part0400
    gPool8p22_pool22Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0403 : BasePool := (.node gPool8p22_pool22Part0399
    gPool8p22_pool22Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0404 : BasePool := (.leaf ⟨((-9605, -1324, 2468), (-580,
    -7685, -6380), (2740, -6268,
    7301)), 4, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0405 : BasePool := (.leaf ⟨((4805, -452, 8764), (-8660,
    -1861, 4652), (1420, -9820,
    -1285)), 4, 5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0406 : BasePool := (.node gPool8p22_pool22Part0404
    gPool8p22_pool22Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0407 : BasePool := (.leaf ⟨((9205, 3752, 1136), (-40,
    2989,
    -9548), (-3920, 8780,
    2765)), 4, 5, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0408 : BasePool := (.leaf ⟨((6805, -3280, 6560), (-3280,
    6643, 6724), (-6560, -6724,
    3443)), 4, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0409 : BasePool := (.node gPool8p22_pool22Part0407
    gPool8p22_pool22Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0410 : BasePool := (.node gPool8p22_pool22Part0406
    gPool8p22_pool22Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0411 : BasePool := (.node gPool8p22_pool22Part0403
    gPool8p22_pool22Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0412 : BasePool := (.node gPool8p22_pool22Part0396
    gPool8p22_pool22Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0413 : BasePool := (.leaf ⟨((-8645, 5036, -52), (2180,
    3835, 8980), (4540, 7748, -4411)), 4, 5, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0414 : BasePool := (.leaf ⟨((8845, -2320, -4060), (2960,
    -3947,
    8704), (-3620, -8896, -2803)), 4, 5, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0415 : BasePool := (.node gPool8p22_pool22Part0413
    gPool8p22_pool22Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0416 : BasePool := (.leaf ⟨((-7885, -5312, -3116),
    (-6080,
    5909, 5312), (-980, 6080, -7885)), 4, 5, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0417 : BasePool := (.leaf ⟨((-2245, -2660, -9380),
    (-9100,
    4027,
    1036), (3500, 8764, -3323)), 4, 5, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0418 : BasePool := (.node gPool8p22_pool22Part0416
    gPool8p22_pool22Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0419 : BasePool := (.node gPool8p22_pool22Part0415
    gPool8p22_pool22Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0420 : BasePool := (.leaf ⟨((2605, 2540, 9320),
    (-620, 9677, -2464), (-9640, 64, 2677)), 4, 5, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0421 : BasePool := (.leaf ⟨((-7955, 5180, -3160), (-4220,
    -8467, -3256), (-4360, -1256, 8917)), 4, 5, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0422 : BasePool := (.node gPool8p22_pool22Part0420
    gPool8p22_pool22Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0423 : BasePool := (.leaf ⟨((9845, 1240, -1280),
    (-280, 8173, 5764), (1760, -5636, 8077)), 4, 5, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0424 : BasePool := (.leaf ⟨((1915, 5876, 7868), (9220,
    -3835, 620), (3380, 7132, -6149)), 4, 5, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0425 : BasePool := (.node gPool8p22_pool22Part0423
    gPool8p22_pool22Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0426 : BasePool := (.node gPool8p22_pool22Part0422
    gPool8p22_pool22Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0427 : BasePool := (.node gPool8p22_pool22Part0419
    gPool8p22_pool22Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0428 : BasePool := (.leaf ⟨((-8845,
    -2780, 3760), (-4060, 8557, -3224), (-2320, -4376, -8693)), 4, 5, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0429 : BasePool := (.leaf ⟨((4235,
    -2912, 8584), (-4480, -8909, -812), (7880, -3500, -5075)), 4, 5, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0430 : BasePool := (.node gPool8p22_pool22Part0428
    gPool8p22_pool22Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0431 : BasePool := (.leaf ⟨((-2605, 1684, -9512), (9580,
    1715, -2320), (1240, -9712, -2059)), 4, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0432 : BasePool := (.leaf ⟨((-7685, 4292, -4756), (-3980,
    -9019, -1708), (-5020, 580, 8635)), 4, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0433 : BasePool := (.node gPool8p22_pool22Part0431
    gPool8p22_pool22Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0434 : BasePool := (.node gPool8p22_pool22Part0430
    gPool8p22_pool22Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0435 : BasePool := (.leaf ⟨((-7955, -6040, -580), (-760,
    43,
    9976), (-6020, 7976, -493)), 4, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0436 : BasePool := (.leaf ⟨((9325, 3608, 356), (200, 469,
    -9992), (-3620, 9320, 365)), 4, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0437 : BasePool := (.node gPool8p22_pool22Part0435
    gPool8p22_pool22Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0438 : BasePool := (.leaf ⟨((-9485, -892, 3056), (2180,
    -8819, 4192), (2320, 4640, 8555)), 4, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0439 : BasePool := (.leaf ⟨((5845, -1960, 7880), (8120,
    1363, -5684), (40, 9716, 2387)), 4, 6, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0440 : BasePool := (.node gPool8p22_pool22Part0438
    gPool8p22_pool22Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0441 : BasePool := (.node gPool8p22_pool22Part0437
    gPool8p22_pool22Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0442 : BasePool := (.node gPool8p22_pool22Part0434
    gPool8p22_pool22Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0443 : BasePool := (.node gPool8p22_pool22Part0427
    gPool8p22_pool22Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0444 : BasePool := (.node gPool8p22_pool22Part0412
    gPool8p22_pool22Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0445 : BasePool := (.leaf ⟨((3115, 8984, -3112), (-6520,
    -365, -7580), (-6920, 4388, 5741)),
    4, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0446 : BasePool := (.leaf ⟨((-9515, 2072, -2296), (3080,
    7021, -6428), (280, -6820, -7315)), 4, 6,
    7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0447 : BasePool := (.node gPool8p22_pool22Part0445
    gPool8p22_pool22Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0448 : BasePool := (.leaf ⟨((-9365, 2864, 2048), (-80,
    5645,
    -8260), (-3520, -7748, -5261)), 4, 6,
    7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0449 : BasePool := (.leaf ⟨((9205, -3160, -2320), (3160,
    2477, 9164), (-2320, -9164, 3277)), 4, 6, 14,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0450 : BasePool := (.node gPool8p22_pool22Part0448
    gPool8p22_pool22Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0451 : BasePool := (.node gPool8p22_pool22Part0447
    gPool8p22_pool22Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0452 : BasePool := (.leaf ⟨((4805, -6740, 5620), (-4060,
    3973, 8236), (-7780, -6236, -827)),
    4, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0453 : BasePool := (.leaf ⟨((4595, 5188, 7216), (-8260,
    5491, 1312), (-3280, -6560, 6805)), 4, 6,
    19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0454 : BasePool := (.node gPool8p22_pool22Part0452
    gPool8p22_pool22Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0455 : BasePool := (.leaf ⟨((-2995, -8336, -4652),
    (-2320,
    5365, -8120), (9260, -1352, -3539)),
    4, 6, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0456 : BasePool := (.leaf ⟨((9715, -928, 2204), (-1280,
    5771, 8072), (-2020, -8120, 5485)), 4, 6,
    21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0457 : BasePool := (.node gPool8p22_pool22Part0455
    gPool8p22_pool22Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0458 : BasePool := (.node gPool8p22_pool22Part0454
    gPool8p22_pool22Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0459 : BasePool := (.node gPool8p22_pool22Part0451
    gPool8p22_pool22Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0460 : BasePool := (.leaf ⟨((6395, 4180, 6460), (-2660,
    9083, -3244), (-7220,
    356, 6917)), 4, 6, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0461 : BasePool := (.leaf ⟨((-6635, 7472, -496), (2320,
    1421, -9628), (-7120, -6500,
    -2675)), 4, 6, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0462 : BasePool := (.node gPool8p22_pool22Part0460
    gPool8p22_pool22Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0463 : BasePool := (.leaf ⟨((-8315, 668, -5524), (-1420,
    9349, 3268), (5380, 3500,
    -7675)), 4, 6, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0464 : BasePool := (.leaf ⟨((-8525, -3616, 3788), (-5120,
    4235, -7480), (1100, -8312,
    -5459)), 4, 6, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0465 : BasePool := (.node gPool8p22_pool22Part0463
    gPool8p22_pool22Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0466 : BasePool := (.node gPool8p22_pool22Part0462
    gPool8p22_pool22Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0467 : BasePool := (.leaf ⟨((6003, 0, -8004), (0, -10005,
    0), (-8004, 0,
    -6003)), 0, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0468 : BasePool := (.leaf ⟨((-7337, -1334, 6670), (-6670,
    3335, -6670), (-1334, -9338,
    -3335)), 1, 4, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0469 : BasePool := (.node gPool8p22_pool22Part0467
    gPool8p22_pool22Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0470 : BasePool := (.leaf ⟨((7245, 6900, 0), (6900,
    -7245,
    0), (0, 0, -10005)), 0,
    0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0471 : BasePool := (.leaf ⟨((-7337, -1334, -6670),
    (-6670,
    3335, 6670), (1334, 9338, -3335)), 2, 4, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0472 : BasePool := (.node gPool8p22_pool22Part0470
    gPool8p22_pool22Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0473 : BasePool := (.node gPool8p22_pool22Part0469
    gPool8p22_pool22Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0474 : BasePool := (.node gPool8p22_pool22Part0466
    gPool8p22_pool22Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0475 : BasePool := (.node gPool8p22_pool22Part0459
    gPool8p22_pool22Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0476 : BasePool := (.leaf ⟨((-7245, 4140, -5520), (4140,
    -3795, -8280),
    (-5520, -8280, 1035)), 0, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0477 : BasePool := (.leaf ⟨((-7245, -5520, -4140),
    (-5520,
    1035, 8280),
    (-4140, 8280, -3795)), 0, 0, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0478 : BasePool := (.node gPool8p22_pool22Part0476
    gPool8p22_pool22Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0479 : BasePool := (.leaf ⟨((1035, -5520, 8280), (-3312,
    7659,
    5520), (-9384, -3312, -1035)), 0, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0480 : BasePool := (.leaf ⟨((3795, -8280, 4140), (8280,
    5037, 2484),
    (-4140, 2484, 8763)), 0, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0481 : BasePool := (.node gPool8p22_pool22Part0479
    gPool8p22_pool22Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0482 : BasePool := (.node gPool8p22_pool22Part0478
    gPool8p22_pool22Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0483 : BasePool := (.leaf ⟨((8855, 3910, 2530), (-4370,
    8855,
    1610), (-1610, -2530, 9545)), 4, 0, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0484 : BasePool := (.leaf ⟨((9545, -2530, 1610), (1610,
    8855, 4370),
    (-2530, -3910, 8855)), 1, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0485 : BasePool := (.node gPool8p22_pool22Part0483
    gPool8p22_pool22Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0486 : BasePool := (.leaf ⟨((5655, 7830, 2610), (-7830,
    4089, 4698),
    (2610, -4698, 8439)), 0, 6, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0487 : BasePool := (.leaf ⟨((5655, 4698, -6786), (7830,
    -5655, 2610), (-2610,
    -6786, -6873)), 0, 5, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0488 : BasePool := (.node gPool8p22_pool22Part0486
    gPool8p22_pool22Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0489 : BasePool := (.node gPool8p22_pool22Part0485
    gPool8p22_pool22Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0490 : BasePool := (.node gPool8p22_pool22Part0482
    gPool8p22_pool22Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0491 : BasePool := (.leaf ⟨((-8439, 4698, 2610), (-4698,
    -4089, -7830), (-2610, -7830, 5655)), 0, 1, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0492 : BasePool := (.leaf ⟨((7245, -6900, 0), (4140,
    4347,
    -8004), (5520, 5796, 6003)), 0, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0493 : BasePool := (.node gPool8p22_pool22Part0491
    gPool8p22_pool22Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0494 : BasePool := (.leaf ⟨((-9657, 174, 2610), (-2610,
    -1305,
    -9570), (174, -9918, 1305)), 0, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0495 : BasePool := (.leaf ⟨((-8845, -4060, -2320), (4060,
    -4205,
    -8120), (2320, -8120, 5365)), 1, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0496 : BasePool := (.node gPool8p22_pool22Part0494
    gPool8p22_pool22Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0497 : BasePool := (.node gPool8p22_pool22Part0493
    gPool8p22_pool22Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0498 : BasePool := (.leaf ⟨((1305, 9918, 174), (-9570,
    1305, -2610), (-2610, 174, 9657)), 0, 5, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0499 : BasePool := (.leaf ⟨((5655, -4698, -6786), (-7830,
    -5655,
    -2610), (-2610, 6786, -6873)), 0, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0500 : BasePool := (.node gPool8p22_pool22Part0498
    gPool8p22_pool22Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0501 : BasePool := (.leaf ⟨((5655, -2610, 7830), (2610,
    -8439, -4698), (7830, 4698, -4089)), 0, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0502 : BasePool := (.leaf ⟨((-5655, -2610, 7830), (6786,
    -6873, 2610), (4698, 6786, 5655)), 0, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0503 : BasePool := (.node gPool8p22_pool22Part0501
    gPool8p22_pool22Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0504 : BasePool := (.node gPool8p22_pool22Part0500
    gPool8p22_pool22Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0505 : BasePool := (.node gPool8p22_pool22Part0497
    gPool8p22_pool22Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0506 : BasePool := (.node gPool8p22_pool22Part0490
    gPool8p22_pool22Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0507 : BasePool := (.node gPool8p22_pool22Part0475
    gPool8p22_pool22Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0508 : BasePool := (.node gPool8p22_pool22Part0444
    gPool8p22_pool22Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0509 : BasePool := (.node gPool8p22_pool22Part0381
    gPool8p22_pool22Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22Part0510 : BasePool := (.node gPool8p22_pool22Part0254
    gPool8p22_pool22Part0509)

/-- Generated certificate root. -/
noncomputable def pool22 : BasePool := gPool8p22_pool22Part0510

theorem pool22_ok : poolValid 23 29 dirs23 dirs29 pool22 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
