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
noncomputable abbrev gPool8p22_pool22_part_0000 : BasePool := (.leaf ⟨((-9595, -2660, 980), (2828,
    -9221, 2660), (196, 2828, 9595)), 3, 1, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0001 : BasePool := (.leaf ⟨((4211, 8848, -2020), (4880,
    -4085,
    -7720), (-7652, 2264, -6035)), 3, 1, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0002 : BasePool := (.node gPool8p22_pool22_part_0000
    gPool8p22_pool22_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0003 : BasePool := (.leaf ⟨((-8909, -4480, -812), (-2912,
    4235, 8584), (-3500, 7880, -5075)), 3, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0004 : BasePool := (.leaf ⟨((-2765, -8320, -4820), (9376,
    -3445,
    568), (-2132, -4360, 8749)), 3, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0005 : BasePool := (.node gPool8p22_pool22_part_0003
    gPool8p22_pool22_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0006 : BasePool := (.node gPool8p22_pool22_part_0002
    gPool8p22_pool22_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0007 : BasePool := (.leaf ⟨((-7685, -580, -6380),
    (-1324, -9605, 2468), (-6268, 2740, 7301)), 3, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0008 : BasePool := (.leaf ⟨((-9395, 3380, 640), (2764,
    8525, -4448), (-2048, -4000, -8939)), 3, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0009 : BasePool := (.node gPool8p22_pool22_part_0007
    gPool8p22_pool22_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0010 : BasePool := (.leaf ⟨((-5653, -3440, -7504),
    (8240, -1805, -5380), (496, -9220, 3853)), 3, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0011 : BasePool := (.leaf ⟨((7829, 6160, -928), (-5872,
    7795, 2204), (2080, -1180, 9715)), 3, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0012 : BasePool := (.node gPool8p22_pool22_part_0010
    gPool8p22_pool22_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0013 : BasePool := (.node gPool8p22_pool22_part_0009
    gPool8p22_pool22_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0014 : BasePool := (.node gPool8p22_pool22_part_0006
    gPool8p22_pool22_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0015 : BasePool := (.leaf ⟨((-9293,
    -3700, -224), (-1420, 2995, 9440), (-3424, 8800, -3307)), 3, 2, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0016 : BasePool := (.leaf ⟨((-1331, -400,
    -9908), (9808, -1525, -1256), (-1460, -9880, 595)), 3, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0017 : BasePool := (.node gPool8p22_pool22_part_0015
    gPool8p22_pool22_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0018 : BasePool := (.leaf ⟨((-9221,
    2660, -2828), (-2828, -9595, 196), (-2660, 980, 9595)), 3, 2, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0019 : BasePool := (.leaf ⟨((-5645, -5020,
    -6560), (6244, -7795, 592), (-5408, -3760, 7531)), 3, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0020 : BasePool := (.node gPool8p22_pool22_part_0018
    gPool8p22_pool22_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0021 : BasePool := (.node gPool8p22_pool22_part_0017
    gPool8p22_pool22_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0022 : BasePool := (.leaf ⟨((-7315, 280, -6820), (-2296,
    -9515, 2072), (-6428, 3080, 7021)), 3, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0023 : BasePool := (.leaf ⟨((9845, 280, 1760), (-1576,
    -3245, 9332), (832, -9460, -3149)), 3, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0024 : BasePool := (.node gPool8p22_pool22_part_0022
    gPool8p22_pool22_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0025 : BasePool := (.leaf ⟨((-7445, 1280, -6560), (6016,
    -2995, -7412), (-2912, -9460, 1459)), 3, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0026 : BasePool := (.leaf ⟨((-4885, -8480, -2080),
    (-5536,
    1165, 8252), (-6752, 5180, -5261)), 3, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0027 : BasePool := (.node gPool8p22_pool22_part_0025
    gPool8p22_pool22_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0028 : BasePool := (.node gPool8p22_pool22_part_0024
    gPool8p22_pool22_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0029 : BasePool := (.node gPool8p22_pool22_part_0021
    gPool8p22_pool22_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0030 : BasePool := (.node gPool8p22_pool22_part_0014
    gPool8p22_pool22_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0031 : BasePool := (.leaf ⟨((4915, 1280, 8620), (-8704,
    235,
    4928), (428, -9920, 1229)), 3,
    2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0032 : BasePool := (.leaf ⟨((8315, 1420, -5380), (-5116,
    5755, -6388), (2188, 8060, 5509)), 3, 2, 15,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0033 : BasePool := (.node gPool8p22_pool22_part_0031
    gPool8p22_pool22_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0034 : BasePool := (.leaf ⟨((-3563, -9040, -2384), (6800,
    -755, -7300), (6416, -4220, 6413)), 3, 2,
    15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0035 : BasePool := (.leaf ⟨((2771, -1880, 9428), (-9272,
    -3115, 2104), (2540, -9320, -2605)), 3, 2, 15,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0036 : BasePool := (.node gPool8p22_pool22_part_0034
    gPool8p22_pool22_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0037 : BasePool := (.node gPool8p22_pool22_part_0033
    gPool8p22_pool22_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0038 : BasePool := (.leaf ⟨((1915, 3380, 9220), (-7844,
    -5125, 3508), (5908, -7900, 1669)),
    3, 2, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0039 : BasePool := (.leaf ⟨((-7237, -6740, -1516), (580,
    1595, -9860), (6884, -7220, -763)), 3, 2,
    17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0040 : BasePool := (.node gPool8p22_pool22_part_0038
    gPool8p22_pool22_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0041 : BasePool := (.leaf ⟨((-9107, 2660, -3176), (-4060,
    -4205, 8120), (824, 8680, 4907)), 3, 2,
    18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0042 : BasePool := (.leaf ⟨((-7685, 3980, 5020), (3364,
    -4165, 8452), (5452, 8180, 1861)), 3, 2, 18,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0043 : BasePool := (.node gPool8p22_pool22_part_0041
    gPool8p22_pool22_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0044 : BasePool := (.node gPool8p22_pool22_part_0040
    gPool8p22_pool22_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0045 : BasePool := (.node gPool8p22_pool22_part_0037
    gPool8p22_pool22_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0046 : BasePool := (.leaf ⟨((9715, -580, 2320), (956,
    -7955,
    -5992), (2192, 6040,
    -7669)), 3, 2, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0047 : BasePool := (.leaf ⟨((9715, -580, 2320), (2236,
    5645,
    -7952), (-848, 8240, 5611)),
    3, 2, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0048 : BasePool := (.node gPool8p22_pool22_part_0046
    gPool8p22_pool22_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0049 : BasePool := (.leaf ⟨((8917, -3160, 3256), (-4360,
    -7955, 4220), (1256, -5180,
    -8467)), 3, 2, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0050 : BasePool := (.leaf ⟨((1019, 8980, 4292), (8708,
    1285,
    -4756), (-4820, 4220,
    -7685)), 3, 2, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0051 : BasePool := (.node gPool8p22_pool22_part_0049
    gPool8p22_pool22_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0052 : BasePool := (.node gPool8p22_pool22_part_0048
    gPool8p22_pool22_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0053 : BasePool := (.leaf ⟨((8389, -1060, -5348), (-5452,
    -1595, -8236),
    (20, 9820, -1915)), 3, 2, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0054 : BasePool := (.leaf ⟨((-8261, 1460, 5452), (-3748,
    -8645, -3364), (4220,
    -4820, 7685)), 3, 2, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0055 : BasePool := (.node gPool8p22_pool22_part_0053
    gPool8p22_pool22_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0056 : BasePool := (.leaf ⟨((-9019, 1900, -3892), (4292,
    5125, -7444), (580,
    -8380, -5435)), 3, 2, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0057 : BasePool := (.leaf ⟨((9037, -3916, -1760), (3916,
    5837, 7120), (-1760,
    -7120, 6805)), 3, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0058 : BasePool := (.node gPool8p22_pool22_part_0056
    gPool8p22_pool22_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0059 : BasePool := (.node gPool8p22_pool22_part_0055
    gPool8p22_pool22_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0060 : BasePool := (.node gPool8p22_pool22_part_0052
    gPool8p22_pool22_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0061 : BasePool := (.node gPool8p22_pool22_part_0045
    gPool8p22_pool22_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0062 : BasePool := (.node gPool8p22_pool22_part_0030
    gPool8p22_pool22_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0063 : BasePool := (.leaf ⟨((-7237, 1516,
    6740), (6884, 763, 7220), (580, 9860, -1595)), 3, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0064 : BasePool := (.leaf ⟨((7885, -5680, 2380),
    (4432, 2549, -8600), (4276, 7832, 4525)), 3, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0065 : BasePool := (.node gPool8p22_pool22_part_0063
    gPool8p22_pool22_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0066 : BasePool := (.leaf ⟨((-6035, -7720, 2020),
    (6712, -3541, 6520), (-4316, 5288, 7315)), 3, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0067 : BasePool := (.leaf ⟨((-5387, -4984, -6800),
    (-1784, -7213, 6700), (-8240, 4820, 2995)), 3, 4, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0068 : BasePool := (.node gPool8p22_pool22_part_0066
    gPool8p22_pool22_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0069 : BasePool := (.node gPool8p22_pool22_part_0065
    gPool8p22_pool22_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0070 : BasePool := (.leaf ⟨((-6061,
    -2552, -7540), (-7960, 2005, 5720), (52, 9464, -3245)), 3, 4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0071 : BasePool := (.leaf ⟨((-4843, -8576,
    1760), (7424, -2957, 6020), (-4640, 4220, 7795)), 3, 4, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0072 : BasePool := (.node gPool8p22_pool22_part_0070
    gPool8p22_pool22_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0073 : BasePool := (.leaf ⟨((8429, 5128,
    -1660), (-4840, 5845, -6520), (-2372, 6296, 7405)), 3, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0074 : BasePool := (.leaf ⟨((9515, 280, 3080),
    (2632, 4499, -8540), (-1624, 8932, 4205)), 3, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0075 : BasePool := (.node gPool8p22_pool22_part_0073
    gPool8p22_pool22_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0076 : BasePool := (.node gPool8p22_pool22_part_0072
    gPool8p22_pool22_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0077 : BasePool := (.node gPool8p22_pool22_part_0069
    gPool8p22_pool22_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0078 : BasePool := (.leaf ⟨((3853, 8996, 2080), (4004,
    403,
    -9160), (-8320, 4360, -3445)), 3, 4, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0079 : BasePool := (.leaf ⟨((-5837, -4684, 6640), (8116,
    -3763, 4480), (400, 8000, 5995)), 3, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0080 : BasePool := (.node gPool8p22_pool22_part_0078
    gPool8p22_pool22_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0081 : BasePool := (.leaf ⟨((1211, -8348, -5380), (-1900,
    5125, -8380), (9748, 2036, -965)), 3, 4, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0082 : BasePool := (.leaf ⟨((-9491, 188, 3160), (580,
    -9715,
    2320), (3112, 2384, 9205)), 3, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0083 : BasePool := (.node gPool8p22_pool22_part_0081
    gPool8p22_pool22_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0084 : BasePool := (.node gPool8p22_pool22_part_0080
    gPool8p22_pool22_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0085 : BasePool := (.leaf ⟨((-3571, -2372, -9040), (580,
    -9715, 2320), (-9328, 304, 3605)), 3, 4, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0086 : BasePool := (.leaf ⟨((1285, 4220, 8980), (-7028,
    6779, -2180), (-7004, -6028, 3835)), 3, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0087 : BasePool := (.node gPool8p22_pool22_part_0085
    gPool8p22_pool22_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0088 : BasePool := (.leaf ⟨((5645, 6940, -4480), (4892,
    -7181, -4960), (-6656, 608, -7445)), 3, 4, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0089 : BasePool := (.leaf ⟨((3205, 9260, 2020), (-5212,
    -59,
    8540), (7916, -3788, 4805)), 3, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0090 : BasePool := (.node gPool8p22_pool22_part_0088
    gPool8p22_pool22_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0091 : BasePool := (.node gPool8p22_pool22_part_0087
    gPool8p22_pool22_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0092 : BasePool := (.node gPool8p22_pool22_part_0084
    gPool8p22_pool22_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0093 : BasePool := (.node gPool8p22_pool22_part_0077
    gPool8p22_pool22_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0094 : BasePool := (.leaf ⟨((-4165, -8180, 3980), (8452,
    -1861, 5020), (-3364, 5452,
    7685)), 3, 4, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0095 : BasePool := (.leaf ⟨((-3539, 4652, -8120), (-9260,
    -2995, 2320), (-1352, 8336,
    5365)), 3, 4, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0096 : BasePool := (.node gPool8p22_pool22_part_0094
    gPool8p22_pool22_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0097 : BasePool := (.leaf ⟨((5515, 680, 8320), (1432,
    -9901,
    -140), (8224, 1268,
    -5555)), 3, 4, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0098 : BasePool := (.leaf ⟨((-6773, -7336, 640), (-7064,
    6227, -3380), (2080, -2740,
    -9395)), 3, 4, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0099 : BasePool := (.node gPool8p22_pool22_part_0097
    gPool8p22_pool22_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0100 : BasePool := (.node gPool8p22_pool22_part_0096
    gPool8p22_pool22_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0101 : BasePool := (.leaf ⟨((-5485, -8120, -2020),
    (-8072,
    5771, -1280),
    (2204, 928, -9715)), 3, 4, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0102 : BasePool := (.leaf ⟨((-5555, 6740, -4880), (-1708,
    4819, 8600), (8144,
    5608, -1525)), 3, 4, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0103 : BasePool := (.node gPool8p22_pool22_part_0101
    gPool8p22_pool22_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0104 : BasePool := (.leaf ⟨((-7021, -2072, -6820),
    (-3080,
    9515, 280),
    (6428, 2296, -7315)), 3, 4, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0105 : BasePool := (.leaf ⟨((-4525, -8600, -2380), (1912,
    -3541, 9160),
    (-8716, 3688, 3245)), 3, 4, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0106 : BasePool := (.node gPool8p22_pool22_part_0104
    gPool8p22_pool22_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0107 : BasePool := (.node gPool8p22_pool22_part_0103
    gPool8p22_pool22_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0108 : BasePool := (.node gPool8p22_pool22_part_0100
    gPool8p22_pool22_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0109 : BasePool := (.leaf ⟨((6283, 6656, -4040),
    (4256, -7283, -5380), (-6520, 1660, -7405)), 3, 4, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0110 : BasePool := (.leaf ⟨((-9197, 3896, 580),
    (3704, 8053, 4640), (1340, 4480, -8845)), 3, 4, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0111 : BasePool := (.node gPool8p22_pool22_part_0109
    gPool8p22_pool22_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0112 : BasePool := (.leaf ⟨((-8149, 232, -5800),
    (-4360, 6355, 6380), (3832, 7724, -5075)), 3, 4, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0113 : BasePool := (.leaf ⟨((-8435, 1796, -5072),
    (-5380, -2675, 8000), (80, 9472, 3221)), 3, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0114 : BasePool := (.node gPool8p22_pool22_part_0112
    gPool8p22_pool22_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0115 : BasePool := (.node gPool8p22_pool22_part_0111
    gPool8p22_pool22_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0116 : BasePool := (.leaf ⟨((-9365, 3392,
    -944), (-1280, -781, 9892), (3280, 9380, 1165)), 3, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0117 : BasePool := (.leaf ⟨((7675, -5524, 3268),
    (5380, 8315, 1420), (-3500, 668, 9349)), 3, 5, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0118 : BasePool := (.node gPool8p22_pool22_part_0116
    gPool8p22_pool22_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0119 : BasePool := (.leaf ⟨((-8435, 4352, -3164),
    (-4480, -8939, -352), (-2980, 1120, 9485)), 3, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0120 : BasePool := (.leaf ⟨((9355, -1408, 3256), (-1760,
    6131, 7708), (-3080, -7780, 5485)), 3, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0121 : BasePool := (.node gPool8p22_pool22_part_0119
    gPool8p22_pool22_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0122 : BasePool := (.node gPool8p22_pool22_part_0118
    gPool8p22_pool22_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0123 : BasePool := (.node gPool8p22_pool22_part_0115
    gPool8p22_pool22_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0124 : BasePool := (.node gPool8p22_pool22_part_0108
    gPool8p22_pool22_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0125 : BasePool := (.node gPool8p22_pool22_part_0093
    gPool8p22_pool22_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0126 : BasePool := (.node gPool8p22_pool22_part_0062
    gPool8p22_pool22_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0127 : BasePool := (.leaf ⟨((-725, 9512, 3016), (-9800,
    -109, -2012), (-1880, -3100, 9325)), 3, 5, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0128 : BasePool := (.leaf ⟨((9715, 1508, -1856), (2020,
    -9331, 2992), (-1280, -3280, -9365)), 3, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0129 : BasePool := (.node gPool8p22_pool22_part_0127
    gPool8p22_pool22_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0130 : BasePool := (.leaf ⟨((-9605, -1180, -2540),
    (-2540,
    7493, 6124), (1180, 6524, -7493)), 3, 5, 12,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0131 : BasePool := (.leaf ⟨((5075, 5332, 6776), (2900,
    6349,
    -7168), (-8120, 5600, 1675)), 3, 5, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0132 : BasePool := (.node gPool8p22_pool22_part_0130
    gPool8p22_pool22_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0133 : BasePool := (.node gPool8p22_pool22_part_0129
    gPool8p22_pool22_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0134 : BasePool := (.leaf ⟨((9715, 956, -2192), (-580,
    -7955, -6040), (-2320, 5992, -7669)), 3, 5,
    13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0135 : BasePool := (.leaf ⟨((-2605, 1492, -9544), (8660,
    -4019, -2992), (-4280, -9040, -245)), 3, 5, 14,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0136 : BasePool := (.node gPool8p22_pool22_part_0134
    gPool8p22_pool22_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0137 : BasePool := (.leaf ⟨((6955, -5320, 4840), (5720,
    8173, 764), (-4360, 2236, 8723)), 3, 5, 14,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0138 : BasePool := (.leaf ⟨((8315, -3452, 4364), (4820,
    8389, -2548), (-2780, 4220, 8635)), 3, 5, 16,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0139 : BasePool := (.node gPool8p22_pool22_part_0137
    gPool8p22_pool22_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0140 : BasePool := (.node gPool8p22_pool22_part_0136
    gPool8p22_pool22_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0141 : BasePool := (.node gPool8p22_pool22_part_0133
    gPool8p22_pool22_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0142 : BasePool := (.leaf ⟨((955, 9716, 2188), (-9820,
    1285,
    -1420), (-1660, -2012,
    9659)), 3, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0143 : BasePool := (.leaf ⟨((8275, 4616, -3212), (1880,
    3115, 9320), (5300, -8312, 1709)),
    3, 5, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0144 : BasePool := (.node gPool8p22_pool22_part_0142
    gPool8p22_pool22_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0145 : BasePool := (.leaf ⟨((8555, -4640, -2320), (-4960,
    -8627, -1036), (-1520, 2036,
    -9677)), 3, 5, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0146 : BasePool := (.leaf ⟨((-3445, 568, -9376), (-4360,
    8749, 2132), (8320, 4820,
    -2765)), 3, 5, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0147 : BasePool := (.node gPool8p22_pool22_part_0145
    gPool8p22_pool22_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0148 : BasePool := (.node gPool8p22_pool22_part_0144
    gPool8p22_pool22_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0149 : BasePool := (.leaf ⟨((3835, 8492, -3644), (-9220,
    3781, -892),
    (620, 3700, 9275)), 3, 5, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0150 : BasePool := (.leaf ⟨((5755, 8180, -260), (-7300,
    4987, -4684), (-3700,
    2884, 8837)), 3, 5, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0151 : BasePool := (.node gPool8p22_pool22_part_0149
    gPool8p22_pool22_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0152 : BasePool := (.leaf ⟨((-8845, -2960, 3620), (-2320,
    -3947, -8896),
    (4060, -8704, 2803)), 3, 5, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0153 : BasePool := (.leaf ⟨((3245, 9160, -2380), (-9400,
    2827, -1936),
    (-1100, 2864, 9523)), 3, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0154 : BasePool := (.node gPool8p22_pool22_part_0152
    gPool8p22_pool22_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0155 : BasePool := (.node gPool8p22_pool22_part_0151
    gPool8p22_pool22_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0156 : BasePool := (.node gPool8p22_pool22_part_0148
    gPool8p22_pool22_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0157 : BasePool := (.node gPool8p22_pool22_part_0141
    gPool8p22_pool22_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0158 : BasePool := (.leaf ⟨((8075, 4864,
    -3352), (-1120, 6835, 7220), (5800, -5452, 6061)), 3, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0159 : BasePool := (.leaf ⟨((-9605, 452, 2764),
    (-340, -9989, 452), (2780, 340, 9605)), 3, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0160 : BasePool := (.node gPool8p22_pool22_part_0158
    gPool8p22_pool22_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0161 : BasePool := (.leaf ⟨((9965, -56, -892),
    (680, 6955, 7160), (580, -7192, 6931)), 3, 6, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0162 : BasePool := (.leaf ⟨((-8845, -3620, 2960), (-4060,
    2803, -8704), (2320, -8896, -3947)), 3, 6, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0163 : BasePool := (.node gPool8p22_pool22_part_0161
    gPool8p22_pool22_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0164 : BasePool := (.node gPool8p22_pool22_part_0160
    gPool8p22_pool22_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0165 : BasePool := (.leaf ⟨((-5485, -4376,
    -7132), (8120, -725, -5800), (2020, -8968, 3949)), 3, 6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0166 : BasePool := (.leaf ⟨((8005, -4420, 4060),
    (1100, -5573, -8236), (5900, 7036, -3973)), 3, 6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0167 : BasePool := (.node gPool8p22_pool22_part_0165
    gPool8p22_pool22_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0168 : BasePool := (.leaf ⟨((-7315, -5624,
    -3868), (-6520, 7435, 1520), (2020, 3632, -9101)), 3, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0169 : BasePool := (.leaf ⟨((-245, 9968, -824),
    (6160, -499, -7868), (-7880, -700, -6125)), 3, 6, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0170 : BasePool := (.node gPool8p22_pool22_part_0168
    gPool8p22_pool22_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0171 : BasePool := (.node gPool8p22_pool22_part_0167
    gPool8p22_pool22_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0172 : BasePool := (.node gPool8p22_pool22_part_0164
    gPool8p22_pool22_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0173 : BasePool := (.leaf ⟨((3595, 9320, -560), (7960,
    -3373, -5036), (-4880, 1364, -8627)), 3, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0174 : BasePool := (.leaf ⟨((9715, 1856, -1508), (-1280,
    9365, 3280), (2020, -2992, 9331)), 3, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0175 : BasePool := (.node gPool8p22_pool22_part_0173
    gPool8p22_pool22_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0176 : BasePool := (.leaf ⟨((8075, -5312, -2584), (5600,
    5491, 6212), (-1880, -6460, 7405)), 3, 6, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0177 : BasePool := (.leaf ⟨((-4165, -1844, -8908), (1180,
    9605, -2540), (9020, -2108, -3781)), 3, 6, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0178 : BasePool := (.node gPool8p22_pool22_part_0176
    gPool8p22_pool22_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0179 : BasePool := (.node gPool8p22_pool22_part_0175
    gPool8p22_pool22_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0180 : BasePool := (.leaf ⟨((-7405, -1880, -6460),
    (-5240,
    7637, 3784), (4220, 6184, -6637)), 3, 6, 20,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0181 : BasePool := (.leaf ⟨((6125, 5884, 5288), (5380,
    1805,
    -8240), (-5800, 7888, -2059)), 3, 6, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0182 : BasePool := (.node gPool8p22_pool22_part_0180
    gPool8p22_pool22_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0183 : BasePool := (.leaf ⟨((4525, -3256, 8308), (8120,
    5365, -2320), (-3700, 7792, 5069)), 3, 6, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0184 : BasePool := (.leaf ⟨((8845, 32, -4676), (-4640,
    1301,
    -8768), (580, 9920, 1165)), 3, 6, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0185 : BasePool := (.node gPool8p22_pool22_part_0183
    gPool8p22_pool22_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0186 : BasePool := (.node gPool8p22_pool22_part_0182
    gPool8p22_pool22_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0187 : BasePool := (.node gPool8p22_pool22_part_0179
    gPool8p22_pool22_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0188 : BasePool := (.node gPool8p22_pool22_part_0172
    gPool8p22_pool22_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0189 : BasePool := (.node gPool8p22_pool22_part_0157
    gPool8p22_pool22_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0190 : BasePool := (.leaf ⟨((5755, -5116, 6388), (1420,
    8315, 5380), (-8060,
    -2188, 5509)), 3, 6, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0191 : BasePool := (.leaf ⟨((-8315, -5524, -668), (5380,
    -7675, -3500), (1420,
    -3268, 9349)), 3, 6, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0192 : BasePool := (.node gPool8p22_pool22_part_0190
    gPool8p22_pool22_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0193 : BasePool := (.leaf ⟨((-1595, -9724, 1732), (6380,
    325, 7700),
    (-7540, 2332, 6149)), 3, 6, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0194 : BasePool := (.leaf ⟨((-955, -7580, -6460), (7220,
    -4997, 4796),
    (-6860, -4204, 5947)), 3, 6, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0195 : BasePool := (.node gPool8p22_pool22_part_0193
    gPool8p22_pool22_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0196 : BasePool := (.node gPool8p22_pool22_part_0192
    gPool8p22_pool22_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0197 : BasePool := (.leaf ⟨((-8077, 5764, -1280), (-5636,
    -8173, -1240), (-1760, -280, 9845)), 4, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0198 : BasePool := (.leaf ⟨((-4205, 2660, -8680), (8932,
    -499,
    -4480), (-1624, -9632, -2165)), 4, 1, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0199 : BasePool := (.node gPool8p22_pool22_part_0197
    gPool8p22_pool22_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0200 : BasePool := (.leaf ⟨((-5845, 40, -8120), (4088,
    8659, -2900), (7016, -5012, -5075)), 4, 1, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0201 : BasePool := (.leaf ⟨((3373, 1364, 9320), (-5036,
    8627,
    560), (-7960, -4880, 3595)), 4, 1, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0202 : BasePool := (.node gPool8p22_pool22_part_0200
    gPool8p22_pool22_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0203 : BasePool := (.node gPool8p22_pool22_part_0199
    gPool8p22_pool22_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0204 : BasePool := (.node gPool8p22_pool22_part_0196
    gPool8p22_pool22_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0205 : BasePool := (.leaf ⟨((-1555, -4040,
    -9020), (9848, 139, -1760), (836, -9152, 3955)), 4, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0206 : BasePool := (.leaf ⟨((4987, -484, 8660),
    (1516, -9787, -1420), (8540, 2020, -4805)), 4, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0207 : BasePool := (.node gPool8p22_pool22_part_0205
    gPool8p22_pool22_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0208 : BasePool := (.leaf ⟨((5677, 5036,
    -6520), (8236, -3277, 4640), (200, -8000, -6005)), 4, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0209 : BasePool := (.leaf ⟨((-9349, 3268, 1420),
    (-3500, -7675, -5380), (-668, -5524, 8315)), 4, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0210 : BasePool := (.node gPool8p22_pool22_part_0208
    gPool8p22_pool22_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0211 : BasePool := (.node gPool8p22_pool22_part_0207
    gPool8p22_pool22_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0212 : BasePool := (.leaf ⟨((6227,
    7336, 2740), (7064, -6773, 2080), (3380, 640, -9395)), 4, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0213 : BasePool := (.leaf ⟨((-7829, 6128,
    -1120), (4880, 4915, -7220), (-3872, -6196, -6835)), 4, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0214 : BasePool := (.node gPool8p22_pool22_part_0212
    gPool8p22_pool22_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0215 : BasePool := (.leaf ⟨((1421,
    -7472, -6500), (-2320, -6635, 7120), (-9628, 496, -2675)), 4, 1, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0216 : BasePool := (.leaf ⟨((-5435,
    -8380, -580), (1652, -389, -9860), (8236, -5452, 1595)), 4, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0217 : BasePool := (.node gPool8p22_pool22_part_0215
    gPool8p22_pool22_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0218 : BasePool := (.node gPool8p22_pool22_part_0214
    gPool8p22_pool22_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0219 : BasePool := (.node gPool8p22_pool22_part_0211
    gPool8p22_pool22_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0220 : BasePool := (.node gPool8p22_pool22_part_0204
    gPool8p22_pool22_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0221 : BasePool := (.leaf ⟨((9275, 3700, -620), (3748,
    -9211, 1100), (-164, -1252, -9925)), 4, 1,
    15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0222 : BasePool := (.leaf ⟨((4411, 7748, -4540), (-8980,
    3835, -2180), (52, 5036, 8645)), 4, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0223 : BasePool := (.node gPool8p22_pool22_part_0221
    gPool8p22_pool22_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0224 : BasePool := (.leaf ⟨((-763, -6884, -7220), (-1516,
    7237, -6740), (9860, 580, -1595)), 4, 1, 16,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0225 : BasePool := (.leaf ⟨((-9019, -4292, 580), (-1900,
    5125, 8380), (-3892, 7444, -5435)), 4, 1, 17,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0226 : BasePool := (.node gPool8p22_pool22_part_0224
    gPool8p22_pool22_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0227 : BasePool := (.node gPool8p22_pool22_part_0223
    gPool8p22_pool22_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0228 : BasePool := (.leaf ⟨((9613, -2716, 560), (2716,
    8813,
    -3880), (560, 3880, 9205)), 4,
    1, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0229 : BasePool := (.leaf ⟨((-5515, -5720, -6080),
    (-6248,
    7661, -1540), (5536, 2948, -7795)), 4, 1,
    20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0230 : BasePool := (.node gPool8p22_pool22_part_0228
    gPool8p22_pool22_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0231 : BasePool := (.leaf ⟨((7675, 3500, -5380), (-4388,
    -3259, -8380), (-4684, 8788, -965)), 4,
    1, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0232 : BasePool := (.leaf ⟨((-9901, -1268, -680), (-140,
    5555, -8320), (1432, -8224, -5515)), 4, 1,
    21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0233 : BasePool := (.node gPool8p22_pool22_part_0231
    gPool8p22_pool22_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0234 : BasePool := (.node gPool8p22_pool22_part_0230
    gPool8p22_pool22_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0235 : BasePool := (.node gPool8p22_pool22_part_0227
    gPool8p22_pool22_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0236 : BasePool := (.leaf ⟨((2797, -3304, 9020), (-2696,
    8747, 4040), (-9220,
    -3560, 1555)), 4, 1, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0237 : BasePool := (.leaf ⟨((-5509, 2188, -8060), (5380,
    8315, -1420), (6388,
    -5116, -5755)), 4, 1, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0238 : BasePool := (.node gPool8p22_pool22_part_0236
    gPool8p22_pool22_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0239 : BasePool := (.leaf ⟨((-6451, -7568, -1100), (6160,
    -5995, 5120),
    (-4532, 2624, 8525)), 4, 1, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0240 : BasePool := (.leaf ⟨((-4165, 1180, -9020), (9068,
    -251, -4220),
    (-724, -9932, -965)), 4, 1, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0241 : BasePool := (.node gPool8p22_pool22_part_0239
    gPool8p22_pool22_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0242 : BasePool := (.node gPool8p22_pool22_part_0238
    gPool8p22_pool22_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0243 : BasePool := (.leaf ⟨((4987, -2884, 8180), (4684,
    8837,
    260), (-7300, 3700, 5755)), 4, 1, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0244 : BasePool := (.leaf ⟨((5611, 848, 8240), (-2320,
    9715,
    580),
    (-7952, -2236, 5645)), 4, 1, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0245 : BasePool := (.node gPool8p22_pool22_part_0243
    gPool8p22_pool22_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0246 : BasePool := (.leaf ⟨((5381, 5908, -6020), (-8260,
    2245,
    -5180), (-1708, 7756, 6085)), 4, 1, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0247 : BasePool := (.leaf ⟨((-5243, 3476, -7780), (7676,
    5893,
    -2540), (3700, -7300, -5755)), 4, 1, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0248 : BasePool := (.node gPool8p22_pool22_part_0246
    gPool8p22_pool22_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0249 : BasePool := (.node gPool8p22_pool22_part_0245
    gPool8p22_pool22_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0250 : BasePool := (.node gPool8p22_pool22_part_0242
    gPool8p22_pool22_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0251 : BasePool := (.node gPool8p22_pool22_part_0235
    gPool8p22_pool22_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0252 : BasePool := (.node gPool8p22_pool22_part_0220
    gPool8p22_pool22_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0253 : BasePool := (.node gPool8p22_pool22_part_0189
    gPool8p22_pool22_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0254 : BasePool := (.node gPool8p22_pool22_part_0126
    gPool8p22_pool22_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0255 : BasePool := (.leaf ⟨((7085, -6920, 1420), (1928,
    3829, 9040), (-6796, -6128, 4045)), 4, 1, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0256 : BasePool := (.leaf ⟨((1019, -4820, -8708), (-4292,
    7685, -4756), (8980, 4220, -1285)), 4, 2, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0257 : BasePool := (.node gPool8p22_pool22_part_0255
    gPool8p22_pool22_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0258 : BasePool := (.leaf ⟨((8693, 2320, -4376), (-3760,
    8845, -2780), (3224, 4060, 8557)), 4, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0259 : BasePool := (.leaf ⟨((-2299, -2780, -9332),
    (-3668,
    -8635, 3476), (-9020, 4220, 965)), 4, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0260 : BasePool := (.node gPool8p22_pool22_part_0258
    gPool8p22_pool22_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0261 : BasePool := (.node gPool8p22_pool22_part_0257
    gPool8p22_pool22_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0262 : BasePool := (.leaf ⟨((-9925, -620, -1100), (1156,
    -955, -9892), (508, -9940, 1019)), 4, 2,
    4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0263 : BasePool := (.leaf ⟨((-2989, -8780, -3752),
    (-9548,
    2765, 1136), (40, 3920, -9205)), 4, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0264 : BasePool := (.node gPool8p22_pool22_part_0262
    gPool8p22_pool22_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0265 : BasePool := (.leaf ⟨((4619, 5200, 7192), (2192,
    -8525, 4756), (8600, -620, -5075)), 4, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0266 : BasePool := (.leaf ⟨((5075, -6380, 5800), (-7724,
    -6355, -232), (3832, -4360, -8149)), 4, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0267 : BasePool := (.node gPool8p22_pool22_part_0265
    gPool8p22_pool22_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0268 : BasePool := (.node gPool8p22_pool22_part_0264
    gPool8p22_pool22_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0269 : BasePool := (.node gPool8p22_pool22_part_0261
    gPool8p22_pool22_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0270 : BasePool := (.leaf ⟨((-7381, -4760, 4792), (-3592,
    -3245, -8756), (5720, -8180,
    685)), 4, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0271 : BasePool := (.leaf ⟨((-5365, 2320, -8120), (8336,
    2995, -4652), (1352, -9260,
    -3539)), 4, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0272 : BasePool := (.node gPool8p22_pool22_part_0270
    gPool8p22_pool22_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0273 : BasePool := (.leaf ⟨((-8581, -4700, 2092), (-3308,
    1925, -9244), (3940,
    -8620, -3205)), 4, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0274 : BasePool := (.leaf ⟨((6955, 5720, -4360), (-6136,
    1555, -7748), (-3752,
    8060, 4589)), 4, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0275 : BasePool := (.node gPool8p22_pool22_part_0273
    gPool8p22_pool22_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0276 : BasePool := (.node gPool8p22_pool22_part_0272
    gPool8p22_pool22_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0277 : BasePool := (.leaf ⟨((4819, 8600, -1708), (5608,
    -1525,
    8144), (6740, -4880, -5555)), 4, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0278 : BasePool := (.leaf ⟨((-773, -9940, 836), (1660,
    -955,
    -9820),
    (9836, -620, 1723)), 4, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0279 : BasePool := (.node gPool8p22_pool22_part_0277
    gPool8p22_pool22_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0280 : BasePool := (.leaf ⟨((-10003, 40, 196), (40,
    -9205,
    3920),
    (196, 3920, 9203)), 4, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0281 : BasePool := (.leaf ⟨((9467, -1100, -3044), (-2660,
    -8005, -5380),
    (-1844, 5900, -7867)), 4, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0282 : BasePool := (.node gPool8p22_pool22_part_0280
    gPool8p22_pool22_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0283 : BasePool := (.node gPool8p22_pool22_part_0279
    gPool8p22_pool22_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0284 : BasePool := (.node gPool8p22_pool22_part_0276
    gPool8p22_pool22_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0285 : BasePool := (.node gPool8p22_pool22_part_0269
    gPool8p22_pool22_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0286 : BasePool := (.leaf ⟨((-4165, -8780,
    2380), (4156, -4165, -8092), (8092, -2380, 5381)), 4, 2, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0287 : BasePool := (.leaf ⟨((-1165, -9920,
    580), (6944, -395, 7192), (-7108, 1240, 6931)), 4, 2, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0288 : BasePool := (.node gPool8p22_pool22_part_0286
    gPool8p22_pool22_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0289 : BasePool := (.leaf ⟨((-9293, -1420,
    -3424), (3700, -2995, -8800), (224, -9440, 3307)), 4, 2, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0290 : BasePool := (.leaf ⟨((-7885, -6080,
    -980), (-1504, 3445, -9272), (5972, -7160, -3629)), 4, 2, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0291 : BasePool := (.node gPool8p22_pool22_part_0289
    gPool8p22_pool22_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0292 : BasePool := (.node gPool8p22_pool22_part_0288
    gPool8p22_pool22_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0293 : BasePool := (.leaf ⟨((4525, -2380, 8600), (4276,
    -7885, -4432), (7832, 5680, -2549)), 4, 2, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0294 : BasePool := (.leaf ⟨((3781, 9020, 2108), (-8908,
    4165, -1844), (-2540, -1180, 9605)), 4, 2, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0295 : BasePool := (.node gPool8p22_pool22_part_0293
    gPool8p22_pool22_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0296 : BasePool := (.leaf ⟨((4613, 6820, -5684), (8780,
    -2555, 4060), (1316, -6860, -7163)), 4, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0297 : BasePool := (.leaf ⟨((-7085, -5620, 4280), (-4684,
    8275, 3112), (-5288, 200, -8491)), 4, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0298 : BasePool := (.node gPool8p22_pool22_part_0296
    gPool8p22_pool22_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0299 : BasePool := (.node gPool8p22_pool22_part_0295
    gPool8p22_pool22_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0300 : BasePool := (.node gPool8p22_pool22_part_0292
    gPool8p22_pool22_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0301 : BasePool := (.leaf ⟨((2419, 3620, 9008), (-9692,
    365,
    2456), (560, -9320, 3595)), 4, 3, 1,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0302 : BasePool := (.leaf ⟨((-5837, -6640, -4684), (400,
    -5995, 8000), (-8116, 4480, 3763)), 4, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0303 : BasePool := (.node gPool8p22_pool22_part_0301
    gPool8p22_pool22_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0304 : BasePool := (.leaf ⟨((5365, 8120, -2320), (-3256,
    4525, 8308), (7792, -3700, 5069)), 4, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0305 : BasePool := (.leaf ⟨((2285, 8680, 4420), (-9176,
    395,
    3968), (3268, -4960, 8051)), 4, 3, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0306 : BasePool := (.node gPool8p22_pool22_part_0304
    gPool8p22_pool22_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0307 : BasePool := (.node gPool8p22_pool22_part_0303
    gPool8p22_pool22_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0308 : BasePool := (.leaf ⟨((-4165, -3980, -8180),
    (-3364,
    -7685, 5452), (-8452, 5020, 1861)), 4, 3, 14,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0309 : BasePool := (.leaf ⟨((4973, 8680, -164), (6040,
    -3595, -7120), (-6236, 3440, -7027)), 4, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0310 : BasePool := (.node gPool8p22_pool22_part_0308
    gPool8p22_pool22_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0311 : BasePool := (.leaf ⟨((-6349, -5600, 5332), (-7168,
    1675, -6776), (2900, -8120, -5075)), 4, 3, 15,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0312 : BasePool := (.leaf ⟨((-8051, -2320, 5468), (-3632,
    -5365, -7624), (4700, -8120, 3475)), 4, 3, 17,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0313 : BasePool := (.node gPool8p22_pool22_part_0311
    gPool8p22_pool22_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0314 : BasePool := (.node gPool8p22_pool22_part_0310
    gPool8p22_pool22_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0315 : BasePool := (.node gPool8p22_pool22_part_0307
    gPool8p22_pool22_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0316 : BasePool := (.node gPool8p22_pool22_part_0300
    gPool8p22_pool22_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0317 : BasePool := (.node gPool8p22_pool22_part_0285
    gPool8p22_pool22_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0318 : BasePool := (.leaf ⟨((4147, 140, 9104), (7540,
    5555,
    -3520),
    (-5104, 8320, 2197)), 4, 3, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0319 : BasePool := (.leaf ⟨((-5485, 2020, -8120), (2204,
    9715, 928), (8072,
    -1280, -5771)), 4, 3, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0320 : BasePool := (.node gPool8p22_pool22_part_0318
    gPool8p22_pool22_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0321 : BasePool := (.leaf ⟨((-6971, -6700, -2572),
    (-1828,
    5125, -8396),
    (6940, -5380, -4795)), 4, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0322 : BasePool := (.leaf ⟨((4819, 8120, 3308), (-8392,
    5365, -944), (-2540,
    -2320, 9395)), 4, 3, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0323 : BasePool := (.node gPool8p22_pool22_part_0321
    gPool8p22_pool22_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0324 : BasePool := (.node gPool8p22_pool22_part_0320
    gPool8p22_pool22_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0325 : BasePool := (.leaf ⟨((5491, 5600, 6212), (-5312,
    8075,
    -2584), (-6460, -1880, 7405)), 4, 3, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0326 : BasePool := (.leaf ⟨((1805, 9220, -3440), (6404,
    1555,
    7528), (7472, -3560, -5621)), 4, 3, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0327 : BasePool := (.node gPool8p22_pool22_part_0325
    gPool8p22_pool22_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0328 : BasePool := (.leaf ⟨((-3829, -6920, -6128), (1928,
    -7085, 6796), (-9040, 1420, 4045)), 4, 3, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0329 : BasePool := (.leaf ⟨((-1861, -8660, -4652), (-452,
    4805, -8764), (9820, -1420, -1285)), 4, 3, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0330 : BasePool := (.node gPool8p22_pool22_part_0328
    gPool8p22_pool22_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0331 : BasePool := (.node gPool8p22_pool22_part_0327
    gPool8p22_pool22_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0332 : BasePool := (.node gPool8p22_pool22_part_0324
    gPool8p22_pool22_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0333 : BasePool := (.leaf ⟨((7085,
    -4280, 5620), (-3016, 5365, 7888), (-6388, -7280, 2509)), 4, 3, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0334 : BasePool := (.leaf ⟨((-6035,
    -7480, 2780), (-3016, 5365, 7888), (-7388, 3920, -5491)), 4, 3, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0335 : BasePool := (.node gPool8p22_pool22_part_0333
    gPool8p22_pool22_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0336 : BasePool := (.leaf ⟨((3851, -200, 9232), (-8632,
    3475, 3676), (-3280, -9380, 1165)), 4, 3, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0337 : BasePool := (.leaf ⟨((1165, 5180, 8480), (8252,
    -5261, 2080), (5536, 6752, -4885)), 4, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0338 : BasePool := (.node gPool8p22_pool22_part_0336
    gPool8p22_pool22_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0339 : BasePool := (.node gPool8p22_pool22_part_0335
    gPool8p22_pool22_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0340 : BasePool := (.leaf ⟨((9349, 668, 3500), (-1420,
    -8315, 5380), (3268, -5524, -7675)), 4, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0341 : BasePool := (.leaf ⟨((6451, 4532, -6160), (1100,
    -8525, -5120), (-7568, 2624, -5995)), 4, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0342 : BasePool := (.node gPool8p22_pool22_part_0340
    gPool8p22_pool22_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0343 : BasePool := (.leaf ⟨((-6635, -2320, -7120),
    (-7472,
    1421, 6500), (-496, 9628, -2675)), 4, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0344 : BasePool := (.leaf ⟨((4147, 9104, 140), (5104,
    -2197,
    -8320), (-7540, 3520, -5555)), 4, 4, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0345 : BasePool := (.node gPool8p22_pool22_part_0343
    gPool8p22_pool22_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0346 : BasePool := (.node gPool8p22_pool22_part_0342
    gPool8p22_pool22_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0347 : BasePool := (.node gPool8p22_pool22_part_0339
    gPool8p22_pool22_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0348 : BasePool := (.node gPool8p22_pool22_part_0332
    gPool8p22_pool22_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0349 : BasePool := (.leaf ⟨((-9677, -64, 2540), (-2464,
    2677, -9320), (-620, -9640, -2605)),
    4, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0350 : BasePool := (.leaf ⟨((-5965, -4880, -6380),
    (-7888,
    2059, 5800), (-1516, 8488, -5075)), 4,
    4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0351 : BasePool := (.node gPool8p22_pool22_part_0349
    gPool8p22_pool22_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0352 : BasePool := (.leaf ⟨((-8747, -3304, 3560), (2696,
    2797, 9220), (-4040, 9020, -1555)),
    4, 4, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0353 : BasePool := (.leaf ⟨((8693, -3224, 3760), (-4376,
    -8557, 2780), (2320, -4060, -8845)), 4,
    4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0354 : BasePool := (.node gPool8p22_pool22_part_0352
    gPool8p22_pool22_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0355 : BasePool := (.node gPool8p22_pool22_part_0351
    gPool8p22_pool22_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0356 : BasePool := (.leaf ⟨((-6955, -7160, -680), (7192,
    -6931, -580), (-56, -892,
    9965)), 4, 4, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0357 : BasePool := (.leaf ⟨((3731, -1508, 9160), (1180,
    -9715, -2080), (9208, 1856,
    -3445)), 4, 4, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0358 : BasePool := (.node gPool8p22_pool22_part_0356
    gPool8p22_pool22_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0359 : BasePool := (.leaf ⟨((5755, 8060, -1420), (-6388,
    5509, 5380), (5116,
    -2188, 8315)), 4, 4, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0360 : BasePool := (.leaf ⟨((-7685, -5020, 3980), (5452,
    -1861, 8180), (-3364,
    8452, 4165)), 4, 4, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0361 : BasePool := (.node gPool8p22_pool22_part_0359
    gPool8p22_pool22_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0362 : BasePool := (.node gPool8p22_pool22_part_0358
    gPool8p22_pool22_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0363 : BasePool := (.node gPool8p22_pool22_part_0355
    gPool8p22_pool22_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0364 : BasePool := (.leaf ⟨((-2165, -4480, -8680), (9632,
    499, -2660), (1624, -8932, 4205)), 4, 4, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0365 : BasePool := (.leaf ⟨((5933, 8056, -20), (7256,
    -5333,
    4360), (3500, -2600, -9005)), 4, 4, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0366 : BasePool := (.node gPool8p22_pool22_part_0364
    gPool8p22_pool22_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0367 : BasePool := (.leaf ⟨((493, -1624, 9860), (-6824,
    7157,
    1520), (-7300, -6800, -755)), 4, 4, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0368 : BasePool := (.leaf ⟨((9979, 428, -580), (-700,
    7675,
    -6380),
    (172, 6404, 7685)), 4, 4, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0369 : BasePool := (.node gPool8p22_pool22_part_0367
    gPool8p22_pool22_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0370 : BasePool := (.node gPool8p22_pool22_part_0366
    gPool8p22_pool22_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0371 : BasePool := (.leaf ⟨((8045, -2660, 5320), (5852,
    1939,
    -7880), (1064, 9448, 3115)), 4, 4, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0372 : BasePool := (.leaf ⟨((-245, -7480, -6640), (200,
    6637, -7484),
    (10000, -316, -13)), 4, 5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0373 : BasePool := (.node gPool8p22_pool22_part_0371
    gPool8p22_pool22_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0374 : BasePool := (.leaf ⟨((8075, 5608, -1856), (-5800,
    6931, -4292),
    (-1120, 4540, 8845)), 4, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0375 : BasePool := (.leaf ⟨((-4805, -6076, 6332), (-5620,
    7675, 3100), (-6740,
    -2068, -7099)), 4, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0376 : BasePool := (.node gPool8p22_pool22_part_0374
    gPool8p22_pool22_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0377 : BasePool := (.node gPool8p22_pool22_part_0373
    gPool8p22_pool22_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0378 : BasePool := (.node gPool8p22_pool22_part_0370
    gPool8p22_pool22_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0379 : BasePool := (.node gPool8p22_pool22_part_0363
    gPool8p22_pool22_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0380 : BasePool := (.node gPool8p22_pool22_part_0348
    gPool8p22_pool22_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0381 : BasePool := (.node gPool8p22_pool22_part_0317
    gPool8p22_pool22_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0382 : BasePool := (.leaf ⟨((-5075,
    -7192, -4756), (8600, -4619, -2192), (-620, -5200, 8525)), 4, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0383 : BasePool := (.leaf ⟨((9005, -2600,
    -3500), (1240, 9227, -3664), (4180, 2864, 8627)), 4, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0384 : BasePool := (.node gPool8p22_pool22_part_0382
    gPool8p22_pool22_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0385 : BasePool := (.leaf ⟨((-1805,
    -7888, -5884), (8240, 2059, -5288), (5380, -5800, 6125)), 4, 5, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0386 : BasePool := (.leaf ⟨((-8525, 3788,
    -3616), (1100, -5459, -8312), (-5120, -7480, 4235)), 4, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0387 : BasePool := (.node gPool8p22_pool22_part_0385
    gPool8p22_pool22_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0388 : BasePool := (.node gPool8p22_pool22_part_0384
    gPool8p22_pool22_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0389 : BasePool := (.leaf ⟨((-205, -6860, -7280), (6860,
    5203, -5096), (7280, -5096, 4597)), 4, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0390 : BasePool := (.leaf ⟨((-8635, 5044, -308), (-580,
    -1595, -9860), (-5020, -8492, 1669)), 4, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0391 : BasePool := (.node gPool8p22_pool22_part_0389
    gPool8p22_pool22_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0392 : BasePool := (.leaf ⟨((-725, -232, -9976), (-9800,
    1901, 668), (1880, 9820, -365)), 4, 5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0393 : BasePool := (.leaf ⟨((-9845, -280, 1760), (1240,
    -8173, 5636), (1280, 5764, 8077)), 4, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0394 : BasePool := (.node gPool8p22_pool22_part_0392
    gPool8p22_pool22_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0395 : BasePool := (.node gPool8p22_pool22_part_0391
    gPool8p22_pool22_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0396 : BasePool := (.node gPool8p22_pool22_part_0388
    gPool8p22_pool22_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0397 : BasePool := (.leaf ⟨((-3835, -5036, -7748), (2180,
    -8645, 4540), (-8980, 52, 4411)), 4, 5,
    13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0398 : BasePool := (.leaf ⟨((-1555, -5720, -8060),
    (-5720,
    -6133, 5456), (-8060, 5456, -2317)), 4, 5,
    15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0399 : BasePool := (.node gPool8p22_pool22_part_0397
    gPool8p22_pool22_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0400 : BasePool := (.leaf ⟨((-755, -7132, -6976), (-1060,
    -6899, 7168), (-9920, 1280, -235)), 4,
    5, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0401 : BasePool := (.leaf ⟨((-3955, -9020, -1760), (9020,
    -3443, -2624), (1760, -2624, 9493)), 4, 5,
    16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0402 : BasePool := (.node gPool8p22_pool22_part_0400
    gPool8p22_pool22_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0403 : BasePool := (.node gPool8p22_pool22_part_0399
    gPool8p22_pool22_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0404 : BasePool := (.leaf ⟨((-9605, -1324, 2468), (-580,
    -7685, -6380), (2740, -6268,
    7301)), 4, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0405 : BasePool := (.leaf ⟨((4805, -452, 8764), (-8660,
    -1861, 4652), (1420, -9820,
    -1285)), 4, 5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0406 : BasePool := (.node gPool8p22_pool22_part_0404
    gPool8p22_pool22_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0407 : BasePool := (.leaf ⟨((9205, 3752, 1136), (-40,
    2989,
    -9548), (-3920, 8780,
    2765)), 4, 5, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0408 : BasePool := (.leaf ⟨((6805, -3280, 6560), (-3280,
    6643, 6724), (-6560, -6724,
    3443)), 4, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0409 : BasePool := (.node gPool8p22_pool22_part_0407
    gPool8p22_pool22_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0410 : BasePool := (.node gPool8p22_pool22_part_0406
    gPool8p22_pool22_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0411 : BasePool := (.node gPool8p22_pool22_part_0403
    gPool8p22_pool22_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0412 : BasePool := (.node gPool8p22_pool22_part_0396
    gPool8p22_pool22_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0413 : BasePool := (.leaf ⟨((-8645, 5036, -52), (2180,
    3835, 8980), (4540, 7748, -4411)), 4, 5, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0414 : BasePool := (.leaf ⟨((8845, -2320, -4060), (2960,
    -3947,
    8704), (-3620, -8896, -2803)), 4, 5, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0415 : BasePool := (.node gPool8p22_pool22_part_0413
    gPool8p22_pool22_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0416 : BasePool := (.leaf ⟨((-7885, -5312, -3116),
    (-6080,
    5909, 5312), (-980, 6080, -7885)), 4, 5, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0417 : BasePool := (.leaf ⟨((-2245, -2660, -9380),
    (-9100,
    4027,
    1036), (3500, 8764, -3323)), 4, 5, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0418 : BasePool := (.node gPool8p22_pool22_part_0416
    gPool8p22_pool22_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0419 : BasePool := (.node gPool8p22_pool22_part_0415
    gPool8p22_pool22_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0420 : BasePool := (.leaf ⟨((2605, 2540, 9320),
    (-620, 9677, -2464), (-9640, 64, 2677)), 4, 5, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0421 : BasePool := (.leaf ⟨((-7955, 5180, -3160), (-4220,
    -8467, -3256), (-4360, -1256, 8917)), 4, 5, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0422 : BasePool := (.node gPool8p22_pool22_part_0420
    gPool8p22_pool22_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0423 : BasePool := (.leaf ⟨((9845, 1240, -1280),
    (-280, 8173, 5764), (1760, -5636, 8077)), 4, 5, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0424 : BasePool := (.leaf ⟨((1915, 5876, 7868), (9220,
    -3835, 620), (3380, 7132, -6149)), 4, 5, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0425 : BasePool := (.node gPool8p22_pool22_part_0423
    gPool8p22_pool22_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0426 : BasePool := (.node gPool8p22_pool22_part_0422
    gPool8p22_pool22_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0427 : BasePool := (.node gPool8p22_pool22_part_0419
    gPool8p22_pool22_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0428 : BasePool := (.leaf ⟨((-8845,
    -2780, 3760), (-4060, 8557, -3224), (-2320, -4376, -8693)), 4, 5, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0429 : BasePool := (.leaf ⟨((4235,
    -2912, 8584), (-4480, -8909, -812), (7880, -3500, -5075)), 4, 5, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0430 : BasePool := (.node gPool8p22_pool22_part_0428
    gPool8p22_pool22_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0431 : BasePool := (.leaf ⟨((-2605, 1684, -9512), (9580,
    1715, -2320), (1240, -9712, -2059)), 4, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0432 : BasePool := (.leaf ⟨((-7685, 4292, -4756), (-3980,
    -9019, -1708), (-5020, 580, 8635)), 4, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0433 : BasePool := (.node gPool8p22_pool22_part_0431
    gPool8p22_pool22_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0434 : BasePool := (.node gPool8p22_pool22_part_0430
    gPool8p22_pool22_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0435 : BasePool := (.leaf ⟨((-7955, -6040, -580), (-760,
    43,
    9976), (-6020, 7976, -493)), 4, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0436 : BasePool := (.leaf ⟨((9325, 3608, 356), (200, 469,
    -9992), (-3620, 9320, 365)), 4, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0437 : BasePool := (.node gPool8p22_pool22_part_0435
    gPool8p22_pool22_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0438 : BasePool := (.leaf ⟨((-9485, -892, 3056), (2180,
    -8819, 4192), (2320, 4640, 8555)), 4, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0439 : BasePool := (.leaf ⟨((5845, -1960, 7880), (8120,
    1363, -5684), (40, 9716, 2387)), 4, 6, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0440 : BasePool := (.node gPool8p22_pool22_part_0438
    gPool8p22_pool22_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0441 : BasePool := (.node gPool8p22_pool22_part_0437
    gPool8p22_pool22_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0442 : BasePool := (.node gPool8p22_pool22_part_0434
    gPool8p22_pool22_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0443 : BasePool := (.node gPool8p22_pool22_part_0427
    gPool8p22_pool22_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0444 : BasePool := (.node gPool8p22_pool22_part_0412
    gPool8p22_pool22_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0445 : BasePool := (.leaf ⟨((3115, 8984, -3112), (-6520,
    -365, -7580), (-6920, 4388, 5741)),
    4, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0446 : BasePool := (.leaf ⟨((-9515, 2072, -2296), (3080,
    7021, -6428), (280, -6820, -7315)), 4, 6,
    7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0447 : BasePool := (.node gPool8p22_pool22_part_0445
    gPool8p22_pool22_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0448 : BasePool := (.leaf ⟨((-9365, 2864, 2048), (-80,
    5645,
    -8260), (-3520, -7748, -5261)), 4, 6,
    7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0449 : BasePool := (.leaf ⟨((9205, -3160, -2320), (3160,
    2477, 9164), (-2320, -9164, 3277)), 4, 6, 14,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0450 : BasePool := (.node gPool8p22_pool22_part_0448
    gPool8p22_pool22_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0451 : BasePool := (.node gPool8p22_pool22_part_0447
    gPool8p22_pool22_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0452 : BasePool := (.leaf ⟨((4805, -6740, 5620), (-4060,
    3973, 8236), (-7780, -6236, -827)),
    4, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0453 : BasePool := (.leaf ⟨((4595, 5188, 7216), (-8260,
    5491, 1312), (-3280, -6560, 6805)), 4, 6,
    19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0454 : BasePool := (.node gPool8p22_pool22_part_0452
    gPool8p22_pool22_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0455 : BasePool := (.leaf ⟨((-2995, -8336, -4652),
    (-2320,
    5365, -8120), (9260, -1352, -3539)),
    4, 6, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0456 : BasePool := (.leaf ⟨((9715, -928, 2204), (-1280,
    5771, 8072), (-2020, -8120, 5485)), 4, 6,
    21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0457 : BasePool := (.node gPool8p22_pool22_part_0455
    gPool8p22_pool22_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0458 : BasePool := (.node gPool8p22_pool22_part_0454
    gPool8p22_pool22_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0459 : BasePool := (.node gPool8p22_pool22_part_0451
    gPool8p22_pool22_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0460 : BasePool := (.leaf ⟨((6395, 4180, 6460), (-2660,
    9083, -3244), (-7220,
    356, 6917)), 4, 6, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0461 : BasePool := (.leaf ⟨((-6635, 7472, -496), (2320,
    1421, -9628), (-7120, -6500,
    -2675)), 4, 6, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0462 : BasePool := (.node gPool8p22_pool22_part_0460
    gPool8p22_pool22_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0463 : BasePool := (.leaf ⟨((-8315, 668, -5524), (-1420,
    9349, 3268), (5380, 3500,
    -7675)), 4, 6, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0464 : BasePool := (.leaf ⟨((-8525, -3616, 3788), (-5120,
    4235, -7480), (1100, -8312,
    -5459)), 4, 6, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0465 : BasePool := (.node gPool8p22_pool22_part_0463
    gPool8p22_pool22_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0466 : BasePool := (.node gPool8p22_pool22_part_0462
    gPool8p22_pool22_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0467 : BasePool := (.leaf ⟨((6003, 0, -8004), (0, -10005,
    0), (-8004, 0,
    -6003)), 0, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0468 : BasePool := (.leaf ⟨((-7337, -1334, 6670), (-6670,
    3335, -6670), (-1334, -9338,
    -3335)), 1, 4, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0469 : BasePool := (.node gPool8p22_pool22_part_0467
    gPool8p22_pool22_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0470 : BasePool := (.leaf ⟨((7245, 6900, 0), (6900,
    -7245,
    0), (0, 0, -10005)), 0,
    0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0471 : BasePool := (.leaf ⟨((-7337, -1334, -6670),
    (-6670,
    3335, 6670), (1334, 9338, -3335)), 2, 4, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0472 : BasePool := (.node gPool8p22_pool22_part_0470
    gPool8p22_pool22_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0473 : BasePool := (.node gPool8p22_pool22_part_0469
    gPool8p22_pool22_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0474 : BasePool := (.node gPool8p22_pool22_part_0466
    gPool8p22_pool22_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0475 : BasePool := (.node gPool8p22_pool22_part_0459
    gPool8p22_pool22_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0476 : BasePool := (.leaf ⟨((-7245, 4140, -5520), (4140,
    -3795, -8280),
    (-5520, -8280, 1035)), 0, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0477 : BasePool := (.leaf ⟨((-7245, -5520, -4140),
    (-5520,
    1035, 8280),
    (-4140, 8280, -3795)), 0, 0, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0478 : BasePool := (.node gPool8p22_pool22_part_0476
    gPool8p22_pool22_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0479 : BasePool := (.leaf ⟨((1035, -5520, 8280), (-3312,
    7659,
    5520), (-9384, -3312, -1035)), 0, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0480 : BasePool := (.leaf ⟨((3795, -8280, 4140), (8280,
    5037, 2484),
    (-4140, 2484, 8763)), 0, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0481 : BasePool := (.node gPool8p22_pool22_part_0479
    gPool8p22_pool22_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0482 : BasePool := (.node gPool8p22_pool22_part_0478
    gPool8p22_pool22_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0483 : BasePool := (.leaf ⟨((8855, 3910, 2530), (-4370,
    8855,
    1610), (-1610, -2530, 9545)), 4, 0, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0484 : BasePool := (.leaf ⟨((9545, -2530, 1610), (1610,
    8855, 4370),
    (-2530, -3910, 8855)), 1, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0485 : BasePool := (.node gPool8p22_pool22_part_0483
    gPool8p22_pool22_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0486 : BasePool := (.leaf ⟨((5655, 7830, 2610), (-7830,
    4089, 4698),
    (2610, -4698, 8439)), 0, 6, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0487 : BasePool := (.leaf ⟨((5655, 4698, -6786), (7830,
    -5655, 2610), (-2610,
    -6786, -6873)), 0, 5, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0488 : BasePool := (.node gPool8p22_pool22_part_0486
    gPool8p22_pool22_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0489 : BasePool := (.node gPool8p22_pool22_part_0485
    gPool8p22_pool22_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0490 : BasePool := (.node gPool8p22_pool22_part_0482
    gPool8p22_pool22_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0491 : BasePool := (.leaf ⟨((-8439, 4698, 2610), (-4698,
    -4089, -7830), (-2610, -7830, 5655)), 0, 1, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0492 : BasePool := (.leaf ⟨((7245, -6900, 0), (4140,
    4347,
    -8004), (5520, 5796, 6003)), 0, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0493 : BasePool := (.node gPool8p22_pool22_part_0491
    gPool8p22_pool22_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0494 : BasePool := (.leaf ⟨((-9657, 174, 2610), (-2610,
    -1305,
    -9570), (174, -9918, 1305)), 0, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0495 : BasePool := (.leaf ⟨((-8845, -4060, -2320), (4060,
    -4205,
    -8120), (2320, -8120, 5365)), 1, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0496 : BasePool := (.node gPool8p22_pool22_part_0494
    gPool8p22_pool22_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0497 : BasePool := (.node gPool8p22_pool22_part_0493
    gPool8p22_pool22_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0498 : BasePool := (.leaf ⟨((1305, 9918, 174), (-9570,
    1305, -2610), (-2610, 174, 9657)), 0, 5, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0499 : BasePool := (.leaf ⟨((5655, -4698, -6786), (-7830,
    -5655,
    -2610), (-2610, 6786, -6873)), 0, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0500 : BasePool := (.node gPool8p22_pool22_part_0498
    gPool8p22_pool22_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0501 : BasePool := (.leaf ⟨((5655, -2610, 7830), (2610,
    -8439, -4698), (7830, 4698, -4089)), 0, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0502 : BasePool := (.leaf ⟨((-5655, -2610, 7830), (6786,
    -6873, 2610), (4698, 6786, 5655)), 0, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0503 : BasePool := (.node gPool8p22_pool22_part_0501
    gPool8p22_pool22_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0504 : BasePool := (.node gPool8p22_pool22_part_0500
    gPool8p22_pool22_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0505 : BasePool := (.node gPool8p22_pool22_part_0497
    gPool8p22_pool22_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0506 : BasePool := (.node gPool8p22_pool22_part_0490
    gPool8p22_pool22_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0507 : BasePool := (.node gPool8p22_pool22_part_0475
    gPool8p22_pool22_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0508 : BasePool := (.node gPool8p22_pool22_part_0444
    gPool8p22_pool22_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0509 : BasePool := (.node gPool8p22_pool22_part_0381
    gPool8p22_pool22_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p22_pool22_part_0510 : BasePool := (.node gPool8p22_pool22_part_0254
    gPool8p22_pool22_part_0509)

/-- Generated certificate root. -/
noncomputable def pool22 : BasePool := gPool8p22_pool22_part_0510

theorem pool22_ok : poolValid 23 29 dirs23 dirs29 pool22 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
