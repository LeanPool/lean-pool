/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p93 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool93` for the quad geo pool8p93 case. -/
noncomputable abbrev gPool8p93_pool93_part_0000 : BasePool := (.leaf ⟨((-3245, 9332, 1576), (-9460,
    -3149, -832), (-280, -1760, 9845)), 3, 5, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0001 : BasePool := (.leaf ⟨((-5965, -6380, -4880),
    (-7148,
    6989, -400), (3664, 3248, -8725)), 4, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0002 : BasePool := (.node gPool8p93_pool93_part_0000
    gPool8p93_pool93_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0003 : BasePool := (.leaf ⟨((-3955, 6820, 6160), (6820,
    -2317, 6944), (6160, 6944, -3733)), 4, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0004 : BasePool := (.leaf ⟨((-9995, 200, -400), (200,
    10003,
    4), (400, -4, -9997)), 4, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0005 : BasePool := (.node gPool8p93_pool93_part_0003
    gPool8p93_pool93_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0006 : BasePool := (.node gPool8p93_pool93_part_0002
    gPool8p93_pool93_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0007 : BasePool := (.leaf ⟨((245, -5840, -8120), (-9040,
    -3605, 2320), (-4280, 7280, -5365)), 4, 0, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0008 : BasePool := (.leaf ⟨((1065, 8730, -4770), (9918,
    -1305,
    -174), (-774, -4710, -8793)), 0, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0009 : BasePool := (.node gPool8p93_pool93_part_0007
    gPool8p93_pool93_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0010 : BasePool := (.leaf ⟨((-773, -9164, -3940), (3164,
    -3973, 8620), (-9460, -580, 3205)), 2, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0011 : BasePool := (.leaf ⟨((8341, 640, -5488), (5312,
    1805,
    8284), (1520, -9820, 1165)), 2, 3, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0012 : BasePool := (.node gPool8p93_pool93_part_0010
    gPool8p93_pool93_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0013 : BasePool := (.node gPool8p93_pool93_part_0009
    gPool8p93_pool93_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0014 : BasePool := (.node gPool8p93_pool93_part_0006
    gPool8p93_pool93_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0015 : BasePool := (.leaf ⟨((-9205, 3440,
    -1880), (-2768, -9101, -3100), (-2776, -2332, 9325)), 2, 4, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0016 : BasePool := (.leaf ⟨((9605, 1940,
    2020), (2020, -9797, -196), (1940, 596, -9797)), 2, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0017 : BasePool := (.node gPool8p93_pool93_part_0015
    gPool8p93_pool93_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0018 : BasePool := (.leaf ⟨((1427, 8536,
    -5020), (-7064, -2677, -6560), (-6940, 4480, 5645)), 3, 1, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0019 : BasePool := (.leaf ⟨((3347, -680,
    9404), (-6920, -6955, 1960), (6404, -7160, -2797)), 3, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0020 : BasePool := (.node gPool8p93_pool93_part_0018
    gPool8p93_pool93_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0021 : BasePool := (.node gPool8p93_pool93_part_0017
    gPool8p93_pool93_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0022 : BasePool := (.leaf ⟨((-251, -1180, -9932), (9068,
    4165, -724), (4220, -9020, 965)), 3, 3, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0023 : BasePool := (.leaf ⟨((-8149, 232, -5800), (-4040,
    -7405, 5380), (-4168, 6724, 6125)), 3, 4, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0024 : BasePool := (.node gPool8p93_pool93_part_0022
    gPool8p93_pool93_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0025 : BasePool := (.leaf ⟨((2125, 8000, -5620), (1088,
    -5909, -8000), (-9716, 1088, -2125)), 4, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0026 : BasePool := (.leaf ⟨((-2555, 8516, 4588), (-9580,
    -2885, 20), (1340, -4388, 8891)), 3, 5, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0027 : BasePool := (.node gPool8p93_pool93_part_0025
    gPool8p93_pool93_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0028 : BasePool := (.node gPool8p93_pool93_part_0024
    gPool8p93_pool93_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0029 : BasePool := (.node gPool8p93_pool93_part_0021
    gPool8p93_pool93_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0030 : BasePool := (.node gPool8p93_pool93_part_0014
    gPool8p93_pool93_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0031 : BasePool := (.leaf ⟨((-4915, -7220, -4880),
    (-8620,
    3205, 3940), (-1280, 6140,
    -7795)), 4, 0, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0032 : BasePool := (.leaf ⟨((7987, -2000, 5684), (5840,
    245,
    -8120), (1484, 9800, 1363)),
    2, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0033 : BasePool := (.node gPool8p93_pool93_part_0031
    gPool8p93_pool93_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0034 : BasePool := (.leaf ⟨((8693, 4376, 2320), (-3224,
    8557, -4060), (-3760, 2780, 8845)),
    2, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0035 : BasePool := (.leaf ⟨((3445, -4040, -8480), (-3832,
    -8851, 2660), (-8576, 2332, -4595)), 1, 1,
    24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0036 : BasePool := (.node gPool8p93_pool93_part_0034
    gPool8p93_pool93_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0037 : BasePool := (.node gPool8p93_pool93_part_0033
    gPool8p93_pool93_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0038 : BasePool := (.leaf ⟨((7435, -6280, 2320), (5128,
    7571, 4060), (-4304, -1828,
    8845)), 3, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0039 : BasePool := (.leaf ⟨((-955, 1660, 9820), (-2188,
    -9659, 1420), (9716, -2012, 1285)),
    4, 1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0040 : BasePool := (.node gPool8p93_pool93_part_0038
    gPool8p93_pool93_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0041 : BasePool := (.leaf ⟨((4019, 2992, -8660), (-9040,
    -245, -4280), (-1492, 9544,
    2605)), 4, 1, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0042 : BasePool := (.leaf ⟨((-5653, 7504, -3440), (496,
    -3853, -9220), (-8240, -5380,
    1805)), 4, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0043 : BasePool := (.node gPool8p93_pool93_part_0041
    gPool8p93_pool93_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0044 : BasePool := (.node gPool8p93_pool93_part_0040
    gPool8p93_pool93_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0045 : BasePool := (.node gPool8p93_pool93_part_0037
    gPool8p93_pool93_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0046 : BasePool := (.leaf ⟨((6707, 5524, 4960), (3476,
    -8243,
    4480), (6560, -1280, -7445)), 4, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0047 : BasePool := (.leaf ⟨((8467, 1256, 5180), (-3256,
    8917, 3160),
    (-4220, -4360, 7955)), 4, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0048 : BasePool := (.node gPool8p93_pool93_part_0046
    gPool8p93_pool93_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0049 : BasePool := (.leaf ⟨((3733, -6944, 6160), (6944,
    -2317,
    -6820), (6160, 6820, 3955)), 1, 4, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0050 : BasePool := (.leaf ⟨((-3949, -5800, 7132), (8968,
    -725, 4376),
    (-2020, 8120, 5485)), 2, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0051 : BasePool := (.node gPool8p93_pool93_part_0049
    gPool8p93_pool93_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0052 : BasePool := (.node gPool8p93_pool93_part_0048
    gPool8p93_pool93_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0053 : BasePool := (.leaf ⟨((9495, -1026, 2982), (-2790,
    -7143, 6426), (1470, -6930, -7065)), 0, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0054 : BasePool := (.leaf ⟨((1285, 4756, 8708), (-4220,
    -7685,
    4820), (8980, -4292, 1019)), 2, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0055 : BasePool := (.node gPool8p93_pool93_part_0053
    gPool8p93_pool93_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0056 : BasePool := (.leaf ⟨((1555, -7480, 6460), (-9656,
    245,
    2608), (-2108, -6640, -7181)), 3, 3, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0057 : BasePool := (.leaf ⟨((955, 6860, -7220), (-5468,
    -5701,
    -6140), (-8324, 4532, 3205)), 3, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0058 : BasePool := (.node gPool8p93_pool93_part_0056
    gPool8p93_pool93_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0059 : BasePool := (.node gPool8p93_pool93_part_0055
    gPool8p93_pool93_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0060 : BasePool := (.node gPool8p93_pool93_part_0052
    gPool8p93_pool93_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0061 : BasePool := (.node gPool8p93_pool93_part_0045
    gPool8p93_pool93_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0062 : BasePool := (.node gPool8p93_pool93_part_0030
    gPool8p93_pool93_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0063 : BasePool := (.leaf ⟨((-773, 9164, 3940), (-3164,
    -3973, 8620), (9460, -580, 3205)), 3, 4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0064 : BasePool := (.leaf ⟨((4819,
    3308, -8120), (2540, -9395, -2320), (-8392, -944, -5365)), 3, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0065 : BasePool := (.node gPool8p93_pool93_part_0063
    gPool8p93_pool93_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0066 : BasePool := (.leaf ⟨((-6635, -7472, -496), (-2320,
    1421, 9628), (-7120, 6500, -2675)), 2, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0067 : BasePool := (.leaf ⟨((5995, 2624, -7568), (-5120,
    8525, -1100), (6160, 4532, 6451)), 3, 5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0068 : BasePool := (.node gPool8p93_pool93_part_0066
    gPool8p93_pool93_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0069 : BasePool := (.node gPool8p93_pool93_part_0065
    gPool8p93_pool93_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0070 : BasePool := (.leaf ⟨((-7669, -5992, -2320),
    (-6040,
    7955, -580), (2192, 956, -9715)), 1, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0071 : BasePool := (.leaf ⟨((2363, 2780, 9316), (340,
    -9605,
    2780), (9716, -340, -2363)), 2, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0072 : BasePool := (.node gPool8p93_pool93_part_0070
    gPool8p93_pool93_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0073 : BasePool := (.leaf ⟨((6157, 7876, 400), (-4924,
    3443,
    8000), (6160, -5120, 5995)), 1, 1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0074 : BasePool := (.leaf ⟨((4987, 484, 8660), (-1516,
    -9787, 1420), (8540, -2020, -4805)), 2, 4, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0075 : BasePool := (.node gPool8p93_pool93_part_0073
    gPool8p93_pool93_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0076 : BasePool := (.node gPool8p93_pool93_part_0072
    gPool8p93_pool93_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0077 : BasePool := (.node gPool8p93_pool93_part_0069
    gPool8p93_pool93_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0078 : BasePool := (.leaf ⟨((2675, 7120, -6500), (496,
    6635,
    7472), (9628, -2320, 1421)), 4, 3, 18,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0079 : BasePool := (.leaf ⟨((-1595, -9860, 580), (-8492,
    1669, 5020), (-5044, 308, -8635)), 1, 1, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0080 : BasePool := (.node gPool8p93_pool93_part_0078
    gPool8p93_pool93_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0081 : BasePool := (.leaf ⟨((5075, -2900, -8120), (5332,
    -6349, 5600), (-6776, -7168, -1675)), 4, 1, 20,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0082 : BasePool := (.leaf ⟨((8435, 4480, -2980), (80,
    -5645,
    -8260), (-5380, 6940, -4795)), 3, 0, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0083 : BasePool := (.node gPool8p93_pool93_part_0081
    gPool8p93_pool93_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0084 : BasePool := (.node gPool8p93_pool93_part_0080
    gPool8p93_pool93_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0085 : BasePool := (.leaf ⟨((-5365, 6728, 5104), (8120,
    5771, 928), (-2320, 4640, -8555)), 2, 5,
    22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0086 : BasePool := (.leaf ⟨((5625, 6978, -4446), (-6630,
    585, -7470), (-4950, 7146, 4953)), 0, 5, 20,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0087 : BasePool := (.node gPool8p93_pool93_part_0085
    gPool8p93_pool93_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0088 : BasePool := (.leaf ⟨((-4085, -4880, 7720), (-8848,
    4211, -2020), (-2264, -7652, -6035)), 1,
    1, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0089 : BasePool := (.leaf ⟨((7955, -760, 6020), (2248,
    9589,
    -1760), (-5636, 2752, 7795)), 1, 1, 23,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0090 : BasePool := (.node gPool8p93_pool93_part_0088
    gPool8p93_pool93_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0091 : BasePool := (.node gPool8p93_pool93_part_0087
    gPool8p93_pool93_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0092 : BasePool := (.node gPool8p93_pool93_part_0084
    gPool8p93_pool93_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0093 : BasePool := (.node gPool8p93_pool93_part_0077
    gPool8p93_pool93_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0094 : BasePool := (.leaf ⟨((3731, -1180, -9208), (1508,
    -9715, 1856),
    (-9160, -2080, -3445)), 1, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0095 : BasePool := (.leaf ⟨((365, -9820, 1880), (9764,
    755,
    2048), (-2152,
    1760, 9611)), 1, 3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0096 : BasePool := (.node gPool8p93_pool93_part_0094
    gPool8p93_pool93_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0097 : BasePool := (.leaf ⟨((-3973, -580, 9164), (-2740,
    9605, -580), (-8764,
    -2740, -3973)), 1, 3, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0098 : BasePool := (.leaf ⟨((-6349, 2432, 7340), (-4960,
    6005, -6280), (-5932,
    -7624, -2605)), 1, 4, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0099 : BasePool := (.node gPool8p93_pool93_part_0097
    gPool8p93_pool93_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0100 : BasePool := (.node gPool8p93_pool93_part_0096
    gPool8p93_pool93_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0101 : BasePool := (.leaf ⟨((8645, -4060, -2980), (-4468,
    -3451,
    -8260), (2324, 8468, -4795)), 1, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0102 : BasePool := (.leaf ⟨((-1595, -8492, 5044), (-9860,
    1669,
    -308), (-580, -5020, -8635)), 1, 5, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0103 : BasePool := (.node gPool8p93_pool93_part_0101
    gPool8p93_pool93_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0104 : BasePool := (.leaf ⟨((5755, -2636, -7748), (3620,
    -7675, 5300), (-7340, -5852, -3461)), 1, 5, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0105 : BasePool := (.leaf ⟨((-3595, -7792, 5144), (3440,
    4019, 8492), (-8680, 4820, 1235)), 1, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0106 : BasePool := (.node gPool8p93_pool93_part_0104
    gPool8p93_pool93_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0107 : BasePool := (.node gPool8p93_pool93_part_0103
    gPool8p93_pool93_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0108 : BasePool := (.node gPool8p93_pool93_part_0100
    gPool8p93_pool93_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0109 : BasePool := (.leaf ⟨((-9395,
    -3440, -20), (2320, -6293, -7424), (2540, -6976, 6707)), 1, 5, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0110 : BasePool := (.leaf ⟨((7445, -6016,
    2912), (-1280, 2995, 9460), (-6560, -7412, 1459)), 1, 5, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0111 : BasePool := (.node gPool8p93_pool93_part_0109
    gPool8p93_pool93_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0112 : BasePool := (.leaf ⟨((-9995,
    -200, 400), (-200, 10003, 4), (-400, -4, -9997)), 1, 5, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0113 : BasePool := (.leaf ⟨((-5075, 4756, 7192),
    (-8620, -2605, -4360), (-200, -8408, 5419)), 1, 6, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0114 : BasePool := (.node gPool8p93_pool93_part_0112
    gPool8p93_pool93_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0115 : BasePool := (.node gPool8p93_pool93_part_0111
    gPool8p93_pool93_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0116 : BasePool := (.leaf ⟨((8723,
    -2236, 4360), (764, -8173, -5720), (4840, 5320, -6955)), 2, 1, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0117 : BasePool := (.leaf ⟨((235, -9920,
    1280), (-4928, -1229, -8620), (8704, -428, -4915)), 2, 1, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0118 : BasePool := (.node gPool8p93_pool93_part_0116
    gPool8p93_pool93_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0119 : BasePool := (.leaf ⟨((-7379,
    -1772, -6520), (-6740, 2605, 6920), (472, 9496, -3115)), 2, 1, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0120 : BasePool := (.leaf ⟨((3221, -4672,
    -8240), (-8320, 2765, -4820), (4528, 8404, -2995)), 2, 1, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0121 : BasePool := (.node gPool8p93_pool93_part_0119
    gPool8p93_pool93_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0122 : BasePool := (.node gPool8p93_pool93_part_0118
    gPool8p93_pool93_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0123 : BasePool := (.node gPool8p93_pool93_part_0115
    gPool8p93_pool93_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0124 : BasePool := (.node gPool8p93_pool93_part_0108
    gPool8p93_pool93_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0125 : BasePool := (.node gPool8p93_pool93_part_0093
    gPool8p93_pool93_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0126 : BasePool := (.node gPool8p93_pool93_part_0062
    gPool8p93_pool93_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0127 : BasePool := (.leaf ⟨((-7685, -6380, -580), (-1628,
    2821, -9460), (6196, -7172,
    -3205)), 2, 1, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0128 : BasePool := (.leaf ⟨((-1595, 580, 9860), (8236,
    -5435, 1652), (5452, 8380, 389)),
    2, 3, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0129 : BasePool := (.node gPool8p93_pool93_part_0127
    gPool8p93_pool93_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0130 : BasePool := (.leaf ⟨((-9965, -680, -580), (-56,
    6955,
    -7192), (892, -7160, -6931)),
    2, 3, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0131 : BasePool := (.leaf ⟨((-7379, 6040, -3028), (-872,
    3595, 9296), (6700, 7120, -2125)), 2, 3, 8,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0132 : BasePool := (.node gPool8p93_pool93_part_0130
    gPool8p93_pool93_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0133 : BasePool := (.node gPool8p93_pool93_part_0129
    gPool8p93_pool93_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0134 : BasePool := (.leaf ⟨((1555, 9880, 260), (3016,
    -725,
    9512), (9412, -1400, -3091)), 2,
    3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0135 : BasePool := (.leaf ⟨((3277, 2764, -9040), (-9164,
    3277, -2320), (2320, 9040, 3605)), 2, 4, 8,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0136 : BasePool := (.node gPool8p93_pool93_part_0134
    gPool8p93_pool93_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0137 : BasePool := (.leaf ⟨((-5771, -6272, 5240), (4640,
    -7795, -4220), (6728, -4, 7405)), 2, 4, 18,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0138 : BasePool := (.leaf ⟨((-9605, -2780, -340), (340,
    -2363, 9716), (-2780, 9316, 2363)), 2, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0139 : BasePool := (.node gPool8p93_pool93_part_0137
    gPool8p93_pool93_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0140 : BasePool := (.node gPool8p93_pool93_part_0136
    gPool8p93_pool93_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0141 : BasePool := (.node gPool8p93_pool93_part_0133
    gPool8p93_pool93_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0142 : BasePool := (.leaf ⟨((3245, -3592, -8756), (-4760,
    7381, -4792), (8180, 5720, 685)),
    2, 5, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0143 : BasePool := (.leaf ⟨((2605, 9640, 620), (9320,
    -2677,
    2464), (2540, -64, -9677)), 2, 5, 14,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0144 : BasePool := (.node gPool8p93_pool93_part_0142
    gPool8p93_pool93_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0145 : BasePool := (.leaf ⟨((-5075, 7252, 4664), (-2900,
    3661, -8848), (-8120, -5840, 245)), 2, 6,
    22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0146 : BasePool := (.leaf ⟨((-1363, -5684, 8120), (9716,
    -2387, -40), (1960, 7880, 5845)), 3, 1, 14,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0147 : BasePool := (.node gPool8p93_pool93_part_0145
    gPool8p93_pool93_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0148 : BasePool := (.node gPool8p93_pool93_part_0144
    gPool8p93_pool93_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0149 : BasePool := (.leaf ⟨((-4525, 3700, 8120), (8308,
    5069, 2320), (-3256, 7792, -5365)),
    3, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0150 : BasePool := (.leaf ⟨((-9083, 356, 4180), (3244,
    6917,
    6460), (-2660, 7220, -6395)), 3, 1,
    21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0151 : BasePool := (.node gPool8p93_pool93_part_0149
    gPool8p93_pool93_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0152 : BasePool := (.leaf ⟨((4717, -1180, -8744), (-5020,
    7795, -3760), (7256, 6160, 3083)), 3,
    2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0153 : BasePool := (.leaf ⟨((5771, 6520, 4928), (6728,
    -365,
    -7396), (-4640, 7580, -4595)), 3, 2, 6,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0154 : BasePool := (.node gPool8p93_pool93_part_0152
    gPool8p93_pool93_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0155 : BasePool := (.node gPool8p93_pool93_part_0151
    gPool8p93_pool93_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0156 : BasePool := (.node gPool8p93_pool93_part_0148
    gPool8p93_pool93_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0157 : BasePool := (.node gPool8p93_pool93_part_0141
    gPool8p93_pool93_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0158 : BasePool := (.leaf ⟨((965, -9020, 4220), (724,
    -4165,
    -9068), (9932,
    1180, 251)), 3, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0159 : BasePool := (.leaf ⟨((2419, 3620, -9008), (-9692,
    365, -2456), (-560, 9320,
    3595)), 3, 2, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0160 : BasePool := (.node gPool8p93_pool93_part_0158
    gPool8p93_pool93_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0161 : BasePool := (.leaf ⟨((-3221, -8320, 4528), (4672,
    2765, 8404), (-8240,
    4820, 2995)), 3, 3, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0162 : BasePool := (.leaf ⟨((-3205, -7220, 6140), (8324,
    955, 5468), (-4532, 6860,
    5701)), 3, 3, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0163 : BasePool := (.node gPool8p93_pool93_part_0161
    gPool8p93_pool93_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0164 : BasePool := (.node gPool8p93_pool93_part_0160
    gPool8p93_pool93_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0165 : BasePool := (.leaf ⟨((7547, -1460, 6404), (-2180,
    8645, 4540),
    (-6196, -4820, 6203)), 3, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0166 : BasePool := (.leaf ⟨((5845, 4088, -7016), (40,
    -8659,
    -5012),
    (-8120, 2900, -5075)), 3, 5, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0167 : BasePool := (.node gPool8p93_pool93_part_0165
    gPool8p93_pool93_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0168 : BasePool := (.leaf ⟨((6835, 3872, 6196), (1120,
    7829,
    -6128),
    (-7220, 4880, 4915)), 3, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0169 : BasePool := (.leaf ⟨((7675, -892, -6356), (5300,
    6469, 5492), (3620,
    -7580, 5435)), 3, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0170 : BasePool := (.node gPool8p93_pool93_part_0168
    gPool8p93_pool93_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0171 : BasePool := (.node gPool8p93_pool93_part_0167
    gPool8p93_pool93_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0172 : BasePool := (.node gPool8p93_pool93_part_0164
    gPool8p93_pool93_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0173 : BasePool := (.leaf ⟨((5645, -7952, -2236), (8240,
    5611, 848), (580, -2320, 9715)), 3, 5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0174 : BasePool := (.leaf ⟨((-7795, 5788, -2416), (-2660,
    -6541,
    -7088), (-5680, -4880, 6635)), 3, 5, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0175 : BasePool := (.node gPool8p93_pool93_part_0173
    gPool8p93_pool93_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0176 : BasePool := (.leaf ⟨((7085, 6388, -3016), (5620,
    -2509, 7888), (4280, -7280, -5365)), 3, 5, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0177 : BasePool := (.leaf ⟨((5075, 8584, 812), (-3880,
    3115,
    -8680), (-7700, 4088, 4909)), 3, 5, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0178 : BasePool := (.node gPool8p93_pool93_part_0176
    gPool8p93_pool93_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0179 : BasePool := (.node gPool8p93_pool93_part_0175
    gPool8p93_pool93_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0180 : BasePool := (.leaf ⟨((-2555, -6820, 6860),
    (-6356, -4165, -6508), (7292, -6020, -3269)), 4, 2, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0181 : BasePool := (.leaf ⟨((4085, 7120, -5720),
    (9104, -2675, 3172), (728, -6500, -7571)), 4, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0182 : BasePool := (.node gPool8p93_pool93_part_0180
    gPool8p93_pool93_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0183 : BasePool := (.leaf ⟨((7163, -6860,
    -1316), (4060, 2555, 8780), (-5684, -6820, 4613)), 4, 2, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0184 : BasePool := (.leaf ⟨((-6061, 5800,
    5452), (-3352, -8075, 4864), (7220, 1120, 6835)), 4, 2, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0185 : BasePool := (.node gPool8p93_pool93_part_0183
    gPool8p93_pool93_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0186 : BasePool := (.node gPool8p93_pool93_part_0182
    gPool8p93_pool93_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0187 : BasePool := (.node gPool8p93_pool93_part_0179
    gPool8p93_pool93_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0188 : BasePool := (.node gPool8p93_pool93_part_0172
    gPool8p93_pool93_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0189 : BasePool := (.node gPool8p93_pool93_part_0157
    gPool8p93_pool93_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0190 : BasePool := (.leaf ⟨((8339, -1400, -5348), (3752,
    -5675, 7336), (-4060, -8120, -4205)), 4,
    2, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0191 : BasePool := (.leaf ⟨((2923, 8240, -4864), (9040,
    -4045, -1420), (-3136, -3980, -8627)), 4, 3,
    2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0192 : BasePool := (.node gPool8p93_pool93_part_0190
    gPool8p93_pool93_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0193 : BasePool := (.leaf ⟨((-5965, -6380, -4880), (1516,
    5075, -8488), (7888, -5800, -2059)), 4,
    3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0194 : BasePool := (.leaf ⟨((773, -3164, 9460), (-9164,
    -3973, -580), (3940, -8620, -3205)), 4, 4, 13,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0195 : BasePool := (.node gPool8p93_pool93_part_0193
    gPool8p93_pool93_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0196 : BasePool := (.node gPool8p93_pool93_part_0192
    gPool8p93_pool93_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0197 : BasePool := (.leaf ⟨((1723, 9836, 620), (836,
    -773,
    9940), (9820, -1660, -955)), 4,
    4, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0198 : BasePool := (.leaf ⟨((-9659, -2188, -1420), (1660,
    -955, -9820), (2012, -9716, 1285)), 4, 4,
    17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0199 : BasePool := (.node gPool8p93_pool93_part_0197
    gPool8p93_pool93_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0200 : BasePool := (.leaf ⟨((-6955, 2584, 6712), (-5320,
    4435, -7220), (-4840, -8588, -1709)),
    4, 5, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0201 : BasePool := (.leaf ⟨((-3445, -8576, 3832), (8480,
    -4595, -2660), (4040, 2332, 8851)), 4, 5,
    10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0202 : BasePool := (.node gPool8p93_pool93_part_0200
    gPool8p93_pool93_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0203 : BasePool := (.node gPool8p93_pool93_part_0199
    gPool8p93_pool93_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0204 : BasePool := (.node gPool8p93_pool93_part_0196
    gPool8p93_pool93_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0205 : BasePool := (.leaf ⟨((-2995, -9260, 2320), (-6700,
    307, -7424), (6800,
    -3776, -6293)), 4, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0206 : BasePool := (.leaf ⟨((8275, 3212, 4616), (-5300,
    1709, 8312), (1880, -9320,
    3115)), 4, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0207 : BasePool := (.node gPool8p93_pool93_part_0205
    gPool8p93_pool93_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0208 : BasePool := (.leaf ⟨((7795, -3760, -5020), (6160,
    3083, 7256), (-1180,
    -8744, 4717)), 4, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0209 : BasePool := (.leaf ⟨((5515, 7064, 4448), (5720,
    685,
    -8180), (-6080, 7052,
    -3661)), 4, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0210 : BasePool := (.node gPool8p93_pool93_part_0208
    gPool8p93_pool93_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0211 : BasePool := (.node gPool8p93_pool93_part_0207
    gPool8p93_pool93_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0212 : BasePool := (.leaf ⟨((-9395, -3088, -1516),
    (-3440,
    8459, 4088),
    (20, 4360, -9005)), 4, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0213 : BasePool := (.leaf ⟨((245, 5840, 8120), (9040,
    -3605,
    2320), (4280,
    7280, -5365)), 1, 0, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0214 : BasePool := (.node gPool8p93_pool93_part_0212
    gPool8p93_pool93_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0215 : BasePool := (.leaf ⟨((7641, -5790, -2862), (-2010,
    -6345, 7470),
    (-6138, -5130, -6009)), 0, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0216 : BasePool := (.leaf ⟨((3245, 8756, -3592), (-8180,
    685, -5720),
    (-4760, 4792, 7381)), 1, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0217 : BasePool := (.node gPool8p93_pool93_part_0215
    gPool8p93_pool93_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0218 : BasePool := (.node gPool8p93_pool93_part_0214
    gPool8p93_pool93_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0219 : BasePool := (.node gPool8p93_pool93_part_0211
    gPool8p93_pool93_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0220 : BasePool := (.node gPool8p93_pool93_part_0204
    gPool8p93_pool93_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0221 : BasePool := (.leaf ⟨((5435, 7052,
    -4564), (-3620, -2939, -8852), (-7580, 6460, 955)), 1, 5, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0222 : BasePool := (.leaf ⟨((-8845, 4388,
    1616), (4060, 5491, 7312), (2320, 7120, -6635)), 1, 6, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0223 : BasePool := (.node gPool8p93_pool93_part_0221
    gPool8p93_pool93_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0224 : BasePool := (.leaf ⟨((-7405, -5380,
    4040), (-1660, 7283, 6656), (-6520, 4256, -6283)), 1, 6, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0225 : BasePool := (.leaf ⟨((-685, -4792,
    8756), (-5720, 7381, 3592), (-8180, -4760, -3245)), 1, 6, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0226 : BasePool := (.node gPool8p93_pool93_part_0224
    gPool8p93_pool93_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0227 : BasePool := (.node gPool8p93_pool93_part_0223
    gPool8p93_pool93_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0228 : BasePool := (.leaf ⟨((-2411, -2960, 9248), (8848,
    -4595, 836), (4000, 8380, 3725)), 2, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0229 : BasePool := (.leaf ⟨((5435,
    6356, -5492), (-3620, 7675, 5300), (7580, -892, 6469)), 2, 5, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0230 : BasePool := (.node gPool8p93_pool93_part_0228
    gPool8p93_pool93_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0231 : BasePool := (.leaf ⟨((-59,
    3788, 9260), (8540, -4805, 2020), (5212, 7916, -3205)), 4, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0232 : BasePool := (.leaf ⟨((-3653, 6140,
    7004), (-9260, -3205, -2020), (1004, -7220, 6853)), 4, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0233 : BasePool := (.node gPool8p93_pool93_part_0231
    gPool8p93_pool93_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0234 : BasePool := (.node gPool8p93_pool93_part_0230
    gPool8p93_pool93_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0235 : BasePool := (.node gPool8p93_pool93_part_0227
    gPool8p93_pool93_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0236 : BasePool := (.leaf ⟨((-3277, 8236, -4640), (5036,
    5677, 6520), (8000, -200, -6005)), 4, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0237 : BasePool := (.leaf ⟨((469, 3608, 9320), (-200,
    -9325,
    3620), (9992, -356, -365)), 4, 4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0238 : BasePool := (.node gPool8p93_pool93_part_0236
    gPool8p93_pool93_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0239 : BasePool := (.leaf ⟨((9395, 640, -3380), (-2080,
    -6773, -7064), (-2740, 7336, -6227)), 4, 5, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0240 : BasePool := (.leaf ⟨((-1555, 8296, -5372), (680,
    5515, 8320), (9860, 928, -1421)), 4, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0241 : BasePool := (.node gPool8p93_pool93_part_0239
    gPool8p93_pool93_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0242 : BasePool := (.node gPool8p93_pool93_part_0238
    gPool8p93_pool93_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0243 : BasePool := (.leaf ⟨((1715, 1684, 9712), (9580,
    -2605, -1240), (2320, 9512, -2059)), 4, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0244 : BasePool := (.leaf ⟨((-2583, -9006, -3510),
    (-6090,
    -1305, 7830), (-7506, 4158, -5145)), 0, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0245 : BasePool := (.node gPool8p93_pool93_part_0243
    gPool8p93_pool93_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0246 : BasePool := (.leaf ⟨((7027, -3440, -6236), (7120,
    3595, 6040), (164, -8680, 4973)), 1, 3, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0247 : BasePool := (.leaf ⟨((2005, 6040, 7720), (200,
    7853,
    -6196), (-9800, 1396, 1453)), 1, 5, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0248 : BasePool := (.node gPool8p93_pool93_part_0246
    gPool8p93_pool93_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0249 : BasePool := (.node gPool8p93_pool93_part_0245
    gPool8p93_pool93_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0250 : BasePool := (.node gPool8p93_pool93_part_0242
    gPool8p93_pool93_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0251 : BasePool := (.node gPool8p93_pool93_part_0235
    gPool8p93_pool93_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0252 : BasePool := (.node gPool8p93_pool93_part_0220
    gPool8p93_pool93_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0253 : BasePool := (.node gPool8p93_pool93_part_0189
    gPool8p93_pool93_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0254 : BasePool := (.node gPool8p93_pool93_part_0126
    gPool8p93_pool93_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0255 : BasePool := (.leaf ⟨((7575, 6534, -162), (-4050,
    4887, 7734),
    (5130, -5790, 6345)), 0, 6, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0256 : BasePool := (.leaf ⟨((5125, 2036, 8348), (-8380,
    -965, 5380), (1900,
    -9748, 1211)), 4, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0257 : BasePool := (.node gPool8p93_pool93_part_0255
    gPool8p93_pool93_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0258 : BasePool := (.leaf ⟨((245, -9800, -2000), (8120,
    1363, -5684),
    (5840, -1484, 7987)), 4, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0259 : BasePool := (.leaf ⟨((6345, 1554, 7578), (-6090,
    7047, 3654), (-4770,
    -6930, 5415)), 0, 6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0260 : BasePool := (.node gPool8p93_pool93_part_0258
    gPool8p93_pool93_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0261 : BasePool := (.node gPool8p93_pool93_part_0257
    gPool8p93_pool93_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0262 : BasePool := (.leaf ⟨((307, -7424, 6700), (3776,
    6293,
    6800),
    (-9260, 2320, 2995)), 1, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0263 : BasePool := (.leaf ⟨((725, 1400, -9880), (232,
    9901,
    1420), (9976,
    -332, 685)), 1, 1, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0264 : BasePool := (.node gPool8p93_pool93_part_0262
    gPool8p93_pool93_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0265 : BasePool := (.leaf ⟨((-2933, -8120, 5056), (-3080,
    -4205, -8540),
    (9056, -4060, -1267)), 1, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0266 : BasePool := (.leaf ⟨((9205, 2320, 3160), (2384,
    -9715, 188), (3112,
    580, -9491)), 1, 3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0267 : BasePool := (.node gPool8p93_pool93_part_0265
    gPool8p93_pool93_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0268 : BasePool := (.node gPool8p93_pool93_part_0264
    gPool8p93_pool93_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0269 : BasePool := (.node gPool8p93_pool93_part_0261
    gPool8p93_pool93_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0270 : BasePool := (.leaf ⟨((6149, -7132, 3380), (620,
    -3835,
    -9220), (7868, 5876, -1915)), 1, 4, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0271 : BasePool := (.leaf ⟨((629, -7528, -6560), (-5800,
    5075,
    -6380), (8128, 4204, -4045)), 2, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0272 : BasePool := (.node gPool8p93_pool93_part_0270
    gPool8p93_pool93_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0273 : BasePool := (.leaf ⟨((5491, -4388, -7120), (-4060,
    -8845, 2320), (-7312, 1616, -6635)), 2, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0274 : BasePool := (.leaf ⟨((-8435, -5072, 1796), (80,
    3221,
    9472), (-5380, 8000, -2675)), 2, 6, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0275 : BasePool := (.node gPool8p93_pool93_part_0273
    gPool8p93_pool93_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0276 : BasePool := (.node gPool8p93_pool93_part_0272
    gPool8p93_pool93_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0277 : BasePool := (.leaf ⟨((-9101, 2768, -3100),
    (-3440, -9205, 1880), (-2332, 2776, 9325)), 4, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0278 : BasePool := (.leaf ⟨((9715, 2320, 580), (-848,
    5611, -8240), (-2236, 7952, 5645)), 1, 1, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0279 : BasePool := (.node gPool8p93_pool93_part_0277
    gPool8p93_pool93_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0280 : BasePool := (.leaf ⟨((-6035, 7480, -2780),
    (-6248, -2261, 7480), (4964, 6248, 6035)), 1, 4, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0281 : BasePool := (.leaf ⟨((-9107, 3176, 2660), (824,
    -4907, 8680), (4060, 8120, 4205)), 4, 4, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0282 : BasePool := (.node gPool8p93_pool93_part_0280
    gPool8p93_pool93_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0283 : BasePool := (.node gPool8p93_pool93_part_0279
    gPool8p93_pool93_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0284 : BasePool := (.node gPool8p93_pool93_part_0276
    gPool8p93_pool93_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0285 : BasePool := (.node gPool8p93_pool93_part_0269
    gPool8p93_pool93_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0286 : BasePool := (.leaf ⟨((-1291, -4088, 9040), (4360,
    7955, 4220), (-8912, 4484, 755)), 4, 1, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0287 : BasePool := (.leaf ⟨((-1235, -8680, 4820), (-6712,
    4309, 6040), (-7316, -2488, -6355)), 4, 1, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0288 : BasePool := (.node gPool8p93_pool93_part_0286
    gPool8p93_pool93_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0289 : BasePool := (.leaf ⟨((1285, -9820, -1420), (-4652,
    -1861, 8660), (-8764, -452, -4805)), 4, 1, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0290 : BasePool := (.leaf ⟨((-4165, 9020, 1180), (6820,
    3955, -6160), (-6020, -1760, -7795)), 2, 0, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0291 : BasePool := (.node gPool8p93_pool93_part_0289
    gPool8p93_pool93_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0292 : BasePool := (.node gPool8p93_pool93_part_0288
    gPool8p93_pool93_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0293 : BasePool := (.leaf ⟨((-6005, -8000, -200), (-4960,
    3917, -7756), (6280, -4556, -6317)), 1,
    6, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0294 : BasePool := (.leaf ⟨((-6061, 7948, -440), (7540,
    5555, -3520), (-2552, -2464, -9355)), 4, 4,
    17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0295 : BasePool := (.node gPool8p93_pool93_part_0293
    gPool8p93_pool93_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0296 : BasePool := (.leaf ⟨((-9205, -2768, 2776), (-3440,
    9101, -2332), (-1880, -3100, -9325)),
    4, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0297 : BasePool := (.leaf ⟨((9355, 1760, 3080), (-3520,
    5683, 7444), (-440, -8044, 5933)), 4, 5,
    22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0298 : BasePool := (.node gPool8p93_pool93_part_0296
    gPool8p93_pool93_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0299 : BasePool := (.node gPool8p93_pool93_part_0295
    gPool8p93_pool93_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0300 : BasePool := (.node gPool8p93_pool93_part_0292
    gPool8p93_pool93_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0301 : BasePool := (.leaf ⟨((5845, 6520, 4840), (3160,
    3667,
    -8756), (-7480,
    6644, 83)), 1, 6, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0302 : BasePool := (.leaf ⟨((-4525, -8600, 2380), (1912,
    -3541, -9160), (8716, -3688,
    3245)), 4, 4, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0303 : BasePool := (.node gPool8p93_pool93_part_0301
    gPool8p93_pool93_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0304 : BasePool := (.leaf ⟨((9523, 1936, -2380), (-2864,
    2827, -9160), (-1100,
    9400, 3245)), 2, 4, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0305 : BasePool := (.leaf ⟨((-4987, 1516, -8540), (484,
    -9787, -2020), (-8660,
    -1420, 4805)), 4, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0306 : BasePool := (.node gPool8p93_pool93_part_0304
    gPool8p93_pool93_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0307 : BasePool := (.node gPool8p93_pool93_part_0303
    gPool8p93_pool93_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0308 : BasePool := (.leaf ⟨((-3725, -8644, 3392), (8380,
    -1555,
    5240), (-4000, 4792, 7819)), 4, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0309 : BasePool := (.leaf ⟨((-5645, -6940, -4480),
    (-5020,
    -1427,
    8536), (-6560, 7064, -2677)), 4, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0310 : BasePool := (.node gPool8p93_pool93_part_0308
    gPool8p93_pool93_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0311 : BasePool := (.leaf ⟨((-5365, -8120, 2320), (-8392,
    4819, -2540), (944, -3308, -9395)), 4, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0312 : BasePool := (.leaf ⟨((-5573, -7036, -4420), (8236,
    -3973, -4060), (1100, -5900, 8005)), 4, 4, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0313 : BasePool := (.node gPool8p93_pool93_part_0311
    gPool8p93_pool93_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0314 : BasePool := (.node gPool8p93_pool93_part_0310
    gPool8p93_pool93_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0315 : BasePool := (.node gPool8p93_pool93_part_0307
    gPool8p93_pool93_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0316 : BasePool := (.node gPool8p93_pool93_part_0300
    gPool8p93_pool93_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0317 : BasePool := (.node gPool8p93_pool93_part_0285
    gPool8p93_pool93_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0318 : BasePool := (.leaf ⟨((3731, -9208, -1180), (-9160,
    -3445, -2080), (1508, 1856, -9715)), 1, 4, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0319 : BasePool := (.leaf ⟨((-4045, 9040, 1420), (-1760,
    755, -9820), (-8980, -4220, 1285)), 4, 0, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0320 : BasePool := (.node gPool8p93_pool93_part_0318
    gPool8p93_pool93_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0321 : BasePool := (.leaf ⟨((5415, 4770, 6930), (7578,
    -6345, -1554), (3654, 6090, -7047)), 0, 3, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0322 : BasePool := (.leaf ⟨((-4997, -7220, -4796), (7580,
    -955, -6460), (4204, -6860, 5947)), 1, 2, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0323 : BasePool := (.node gPool8p93_pool93_part_0321
    gPool8p93_pool93_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0324 : BasePool := (.node gPool8p93_pool93_part_0320
    gPool8p93_pool93_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0325 : BasePool := (.leaf ⟨((2803, 4060, 8704), (3620,
    -8845, 2960), (8896, 2320, -3947)), 1, 2,
    10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0326 : BasePool := (.leaf ⟨((-5965, 6380, 4880), (-1516,
    5075, -8488), (-7888, -5800, -2059)), 1, 2, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0327 : BasePool := (.node gPool8p93_pool93_part_0325
    gPool8p93_pool93_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0328 : BasePool := (.leaf ⟨((7315, 2020, 6520), (4316,
    6035,
    -6712), (-5288, 7720, 3541)), 1, 2, 16,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0329 : BasePool := (.leaf ⟨((307, -9260, -3776), (-6700,
    -2995, 6800), (-7424, 2320, -6293)), 1, 3, 11,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0330 : BasePool := (.node gPool8p93_pool93_part_0328
    gPool8p93_pool93_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0331 : BasePool := (.node gPool8p93_pool93_part_0327
    gPool8p93_pool93_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0332 : BasePool := (.node gPool8p93_pool93_part_0324
    gPool8p93_pool93_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0333 : BasePool := (.leaf ⟨((245, 7880, -6160), (-824,
    -6125, -7868), (-9968, 700,
    499)), 1, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0334 : BasePool := (.leaf ⟨((-1267, 5156, 8480), (-7844,
    4717, -4040), (-6080, -7160,
    3445)), 1, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0335 : BasePool := (.node gPool8p93_pool93_part_0333
    gPool8p93_pool93_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0336 : BasePool := (.leaf ⟨((-6443, 7624, -680), (1624,
    493,
    -9860), (-7480, -6460,
    -1555)), 1, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0337 : BasePool := (.leaf ⟨((7685, 4820, 4220), (4292,
    1019,
    -8980), (-4756, 8708,
    -1285)), 1, 4, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0338 : BasePool := (.node gPool8p93_pool93_part_0336
    gPool8p93_pool93_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0339 : BasePool := (.node gPool8p93_pool93_part_0335
    gPool8p93_pool93_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0340 : BasePool := (.leaf ⟨((2005, -9800, -200), (7960,
    1747, -5804),
    (5720, 1004, 8147)), 1, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0341 : BasePool := (.leaf ⟨((1525, -6248, -7664), (8600,
    -2989, 4148), (-4880,
    -7220, 4915)), 1, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0342 : BasePool := (.node gPool8p93_pool93_part_0340
    gPool8p93_pool93_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0343 : BasePool := (.leaf ⟨((4045, -8084, 4288), (-8980,
    -2605, 3560),
    (-1760, -5288, -8309)), 1, 5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0344 : BasePool := (.leaf ⟨((-4045, -8980, 1760), (-6380,
    4147, 6496),
    (-6560, 1504, -7403)), 1, 5, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0345 : BasePool := (.node gPool8p93_pool93_part_0343
    gPool8p93_pool93_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0346 : BasePool := (.node gPool8p93_pool93_part_0342
    gPool8p93_pool93_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0347 : BasePool := (.node gPool8p93_pool93_part_0339
    gPool8p93_pool93_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0348 : BasePool := (.node gPool8p93_pool93_part_0332
    gPool8p93_pool93_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0349 : BasePool := (.leaf ⟨((8845, 4060,
    2320), (-3620, 2803, 8896), (2960, -8704, 3947)), 1, 6, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0350 : BasePool := (.leaf ⟨((-1555, 9848, 836),
    (4040, -139, 9152), (9020, 1760, -3955)), 1, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0351 : BasePool := (.node gPool8p93_pool93_part_0349
    gPool8p93_pool93_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0352 : BasePool := (.leaf ⟨((245, 9800, 2000),
    (-8120, 1363, -5684), (-5840, -1484, 7987)), 1, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0353 : BasePool := (.leaf ⟨((-4205, -8120, 4060),
    (8680, -4907, -824), (2660, 3176, 9107)), 1, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0354 : BasePool := (.node gPool8p93_pool93_part_0352
    gPool8p93_pool93_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0355 : BasePool := (.node gPool8p93_pool93_part_0351
    gPool8p93_pool93_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0356 : BasePool := (.leaf ⟨((-1525,
    -3952, -9064), (400, 9139, -4052), (9880, -980, -1235)), 1, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0357 : BasePool := (.leaf ⟨((2885, 7676,
    5732), (-4180, 6395, -6460), (-8620, -532, 5051)), 1, 6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0358 : BasePool := (.node gPool8p93_pool93_part_0356
    gPool8p93_pool93_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0359 : BasePool := (.leaf ⟨((-3245,
    6520, -6860), (7400, -2773, -6136), (-5900, -7064, -3923)), 1, 6, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0360 : BasePool := (.leaf ⟨((5365,
    3256, 7792), (-8120, 4525, 3700), (-2320, -8308, 5069)), 1, 6, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0361 : BasePool := (.node gPool8p93_pool93_part_0359
    gPool8p93_pool93_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0362 : BasePool := (.node gPool8p93_pool93_part_0358
    gPool8p93_pool93_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0363 : BasePool := (.node gPool8p93_pool93_part_0355
    gPool8p93_pool93_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0364 : BasePool := (.leaf ⟨((-7493, -2540, -6124),
    (-1180,
    9605, -2540), (6524, -1180, -7493)), 2, 2, 22,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0365 : BasePool := (.leaf ⟨((4819, -8120, 3308), (8392,
    5365, 944), (-2540, 2320, 9395)), 2, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0366 : BasePool := (.node gPool8p93_pool93_part_0364
    gPool8p93_pool93_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0367 : BasePool := (.leaf ⟨((5755, 6388, -5116), (-8060,
    5509, -2188), (1420, 5380, 8315)), 2, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0368 : BasePool := (.leaf ⟨((595, -9716, 2312), (8780,
    -595,
    -4760), (4760, 2312, 8491)), 2, 5, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0369 : BasePool := (.node gPool8p93_pool93_part_0367
    gPool8p93_pool93_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0370 : BasePool := (.node gPool8p93_pool93_part_0366
    gPool8p93_pool93_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0371 : BasePool := (.leaf ⟨((7675, 892, 6356), (-5300,
    6469,
    5492), (-3620, -7580, 5435)), 2, 5, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0372 : BasePool := (.leaf ⟨((4085, -8848, -2264), (-4880,
    -4211, 7652), (-7720, -2020, -6035)), 2, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0373 : BasePool := (.node gPool8p93_pool93_part_0371
    gPool8p93_pool93_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0374 : BasePool := (.leaf ⟨((-245, -9656, -2608), (-7480,
    -1555, 6460), (-6640, 2108, -7181)), 2, 5, 14,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0375 : BasePool := (.leaf ⟨((-5645, -8240, -580), (-80,
    757,
    -9976), (8260, -5624, -493)), 2, 6, 10,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0376 : BasePool := (.node gPool8p93_pool93_part_0374
    gPool8p93_pool93_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0377 : BasePool := (.node gPool8p93_pool93_part_0373
    gPool8p93_pool93_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0378 : BasePool := (.node gPool8p93_pool93_part_0370
    gPool8p93_pool93_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0379 : BasePool := (.node gPool8p93_pool93_part_0363
    gPool8p93_pool93_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0380 : BasePool := (.node gPool8p93_pool93_part_0348
    gPool8p93_pool93_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0381 : BasePool := (.node gPool8p93_pool93_part_0317
    gPool8p93_pool93_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0382 : BasePool := (.leaf ⟨((8555, -928, 5104), (1760,
    9779,
    -1172), (-4880, 1900, 8525)), 2, 6, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0383 : BasePool := (.leaf ⟨((4987, 8660, 484), (8540,
    -4805,
    -2020),
    (-1516, 1420, -9787)), 3, 3, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0384 : BasePool := (.node gPool8p93_pool93_part_0382
    gPool8p93_pool93_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0385 : BasePool := (.leaf ⟨((-6733, -7340, 944), (6740,
    -5555,
    4880), (-3056, 3920, 8683)), 3, 3, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0386 : BasePool := (.leaf ⟨((-6125, -700, -7880), (1412,
    9709,
    -1960), (7784, -2312, -5845)), 3, 4, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0387 : BasePool := (.node gPool8p93_pool93_part_0385
    gPool8p93_pool93_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0388 : BasePool := (.node gPool8p93_pool93_part_0384
    gPool8p93_pool93_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0389 : BasePool := (.leaf ⟨((5845, 4904, 6472),
    (7480, -6355, -1940), (3160, 5972, -7379)), 3, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0390 : BasePool := (.leaf ⟨((-7955, -5272, 3004),
    (-3160, -629, -9472), (5180, -8480, -1165)), 3, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0391 : BasePool := (.node gPool8p93_pool93_part_0389
    gPool8p93_pool93_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0392 : BasePool := (.leaf ⟨((6125, -5288,
    -5884), (5800, -2059, 7888), (-5380, -8240, 1805)), 3, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0393 : BasePool := (.leaf ⟨((-725, -9976, 232),
    (-1880, 365, 9820), (-9800, 668, -1901)), 3, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0394 : BasePool := (.node gPool8p93_pool93_part_0392
    gPool8p93_pool93_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0395 : BasePool := (.node gPool8p93_pool93_part_0391
    gPool8p93_pool93_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0396 : BasePool := (.node gPool8p93_pool93_part_0388
    gPool8p93_pool93_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0397 : BasePool := (.leaf ⟨((1165,
    -9472, 3004), (-8480, 629, 5272), (-5180, -3160, -7955)), 3, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0398 : BasePool := (.leaf ⟨((5125, 8348,
    -2036), (1900, 1211, 9748), (8380, -5380, -965)), 3, 5, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0399 : BasePool := (.node gPool8p93_pool93_part_0397
    gPool8p93_pool93_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0400 : BasePool := (.leaf ⟨((-7405,
    -6296, 2372), (6520, -5845, 4840), (-1660, 5128, 8429)), 3, 5, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0401 : BasePool := (.leaf ⟨((5125, 596,
    8572), (5380, -8005, -2660), (6700, 5972, -4421)), 3, 6, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0402 : BasePool := (.node gPool8p93_pool93_part_0400
    gPool8p93_pool93_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0403 : BasePool := (.node gPool8p93_pool93_part_0399
    gPool8p93_pool93_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0404 : BasePool := (.leaf ⟨((5365, -8392, -944), (8120,
    4819, 3308), (-2320, -2540, 9395)), 3, 6, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0405 : BasePool := (.leaf ⟨((-2605, 8620, -4360), (-6740,
    1613, 7216), (6920, 4816, 5387)), 3, 6, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0406 : BasePool := (.node gPool8p93_pool93_part_0404
    gPool8p93_pool93_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0407 : BasePool := (.leaf ⟨((-5075, -7252, -4664), (2900,
    3661, -8848), (8120, -5840, 245)), 3, 6, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0408 : BasePool := (.leaf ⟨((-3475, 7624, 5468), (8120,
    5365, -2320), (-4700, 3632, -8051)), 3, 6, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0409 : BasePool := (.node gPool8p93_pool93_part_0407
    gPool8p93_pool93_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0410 : BasePool := (.node gPool8p93_pool93_part_0406
    gPool8p93_pool93_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0411 : BasePool := (.node gPool8p93_pool93_part_0403
    gPool8p93_pool93_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0412 : BasePool := (.node gPool8p93_pool93_part_0396
    gPool8p93_pool93_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0413 : BasePool := (.leaf ⟨((-7085, -52, -7064), (-1420,
    9811, 1352), (6920, 1960,
    -6955)), 3, 6, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0414 : BasePool := (.leaf ⟨((5845, 7016, -4088), (8120,
    -5075, 2900), (-40, -5012,
    -8659)), 3, 6, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0415 : BasePool := (.node gPool8p93_pool93_part_0413
    gPool8p93_pool93_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0416 : BasePool := (.leaf ⟨((245, -4664, -8848), (8120,
    -5075, 2900), (-5840,
    -7252, 3661)), 3, 6, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0417 : BasePool := (.leaf ⟨((-5051, -6460, 5732), (-532,
    -6395, -7676), (8620,
    -4180, 2885)), 4, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0418 : BasePool := (.node gPool8p93_pool93_part_0416
    gPool8p93_pool93_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0419 : BasePool := (.node gPool8p93_pool93_part_0415
    gPool8p93_pool93_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0420 : BasePool := (.leaf ⟨((-8435, -4480, -2980), (4256,
    -2165,
    -8792), (3292, -8680, 3731)), 4, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0421 : BasePool := (.leaf ⟨((-2677, -6560, -7064),
    (-4480,
    -5645,
    6940), (-8536, 5020, -1427)), 4, 3, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0422 : BasePool := (.node gPool8p93_pool93_part_0420
    gPool8p93_pool93_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0423 : BasePool := (.leaf ⟨((1555, 9860, 680), (5372,
    -1421,
    8320), (8296, -928, -5515)), 4, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0424 : BasePool := (.leaf ⟨((-3955, -1760, -9020), (9152,
    139, -4040),
    (836, -9848, 1555)), 4, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0425 : BasePool := (.node gPool8p93_pool93_part_0423
    gPool8p93_pool93_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0426 : BasePool := (.node gPool8p93_pool93_part_0422
    gPool8p93_pool93_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0427 : BasePool := (.node gPool8p93_pool93_part_0419
    gPool8p93_pool93_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0428 : BasePool := (.leaf ⟨((8845, 4640, -580), (-4672,
    8821, -680), (196, 872, 9965)), 4, 4, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0429 : BasePool := (.leaf ⟨((6989, -6752, 2380), (-4640,
    -6805,
    -5680), (5452, 2864, -7885)), 4, 4, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0430 : BasePool := (.node gPool8p93_pool93_part_0428
    gPool8p93_pool93_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0431 : BasePool := (.leaf ⟨((5677, -8236, 200), (5036,
    3277,
    -8000), (6520, 4640, 6005)), 4, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0432 : BasePool := (.leaf ⟨((979, 6728, 7340), (7480,
    -5365,
    3920),
    (6572, 5104, -5555)), 4, 4, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0433 : BasePool := (.node gPool8p93_pool93_part_0431
    gPool8p93_pool93_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0434 : BasePool := (.node gPool8p93_pool93_part_0430
    gPool8p93_pool93_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0435 : BasePool := (.leaf ⟨((7085, 4684, -5288), (5620,
    -8275, 200), (-4280, -3112, -8491)), 4, 5, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0436 : BasePool := (.leaf ⟨((-5125, -6548, -5564),
    (-7900,
    6139, 52), (3380, 4420, -8315)), 4, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0437 : BasePool := (.node gPool8p93_pool93_part_0435
    gPool8p93_pool93_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0438 : BasePool := (.leaf ⟨((245, -2000, -9800), (5840,
    7987, -1484), (8120, -5684, 1363)), 4, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0439 : BasePool := (.leaf ⟨((-5485, -2204, -8072),
    (-2020,
    9715, -1280), (8120, 928, -5771)), 4, 5, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0440 : BasePool := (.node gPool8p93_pool93_part_0438
    gPool8p93_pool93_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0441 : BasePool := (.node gPool8p93_pool93_part_0437
    gPool8p93_pool93_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0442 : BasePool := (.node gPool8p93_pool93_part_0434
    gPool8p93_pool93_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0443 : BasePool := (.node gPool8p93_pool93_part_0427
    gPool8p93_pool93_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0444 : BasePool := (.node gPool8p93_pool93_part_0412
    gPool8p93_pool93_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0445 : BasePool := (.leaf ⟨((-4235, 8312, -3616), (-7480,
    -5459, -3788), (-5120, 1100, 8525)), 4, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0446 : BasePool := (.leaf ⟨((5845, 4904, -6472), (7480,
    -6355, 1940), (-3160, -5972, -7379)), 4, 6, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0447 : BasePool := (.node gPool8p93_pool93_part_0445
    gPool8p93_pool93_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0448 : BasePool := (.leaf ⟨((-7685, -6196, 1628), (-580,
    3205, 9460), (-6380, 7172, -2821)), 4, 6, 24,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0449 : BasePool := (.leaf ⟨((-5365, -7480, -3920),
    (-3016,
    6035, -7388), (7888, -2780, -5491)), 2, 2, 7,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0450 : BasePool := (.node gPool8p93_pool93_part_0448
    gPool8p93_pool93_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0451 : BasePool := (.node gPool8p93_pool93_part_0447
    gPool8p93_pool93_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0452 : BasePool := (.leaf ⟨((4525, -8120, -3700), (7064,
    725, 7048), (-5452, -5800, 6061)),
    2, 3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0453 : BasePool := (.leaf ⟨((-955, -7580, -6460), (-4564,
    -5435, 7052), (-8852, 3620, -2939)), 3,
    3, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0454 : BasePool := (.node gPool8p93_pool93_part_0452
    gPool8p93_pool93_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0455 : BasePool := (.leaf ⟨((-3853, -8320, -4004), (2080,
    3445, -9160), (8996, -4360, 403)),
    2, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0456 : BasePool := (.leaf ⟨((7315, -6520, 2020), (-5288,
    -3541, 7720), (-4316, -6712, -6035)), 3,
    4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0457 : BasePool := (.node gPool8p93_pool93_part_0455
    gPool8p93_pool93_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0458 : BasePool := (.node gPool8p93_pool93_part_0454
    gPool8p93_pool93_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0459 : BasePool := (.node gPool8p93_pool93_part_0451
    gPool8p93_pool93_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0460 : BasePool := (.leaf ⟨((-245, -2000, 9800), (-6160,
    -7693, -1724),
    (7880, -6076, -1043)), 2, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0461 : BasePool := (.leaf ⟨((365, 2456, -9692), (-9320,
    3595, 560), (3620,
    9008, 2419)), 2, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0462 : BasePool := (.node gPool8p93_pool93_part_0460
    gPool8p93_pool93_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0463 : BasePool := (.leaf ⟨((-6955, 680, -7160), (6920,
    3347, -6404), (1960,
    -9404, -2797)), 2, 5, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0464 : BasePool := (.leaf ⟨((245, 6640, -7480), (-2608,
    -7181, -6460), (-9656,
    2108, 1555)), 3, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0465 : BasePool := (.node gPool8p93_pool93_part_0463
    gPool8p93_pool93_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0466 : BasePool := (.node gPool8p93_pool93_part_0462
    gPool8p93_pool93_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0467 : BasePool := (.leaf ⟨((235, 9920, -1280), (4928,
    -1229, -8620),
    (-8704, -428, -4915)), 3, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0468 : BasePool := (.leaf ⟨((5555, -3920, 7340), (4880,
    8683, 944), (-6740,
    3056, 6733)), 3, 5, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0469 : BasePool := (.node gPool8p93_pool93_part_0467
    gPool8p93_pool93_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0470 : BasePool := (.leaf ⟨((1915, 9404, -2828), (-20,
    2885,
    9580), (9820,
    -1828, 571)), 3, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0471 : BasePool := (.leaf ⟨((1235, -980, 9880), (9836,
    -1235, -1352), (1352, 9880,
    811)), 4, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0472 : BasePool := (.node gPool8p93_pool93_part_0470
    gPool8p93_pool93_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0473 : BasePool := (.node gPool8p93_pool93_part_0469
    gPool8p93_pool93_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0474 : BasePool := (.node gPool8p93_pool93_part_0466
    gPool8p93_pool93_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0475 : BasePool := (.node gPool8p93_pool93_part_0459
    gPool8p93_pool93_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0476 : BasePool := (.leaf ⟨((1925, -9380, -2900), (-9716,
    -2245, 812), (-1412, 2660, -9541)), 4, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0477 : BasePool := (.leaf ⟨((1939, 2660, -9448), (5852,
    -8045,
    -1064), (-7880, -5320, -3115)), 4, 2, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0478 : BasePool := (.node gPool8p93_pool93_part_0476
    gPool8p93_pool93_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0479 : BasePool := (.leaf ⟨((307, 7424, -6700), (-3776,
    6293, 6800), (9260, 2320, 2995)), 4, 4, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0480 : BasePool := (.leaf ⟨((5075, -3500, 7880), (8468,
    301,
    -5320), (1624, 9368, 3115)), 3, 4, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0481 : BasePool := (.node gPool8p93_pool93_part_0479
    gPool8p93_pool93_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0482 : BasePool := (.node gPool8p93_pool93_part_0478
    gPool8p93_pool93_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0483 : BasePool := (.leaf ⟨((5415, -4770, -6930),
    (-7578, -6345, -1554), (-3654, 6090, -7047)), 0, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0484 : BasePool := (.leaf ⟨((-1229, 9920, -428),
    (-4928, -235, 8704), (8620, 1280, 4915)), 3, 3, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0485 : BasePool := (.node gPool8p93_pool93_part_0483
    gPool8p93_pool93_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0486 : BasePool := (.leaf ⟨((-2885, -8620,
    4180), (-9580, 2605, -1240), (-20, -4360, -9005)), 3, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0487 : BasePool := (.leaf ⟨((2605, 6920, -6740),
    (-4280, 7085, 5620), (8660, 1420, 4805)), 3, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0488 : BasePool := (.node gPool8p93_pool93_part_0486
    gPool8p93_pool93_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0489 : BasePool := (.node gPool8p93_pool93_part_0485
    gPool8p93_pool93_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0490 : BasePool := (.node gPool8p93_pool93_part_0482
    gPool8p93_pool93_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0491 : BasePool := (.leaf ⟨((-6667, 7400, -944), (-4760,
    -3245, 8180), (5744, 5900, 5683)), 2, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0492 : BasePool := (.leaf ⟨((-6989, 5452, 4640), (2380,
    7885, -5680), (-6752, -2864, -6805)), 2, 4, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0493 : BasePool := (.node gPool8p93_pool93_part_0491
    gPool8p93_pool93_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0494 : BasePool := (.leaf ⟨((8635, 5020, -580), (-308,
    1669,
    9860), (5044, -8492, 1595)), 2, 4, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0495 : BasePool := (.leaf ⟨((-7483, -4156, -5180),
    (-5644,
    -133, 8260), (-3500, 9100, -2245)), 2, 4, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0496 : BasePool := (.node gPool8p93_pool93_part_0494
    gPool8p93_pool93_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0497 : BasePool := (.node gPool8p93_pool93_part_0493
    gPool8p93_pool93_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0498 : BasePool := (.leaf ⟨((5365, 8392, 944), (-8120,
    4819,
    3308), (2320, -2540, 9395)), 2, 6, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0499 : BasePool := (.leaf ⟨((-6635, 7472, 496), (2320,
    1421,
    9628), (7120, 6500, -2675)), 3, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0500 : BasePool := (.node gPool8p93_pool93_part_0498
    gPool8p93_pool93_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0501 : BasePool := (.leaf ⟨((-4235, -3616, -8312),
    (-5120,
    8525, -1100), (7480, 3788, -5459)), 3, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0502 : BasePool := (.leaf ⟨((-6005, -6520, -4640), (200,
    5677, -8236), (8000, -5036, -3277)), 3, 6, 21,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0503 : BasePool := (.node gPool8p93_pool93_part_0501
    gPool8p93_pool93_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0504 : BasePool := (.node gPool8p93_pool93_part_0500
    gPool8p93_pool93_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0505 : BasePool := (.node gPool8p93_pool93_part_0497
    gPool8p93_pool93_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0506 : BasePool := (.node gPool8p93_pool93_part_0490
    gPool8p93_pool93_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0507 : BasePool := (.node gPool8p93_pool93_part_0475
    gPool8p93_pool93_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0508 : BasePool := (.node gPool8p93_pool93_part_0444
    gPool8p93_pool93_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0509 : BasePool := (.node gPool8p93_pool93_part_0381
    gPool8p93_pool93_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p93_pool93_part_0510 : BasePool := (.node gPool8p93_pool93_part_0254
    gPool8p93_pool93_part_0509)

/-- Generated certificate root. -/
noncomputable def pool93 : BasePool := gPool8p93_pool93_part_0510

theorem pool93_ok : poolValid 23 29 dirs23 dirs29 pool93 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
