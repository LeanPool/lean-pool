/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p36 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool36` for the quad geo pool8p36 case. -/
noncomputable abbrev gPool8p36_pool36_part_0000 : BasePool := (.leaf ⟨((-441, -3738, -9270), (9138,
    3609, -1890), (4050, -8550, 3255)), 0, 1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0001 : BasePool := (.leaf ⟨((4281, -8730, -2358), (2610,
    -1305,
    9570), (-8658, -4710, 1719)), 0, 3, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0002 : BasePool := (.node gPool8p36_pool36_part_0000
    gPool8p36_pool36_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0003 : BasePool := (.leaf ⟨((-1431, 5310, 8358), (9450,
    3255,
    -450), (-2958, 7830, -5481)), 0, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0004 : BasePool := (.leaf ⟨((-3255, -4410, 8370), (7074,
    4743,
    5250), (-6282, 7626, 1575)), 0, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0005 : BasePool := (.node gPool8p36_pool36_part_0003
    gPool8p36_pool36_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0006 : BasePool := (.node gPool8p36_pool36_part_0002
    gPool8p36_pool36_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0007 : BasePool := (.leaf ⟨((-153, 6654, 7470),
    (1770, -7335, 6570), (9846, 1422, -1065)), 0, 4, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0008 : BasePool := (.leaf ⟨((5415, -3654, 7578), (6930,
    7047, -1554), (-4770, 6090, 6345)), 0, 5, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0009 : BasePool := (.node gPool8p36_pool36_part_0007
    gPool8p36_pool36_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0010 : BasePool := (.leaf ⟨((-1305, -9918, 174),
    (-5130, 825, 8550), (-8490, 1026, -5193)), 0, 6, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0011 : BasePool := (.leaf ⟨((-9705, 594, 2358), (90,
    9783, -2094), (-2430, -2010, -9495)), 0, 6, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0012 : BasePool := (.node gPool8p36_pool36_part_0010
    gPool8p36_pool36_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0013 : BasePool := (.node gPool8p36_pool36_part_0009
    gPool8p36_pool36_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0014 : BasePool := (.node gPool8p36_pool36_part_0006
    gPool8p36_pool36_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0015 : BasePool := (.leaf ⟨((-7335,
    5202, -4386), (-1530, -7545, -6390), (-6630, -4014, 6327)), 0, 6, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0016 : BasePool := (.leaf ⟨((-205,
    6860, 7280), (9940, 955, -620), (-1120, 7220, -6835)), 1, 0, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0017 : BasePool := (.node gPool8p36_pool36_part_0015
    gPool8p36_pool36_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0018 : BasePool := (.leaf ⟨((-4805,
    8540, -2020), (4060, 4205, 8120), (7780, 3080, -5485)), 4, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0019 : BasePool := (.leaf ⟨((-3879, -4122,
    -8250), (-8478, -1929, 4950), (-3630, 8910, -2745)), 0, 1, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0020 : BasePool := (.node gPool8p36_pool36_part_0018
    gPool8p36_pool36_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0021 : BasePool := (.node gPool8p36_pool36_part_0017
    gPool8p36_pool36_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0022 : BasePool := (.leaf ⟨((4455, 6090, 6570), (6846,
    -7047, 1890), (5778, 3654, -7305)), 0, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0023 : BasePool := (.leaf ⟨((7641,
    6138, 2010), (2862, -6009, 7470), (5790, -5130, -6345)), 0, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0024 : BasePool := (.node gPool8p36_pool36_part_0022
    gPool8p36_pool36_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0025 : BasePool := (.leaf ⟨((-3879, 6978, 6030), (9222,
    2871, 2610), (90, 6570, -7545)), 0, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0026 : BasePool := (.leaf ⟨((-5145,
    7830, -3510), (-4158, 1305, 9006), (7506, 6090, 2583)), 0, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0027 : BasePool := (.node gPool8p36_pool36_part_0025
    gPool8p36_pool36_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0028 : BasePool := (.node gPool8p36_pool36_part_0024
    gPool8p36_pool36_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0029 : BasePool := (.node gPool8p36_pool36_part_0021
    gPool8p36_pool36_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0030 : BasePool := (.node gPool8p36_pool36_part_0014
    gPool8p36_pool36_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0031 : BasePool := (.leaf ⟨((8439, -2610, -4698), (1350,
    9495, -2850), (5202, 1770, 8361)), 0, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0032 : BasePool := (.leaf ⟨((8505, -4470, 2790), (-1038,
    -6615, -7434), (5166, 6030, -6087)), 0, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0033 : BasePool := (.node gPool8p36_pool36_part_0031
    gPool8p36_pool36_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0034 : BasePool := (.leaf ⟨((-1767, 8910, 4194), (-8406,
    855, -5358), (-5130, -4470, 7335)), 0, 2, 23,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0035 : BasePool := (.leaf ⟨((1575, 9870, -450), (9222,
    -1305, 3654), (3546, -990, -9303)), 0, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0036 : BasePool := (.node gPool8p36_pool36_part_0034
    gPool8p36_pool36_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0037 : BasePool := (.node gPool8p36_pool36_part_0033
    gPool8p36_pool36_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0038 : BasePool := (.leaf ⟨((-5193, -8550, 174), (1026,
    -825, -9918), (8490, -5130, 1305)), 0, 3,
    18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0039 : BasePool := (.leaf ⟨((-8649, 2982, 4050), (2418,
    -4599, 8550), (4410, 8370, 3255)), 0, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0040 : BasePool := (.node gPool8p36_pool36_part_0038
    gPool8p36_pool36_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0041 : BasePool := (.leaf ⟨((-7545, -6390, -1530),
    (-4014,
    6327, -6630), (5202, -4386, -7335)), 0, 4, 10,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0042 : BasePool := (.leaf ⟨((-1305, 3654, 9222), (9810,
    -903, 1746), (1470, 9270, -3465)), 0, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0043 : BasePool := (.node gPool8p36_pool36_part_0041
    gPool8p36_pool36_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0044 : BasePool := (.node gPool8p36_pool36_part_0040
    gPool8p36_pool36_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0045 : BasePool := (.node gPool8p36_pool36_part_0037
    gPool8p36_pool36_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0046 : BasePool := (.leaf ⟨((5895, -7710, -2430), (2010,
    4311, -8802), (7830, 4698, 4089)),
    0, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0047 : BasePool := (.leaf ⟨((2745, 8250, 4950), (3630,
    3879,
    -8478), (-8910, 4122, -1929)), 0, 5,
    19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0048 : BasePool := (.node gPool8p36_pool36_part_0046
    gPool8p36_pool36_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0049 : BasePool := (.leaf ⟨((8505, -1038, -5166), (4470,
    6615, 6030), (2790, -7434, 6087)), 0,
    6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0050 : BasePool := (.leaf ⟨((-6035, 2020, 7720), (7652,
    4211, 4880), (-2264, 8848, -4085)), 1, 1, 2,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0051 : BasePool := (.node gPool8p36_pool36_part_0049
    gPool8p36_pool36_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0052 : BasePool := (.node gPool8p36_pool36_part_0048
    gPool8p36_pool36_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0053 : BasePool := (.leaf ⟨((1805, 9440, 2780), (9248,
    -661,
    -3760), (-3364, 3248, -8845)),
    1, 1, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0054 : BasePool := (.leaf ⟨((-2797, -4696, -8380), (4904,
    -8203, 2960), (-8260, -3280, 4595)), 1,
    1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0055 : BasePool := (.node gPool8p36_pool36_part_0053
    gPool8p36_pool36_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0056 : BasePool := (.leaf ⟨((7819, 4792, 4000), (-5240,
    1555, 8380), (3392, -8644, 3725)), 1,
    1, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0057 : BasePool := (.leaf ⟨((-7237, 6884, -580), (-1516,
    -763, 9860), (6740, 7220, 1595)), 1, 1, 22,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0058 : BasePool := (.node gPool8p36_pool36_part_0056
    gPool8p36_pool36_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0059 : BasePool := (.node gPool8p36_pool36_part_0055
    gPool8p36_pool36_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0060 : BasePool := (.node gPool8p36_pool36_part_0052
    gPool8p36_pool36_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0061 : BasePool := (.node gPool8p36_pool36_part_0045
    gPool8p36_pool36_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0062 : BasePool := (.node gPool8p36_pool36_part_0030
    gPool8p36_pool36_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0063 : BasePool := (.leaf ⟨((-6635, 2320, 7120), (1616,
    -8845, 4388),
    (7312, 4060, 5491)), 1, 2, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0064 : BasePool := (.leaf ⟨((-6773, 2080, -7064), (-640,
    9395, 3380), (7336,
    2740, -6227)), 1, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0065 : BasePool := (.node gPool8p36_pool36_part_0063
    gPool8p36_pool36_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0066 : BasePool := (.leaf ⟨((-8909, 4480, -812), (2912,
    4235, -8584), (-3500,
    -7880, -5075)), 1, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0067 : BasePool := (.leaf ⟨((5515, 8320, -680), (-8224,
    5555, 1268), (1432, -140,
    9901)), 1, 2, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0068 : BasePool := (.node gPool8p36_pool36_part_0066
    gPool8p36_pool36_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0069 : BasePool := (.node gPool8p36_pool36_part_0065
    gPool8p36_pool36_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0070 : BasePool := (.leaf ⟨((-2765, 8320, -4820), (-9376,
    -3445, -568),
    (-2132, 4360, 8749)), 1, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0071 : BasePool := (.leaf ⟨((-4805, 2020, -8540), (-7916,
    3205, 5212),
    (3788, 9260, 59)), 1, 2, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0072 : BasePool := (.node gPool8p36_pool36_part_0070
    gPool8p36_pool36_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0073 : BasePool := (.leaf ⟨((5491, 7120, -4388), (7312,
    -6635, -1616),
    (-4060, -2320, -8845)), 1, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0074 : BasePool := (.leaf ⟨((-1141, 9440, -3112), (1088,
    -2995, -9484),
    (-9880, -1420, -685)), 1, 3, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0075 : BasePool := (.node gPool8p36_pool36_part_0073
    gPool8p36_pool36_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0076 : BasePool := (.node gPool8p36_pool36_part_0072
    gPool8p36_pool36_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0077 : BasePool := (.node gPool8p36_pool36_part_0069
    gPool8p36_pool36_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0078 : BasePool := (.leaf ⟨((8557, -2780, -4376),
    (-4060, -8845, -2320), (-3224, 3760, -8693)), 1, 3, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0079 : BasePool := (.leaf ⟨((-3973, -580, 9164),
    (8620, 3205, 3940), (-3164, 9460, -773)), 1, 3, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0080 : BasePool := (.node gPool8p36_pool36_part_0078
    gPool8p36_pool36_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0081 : BasePool := (.leaf ⟨((9605, -2740, -580),
    (-2468, -7301, -6380), (1324, 6268, -7685)), 1, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0082 : BasePool := (.leaf ⟨((2539, 8848, -3920),
    (-3920, -2765, -8780), (-8848, 3764, 2765)), 1, 4, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0083 : BasePool := (.node gPool8p36_pool36_part_0081
    gPool8p36_pool36_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0084 : BasePool := (.node gPool8p36_pool36_part_0080
    gPool8p36_pool36_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0085 : BasePool := (.leaf ⟨((-5771,
    -8072, -1280), (-8120, 5485, 2020), (-928, 2204, -9715)), 1, 4, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0086 : BasePool := (.leaf ⟨((-6131,
    7708, -1760), (7780, 5485, -3080), (-1408, -3256, -9355)), 1, 4, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0087 : BasePool := (.node gPool8p36_pool36_part_0085
    gPool8p36_pool36_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0088 : BasePool := (.leaf ⟨((4595, -7216, -5188), (3280,
    6805, -6560), (8260, 1312, 5491)), 1, 5, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0089 : BasePool := (.leaf ⟨((-1715, -7604, -6272),
    (-8780,
    -1715, 4480), (-4480, 6272, -6379)), 1, 5, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0090 : BasePool := (.node gPool8p36_pool36_part_0088
    gPool8p36_pool36_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0091 : BasePool := (.node gPool8p36_pool36_part_0087
    gPool8p36_pool36_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0092 : BasePool := (.node gPool8p36_pool36_part_0084
    gPool8p36_pool36_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0093 : BasePool := (.node gPool8p36_pool36_part_0077
    gPool8p36_pool36_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0094 : BasePool := (.leaf ⟨((-685, 7064, 7052), (-5720,
    5515, -6080), (-8180, -4448, 3661)),
    1, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0095 : BasePool := (.leaf ⟨((-5645, -8240, 580), (-80,
    757,
    9976), (-8260, 5624, -493)), 1, 5, 16,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0096 : BasePool := (.node gPool8p36_pool36_part_0094
    gPool8p36_pool36_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0097 : BasePool := (.leaf ⟨((-6955, 7064, 1352), (6920,
    7085, -1420), (-1960, -52, -9811)), 1, 5, 18,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0098 : BasePool := (.leaf ⟨((4795, -8468, -2324), (-8260,
    -3451, -4468), (2980, 4060, -8645)), 1, 5, 23,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0099 : BasePool := (.node gPool8p36_pool36_part_0097
    gPool8p36_pool36_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0100 : BasePool := (.node gPool8p36_pool36_part_0096
    gPool8p36_pool36_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0101 : BasePool := (.leaf ⟨((9395, 332, -3424), (2740,
    5299,
    8032), (2080, -8480, 4885)), 1,
    5, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0102 : BasePool := (.leaf ⟨((6955, 5320, 4840), (-5720,
    8173, -764), (-4360, -2236, 8723)), 1, 6, 9,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0103 : BasePool := (.node gPool8p36_pool36_part_0101
    gPool8p36_pool36_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0104 : BasePool := (.leaf ⟨((-1675, -8512, -4984),
    (-5600,
    -3341, 7588), (-8120, 4060, -4205)), 1,
    6, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0105 : BasePool := (.leaf ⟨((-9485, -1712, -2684),
    (-2320,
    -2059, 9512), (-2180, 9640, 1555)), 1, 6,
    10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0106 : BasePool := (.node gPool8p36_pool36_part_0104
    gPool8p36_pool36_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0107 : BasePool := (.node gPool8p36_pool36_part_0103
    gPool8p36_pool36_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0108 : BasePool := (.node gPool8p36_pool36_part_0100
    gPool8p36_pool36_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0109 : BasePool := (.leaf ⟨((6835, -5228, 5104), (620,
    7379,
    6728), (-7280,
    -4280, 5365)), 1, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0110 : BasePool := (.leaf ⟨((-1525, 1256, -9808), (9880,
    595, -1460), (400, -9908,
    -1331)), 1, 6, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0111 : BasePool := (.node gPool8p36_pool36_part_0109
    gPool8p36_pool36_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0112 : BasePool := (.leaf ⟨((7955, 6040, 580), (5992,
    -7669,
    -2320), (-956, 2192,
    -9715)), 4, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0113 : BasePool := (.leaf ⟨((-5491, 7312, 4060), (-7120,
    -6635, 2320), (4388, -1616,
    8845)), 4, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0114 : BasePool := (.node gPool8p36_pool36_part_0112
    gPool8p36_pool36_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0115 : BasePool := (.node gPool8p36_pool36_part_0111
    gPool8p36_pool36_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0116 : BasePool := (.leaf ⟨((7469, 5992, -2900), (-1400,
    5675, 8120), (6508,
    -5656, 5075)), 4, 1, 22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0117 : BasePool := (.leaf ⟨((8315, -4820, -2780), (-5156,
    -4795, -7108), (2092,
    7340, -6469)), 4, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0118 : BasePool := (.node gPool8p36_pool36_part_0116
    gPool8p36_pool36_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0119 : BasePool := (.leaf ⟨((-811, -8600, -5048), (-2552,
    5075, -8236),
    (9640, 620, -2605)), 4, 2, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0120 : BasePool := (.leaf ⟨((-8315, 2780, 4820), (4364,
    8635, 2548), (-3452,
    4220, -8389)), 4, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0121 : BasePool := (.node gPool8p36_pool36_part_0119
    gPool8p36_pool36_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0122 : BasePool := (.node gPool8p36_pool36_part_0118
    gPool8p36_pool36_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0123 : BasePool := (.node gPool8p36_pool36_part_0115
    gPool8p36_pool36_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0124 : BasePool := (.node gPool8p36_pool36_part_0108
    gPool8p36_pool36_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0125 : BasePool := (.node gPool8p36_pool36_part_0093
    gPool8p36_pool36_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0126 : BasePool := (.node gPool8p36_pool36_part_0062
    gPool8p36_pool36_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0127 : BasePool := (.leaf ⟨((-3947,
    6080, 6896), (1280, 7795, -6140), (-9104, -1540, -3853)), 4, 3, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0128 : BasePool := (.leaf ⟨((1709, -5300,
    -8312), (3212, 8275, -4616), (9320, -1880, 3115)), 4, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0129 : BasePool := (.node gPool8p36_pool36_part_0127
    gPool8p36_pool36_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0130 : BasePool := (.leaf ⟨((5683,
    -7444, -3520), (-8044, -5933, -440), (-1760, 3080, -9355)), 4, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0131 : BasePool := (.leaf ⟨((-3667,
    -6644, 6520), (8756, -83, 4840), (-3160, 7480, 5845)), 4, 4, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0132 : BasePool := (.node gPool8p36_pool36_part_0130
    gPool8p36_pool36_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0133 : BasePool := (.node gPool8p36_pool36_part_0129
    gPool8p36_pool36_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0134 : BasePool := (.leaf ⟨((-1925, -7948, -5764), (4700,
    4411, -7652), (8620, -4180, 2885)), 4, 5, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0135 : BasePool := (.leaf ⟨((7795, -1540, 6080), (-6140,
    -3853, 6896), (1280, -9104, -3947)), 4, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0136 : BasePool := (.node gPool8p36_pool36_part_0134
    gPool8p36_pool36_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0137 : BasePool := (.leaf ⟨((5555, -8144, 1708), (4880,
    1525, -8600), (6740, 5608, 4819)), 4, 5, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0138 : BasePool := (.leaf ⟨((-9275, -2716, 2588), (2380,
    -9595, -1540), (2900, -812, 9541)), 4, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0139 : BasePool := (.node gPool8p36_pool36_part_0137
    gPool8p36_pool36_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0140 : BasePool := (.node gPool8p36_pool36_part_0136
    gPool8p36_pool36_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0141 : BasePool := (.node gPool8p36_pool36_part_0133
    gPool8p36_pool36_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0142 : BasePool := (.leaf ⟨((-245, -10000, 200), (-6640,
    13,
    -7484), (7480, -316, -6637)), 4, 6, 8,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0143 : BasePool := (.leaf ⟨((-685, -7052, -7064), (8180,
    3661, -4448), (5720, -6080, 5515)), 4, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0144 : BasePool := (.node gPool8p36_pool36_part_0142
    gPool8p36_pool36_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0145 : BasePool := (.leaf ⟨((-1035, -3312, 9384), (-5520,
    -7659, -3312), (8280, -5520, -1035)), 0, 5, 0,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0146 : BasePool := (.leaf ⟨((-1595, -7540, 6380), (-5452,
    6061, 5800), (-8236, -2552, -5075)), 4, 4, 9,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0147 : BasePool := (.node gPool8p36_pool36_part_0145
    gPool8p36_pool36_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0148 : BasePool := (.node gPool8p36_pool36_part_0144
    gPool8p36_pool36_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0149 : BasePool := (.leaf ⟨((-8845, 3248, -3364), (-4640,
    -6989, 5452), (-580, 6380, 7685)),
    1, 6, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0150 : BasePool := (.leaf ⟨((7337, 1334, -6670), (-3910,
    8855, -2530), (5566, 4462, 7015)), 1, 4,
    0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0151 : BasePool := (.node gPool8p36_pool36_part_0149
    gPool8p36_pool36_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0152 : BasePool := (.leaf ⟨((-5655, 6786, 4698), (-3510,
    3177, -8814), (-7470, -6630, 585)), 0,
    5, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0153 : BasePool := (.leaf ⟨((-1925, 8620, -4700), (2900,
    5075, 8120), (9380, 200, -3475)), 1, 0, 10,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0154 : BasePool := (.node gPool8p36_pool36_part_0152
    gPool8p36_pool36_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0155 : BasePool := (.node gPool8p36_pool36_part_0151
    gPool8p36_pool36_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0156 : BasePool := (.node gPool8p36_pool36_part_0148
    gPool8p36_pool36_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0157 : BasePool := (.node gPool8p36_pool36_part_0141
    gPool8p36_pool36_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0158 : BasePool := (.leaf ⟨((4435, -7220, 5320), (-7220,
    -6395, -2660),
    (5320, -2660, -8045)), 1, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0159 : BasePool := (.leaf ⟨((3245, 8180, 4760), (2380,
    4165,
    -8780), (-9160,
    3980, -595)), 1, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0160 : BasePool := (.node gPool8p36_pool36_part_0158
    gPool8p36_pool36_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0161 : BasePool := (.leaf ⟨((3245, -280, -9460), (-6520,
    -7315, -2020),
    (-6860, 6820, -2555)), 1, 0, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0162 : BasePool := (.leaf ⟨((5895, 3090, -7470), (-7626,
    5193, -3870),
    (2682, 7974, 5415)), 0, 4, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0163 : BasePool := (.node gPool8p36_pool36_part_0161
    gPool8p36_pool36_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0164 : BasePool := (.node gPool8p36_pool36_part_0160
    gPool8p36_pool36_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0165 : BasePool := (.leaf ⟨((-13, -6640, 7484), (-10000,
    245,
    200), (-316, -7480, -6637)), 1, 3, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0166 : BasePool := (.leaf ⟨((-2765, 8404, 4672), (-4820,
    2995,
    -8240), (-8320, -4528, 3221)), 1, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0167 : BasePool := (.node gPool8p36_pool36_part_0165
    gPool8p36_pool36_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0168 : BasePool := (.leaf ⟨((1555, -260, 9880), (-260,
    9997, 304), (-9880, -304, 1547)), 1, 6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0169 : BasePool := (.leaf ⟨((-6635, 7312, -1616), (7120,
    5491,
    -4388), (-2320, -4060, -8845)), 1, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0170 : BasePool := (.node gPool8p36_pool36_part_0168
    gPool8p36_pool36_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0171 : BasePool := (.node gPool8p36_pool36_part_0167
    gPool8p36_pool36_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0172 : BasePool := (.node gPool8p36_pool36_part_0164
    gPool8p36_pool36_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0173 : BasePool := (.leaf ⟨((-955, -4564,
    8852), (7580, 5435, 3620), (-6460, 7052, 2939)), 1, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0174 : BasePool := (.leaf ⟨((-755, 1760, -9820),
    (-2048, 9611, 1880), (9764, 2152, -365)), 4, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0175 : BasePool := (.node gPool8p36_pool36_part_0173
    gPool8p36_pool36_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0176 : BasePool := (.leaf ⟨((1211, 5380, -8348),
    (9748, 965, 2036), (1900, -8380, -5125)), 4, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0177 : BasePool := (.leaf ⟨((965, 9748, -2036), (5380,
    1211, 8348), (8380, -1900, -5125)), 4, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0178 : BasePool := (.node gPool8p36_pool36_part_0176
    gPool8p36_pool36_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0179 : BasePool := (.node gPool8p36_pool36_part_0175
    gPool8p36_pool36_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0180 : BasePool := (.leaf ⟨((-2555, 6860,
    -6820), (4060, 7163, 5684), (8780, -1316, -4613)), 4, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0181 : BasePool := (.leaf ⟨((-9605, -580,
    -2740), (2740, -3973, -8764), (-580, -9164, 3973)), 4, 5, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0182 : BasePool := (.node gPool8p36_pool36_part_0180
    gPool8p36_pool36_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0183 : BasePool := (.leaf ⟨((-8855,
    1334, -4462), (-3910, -7337, 5566), (-2530, 6670, 7015)), 4, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0184 : BasePool := (.leaf ⟨((8525, -4000,
    3380), (4880, 3725, -7900), (1900, 8380, 5125)), 1, 0, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0185 : BasePool := (.node gPool8p36_pool36_part_0183
    gPool8p36_pool36_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0186 : BasePool := (.node gPool8p36_pool36_part_0182
    gPool8p36_pool36_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0187 : BasePool := (.node gPool8p36_pool36_part_0179
    gPool8p36_pool36_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0188 : BasePool := (.node gPool8p36_pool36_part_0172
    gPool8p36_pool36_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0189 : BasePool := (.node gPool8p36_pool36_part_0157
    gPool8p36_pool36_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0190 : BasePool := (.leaf ⟨((6635, 2320, 7120), (-4880,
    8555, 1760), (-5680, -4640, 6805)), 4, 0,
    6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0191 : BasePool := (.leaf ⟨((5485, 3080, -7780), (-8120,
    4205, -4060), (2020, 8540, 4805)), 4, 0, 13,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0192 : BasePool := (.node gPool8p36_pool36_part_0190
    gPool8p36_pool36_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0193 : BasePool := (.leaf ⟨((8315, 2780, 4820), (5380,
    -1805, -8240), (-1420, 9440, -2995)), 1, 0,
    3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0194 : BasePool := (.leaf ⟨((2555, 8780, -4060), (-9580,
    1715, -2320), (-1340, 4480, 8845)), 1, 0, 7,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0195 : BasePool := (.node gPool8p36_pool36_part_0193
    gPool8p36_pool36_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0196 : BasePool := (.node gPool8p36_pool36_part_0192
    gPool8p36_pool36_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0197 : BasePool := (.leaf ⟨((-4205, -3080, -8540), (8120,
    -5485, -2020), (-4060, -7780,
    4805)), 1, 0, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0198 : BasePool := (.leaf ⟨((-6087, -7434, 2790), (6030,
    -6615, -4470), (5166, -1038,
    8505)), 0, 4, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0199 : BasePool := (.node gPool8p36_pool36_part_0197
    gPool8p36_pool36_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0200 : BasePool := (.leaf ⟨((-2745, 8910, -3630), (-4950,
    1929, 8478), (8250, 4122,
    3879)), 0, 6, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0201 : BasePool := (.leaf ⟨((-2125, 8000, -5620), (-7120,
    2675, 6500), (6700, 5380,
    5125)), 1, 0, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0202 : BasePool := (.node gPool8p36_pool36_part_0200
    gPool8p36_pool36_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0203 : BasePool := (.node gPool8p36_pool36_part_0199
    gPool8p36_pool36_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0204 : BasePool := (.node gPool8p36_pool36_part_0196
    gPool8p36_pool36_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0205 : BasePool := (.leaf ⟨((-8075, -1880, -5600),
    (-5800,
    725,
    8120), (-1120, 9800, -1675)), 1, 0, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0206 : BasePool := (.leaf ⟨((-6035, 7480, -2780), (-7720,
    -6355,
    -340), (-2020, 1940, 9605)), 1, 0, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0207 : BasePool := (.node gPool8p36_pool36_part_0205
    gPool8p36_pool36_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0208 : BasePool := (.leaf ⟨((5485, -7780, 3080), (2020,
    4805,
    8540), (-8120, -4060, 4205)), 4, 0, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0209 : BasePool := (.leaf ⟨((-6873, -2610, 6786), (-6714,
    -1305,
    -7302), (2790, -9570, -855)), 0, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0210 : BasePool := (.node gPool8p36_pool36_part_0208
    gPool8p36_pool36_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0211 : BasePool := (.node gPool8p36_pool36_part_0207
    gPool8p36_pool36_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0212 : BasePool := (.leaf ⟨((297, 5790, -8154), (9654,
    -2295, -1278), (-2610, -7830, -5655)), 0, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0213 : BasePool := (.leaf ⟨((2745, -3630, 8910), (-2442,
    -9225, -3006), (9306, -1350, -3417)), 0, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0214 : BasePool := (.node gPool8p36_pool36_part_0212
    gPool8p36_pool36_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0215 : BasePool := (.leaf ⟨((3255, -9270, 1890),
    (9342, 3465, 906), (-1494, 1470, 9783)), 0, 2, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0216 : BasePool := (.leaf ⟨((5481, -7830, -2958), (8370,
    5145, 1890), (42, -3510, 9369)), 0, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0217 : BasePool := (.node gPool8p36_pool36_part_0215
    gPool8p36_pool36_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0218 : BasePool := (.node gPool8p36_pool36_part_0214
    gPool8p36_pool36_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0219 : BasePool := (.node gPool8p36_pool36_part_0211
    gPool8p36_pool36_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0220 : BasePool := (.node gPool8p36_pool36_part_0204
    gPool8p36_pool36_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0221 : BasePool := (.leaf ⟨((4953, -7470, 4446), (-7146,
    -585, 6978), (-4950, -6630, -5625)), 0, 3, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0222 : BasePool := (.leaf ⟨((7767, -6306, -90), (-4710,
    -5895, 6570), (-4194, -5058, -7545)), 0, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0223 : BasePool := (.node gPool8p36_pool36_part_0221
    gPool8p36_pool36_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0224 : BasePool := (.leaf ⟨((4455, 2010, -8730), (8814,
    -2727, 3870), (-1602, -9414, -2985)), 0, 4, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0225 : BasePool := (.leaf ⟨((-855, -9810, -1770), (7974,
    393, -6030), (5982, -1926, 7785)), 0, 4, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0226 : BasePool := (.node gPool8p36_pool36_part_0224
    gPool8p36_pool36_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0227 : BasePool := (.node gPool8p36_pool36_part_0223
    gPool8p36_pool36_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0228 : BasePool := (.leaf ⟨((-585, -8814, 4698), (6630,
    3177, 6786), (-7470, 3510, 5655)), 0, 5,
    12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0229 : BasePool := (.leaf ⟨((6345, -4770, 6090), (-630,
    -8169, -5742), (7710, 3258, -5481)), 0, 5, 24,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0230 : BasePool := (.node gPool8p36_pool36_part_0228
    gPool8p36_pool36_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0231 : BasePool := (.leaf ⟨((-2295, -3366, -9138), (8910,
    3063, -3366), (3930, -8910, 2295)), 0, 5,
    24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0232 : BasePool := (.leaf ⟨((-5895, -7626, -2682), (3090,
    -5193, 7974), (-7470, 3870, 5415)), 0, 6, 8,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0233 : BasePool := (.node gPool8p36_pool36_part_0231
    gPool8p36_pool36_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0234 : BasePool := (.node gPool8p36_pool36_part_0230
    gPool8p36_pool36_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0235 : BasePool := (.node gPool8p36_pool36_part_0227
    gPool8p36_pool36_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0236 : BasePool := (.leaf ⟨((-1065, 4122, 9054), (-7470,
    -6345, 2010), (6570, -6546,
    3753)), 0, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0237 : BasePool := (.leaf ⟨((-4455, -4602, 7686), (3630,
    -8775, -3150), (8190, 1386,
    5577)), 0, 6, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0238 : BasePool := (.node gPool8p36_pool36_part_0236
    gPool8p36_pool36_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0239 : BasePool := (.leaf ⟨((-1613, 8716, -4640), (9716,
    563, -2320), (-1760,
    -4880, -8555)), 1, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0240 : BasePool := (.leaf ⟨((571, 1828, 9820), (9580,
    -2885,
    -20), (2828, 9404,
    -1915)), 1, 1, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0241 : BasePool := (.node gPool8p36_pool36_part_0239
    gPool8p36_pool36_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0242 : BasePool := (.node gPool8p36_pool36_part_0238
    gPool8p36_pool36_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0243 : BasePool := (.leaf ⟨((-3373, 5036, -7960), (1364,
    8627, 4880),
    (9320, 560, -3595)), 1, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0244 : BasePool := (.leaf ⟨((2605, 1240, 9580), (-9512,
    2059, 2320), (-1684,
    -9712, 1715)), 1, 1, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0245 : BasePool := (.node gPool8p36_pool36_part_0243
    gPool8p36_pool36_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0246 : BasePool := (.leaf ⟨((-6395, -2660, -7220),
    (-7372,
    -571, 6740),
    (-2204, 9628, -1595)), 1, 1, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0247 : BasePool := (.leaf ⟨((2555, 1340, -9580), (4588,
    -8891, -20),
    (-8516, -4388, -2885)), 1, 1, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0248 : BasePool := (.node gPool8p36_pool36_part_0246
    gPool8p36_pool36_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0249 : BasePool := (.node gPool8p36_pool36_part_0245
    gPool8p36_pool36_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0250 : BasePool := (.node gPool8p36_pool36_part_0242
    gPool8p36_pool36_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0251 : BasePool := (.node gPool8p36_pool36_part_0235
    gPool8p36_pool36_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0252 : BasePool := (.node gPool8p36_pool36_part_0220
    gPool8p36_pool36_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0253 : BasePool := (.node gPool8p36_pool36_part_0189
    gPool8p36_pool36_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0254 : BasePool := (.node gPool8p36_pool36_part_0126
    gPool8p36_pool36_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0255 : BasePool := (.leaf ⟨((6101, -7480, -2632), (7832,
    5165, 3476), (-1240, -4180, 9005)), 1, 2, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0256 : BasePool := (.leaf ⟨((-3115, 7880, -5320), (-1624,
    5075, 8468), (9368, 3500, -301)), 1, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0257 : BasePool := (.node gPool8p36_pool36_part_0255
    gPool8p36_pool36_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0258 : BasePool := (.leaf ⟨((-563, -4880, 8716), (-2320,
    8555, 4640), (-9716, -1760, -1613)), 1, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0259 : BasePool := (.leaf ⟨((-1069, 9800, -1708), (392,
    -1675, -9856), (-9940, -1120, -205)), 1, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0260 : BasePool := (.node gPool8p36_pool36_part_0258
    gPool8p36_pool36_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0261 : BasePool := (.node gPool8p36_pool36_part_0257
    gPool8p36_pool36_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0262 : BasePool := (.leaf ⟨((6355, 7480, -1940), (4904,
    -5845, -6472), (-5972, 3160, -7379)), 1, 3, 13,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0263 : BasePool := (.leaf ⟨((-8645, -4940, -980), (-4732,
    7301, 4940), (-1724, 4732, -8645)), 1, 4, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0264 : BasePool := (.node gPool8p36_pool36_part_0262
    gPool8p36_pool36_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0265 : BasePool := (.leaf ⟨((1939, 9448, -2660), (7880,
    -3115, -5320), (-5852, -1064, -8045)), 1, 4, 16,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0266 : BasePool := (.leaf ⟨((-755, 8800, -4700), (9920,
    1163, 584), (1060, -4616, -8813)), 1, 5, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0267 : BasePool := (.node gPool8p36_pool36_part_0265
    gPool8p36_pool36_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0268 : BasePool := (.node gPool8p36_pool36_part_0264
    gPool8p36_pool36_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0269 : BasePool := (.node gPool8p36_pool36_part_0261
    gPool8p36_pool36_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0270 : BasePool := (.leaf ⟨((-2285, -9176, 3268), (8680,
    -395, 4960), (-4420, 3968, 8051)),
    1, 6, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0271 : BasePool := (.leaf ⟨((-3595, -7960, 4880), (9320,
    -3373, 1364), (560, 5036, 8627)), 1, 6,
    17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0272 : BasePool := (.node gPool8p36_pool36_part_0270
    gPool8p36_pool36_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0273 : BasePool := (.leaf ⟨((3629, -5228, 7720), (-1900,
    -8525, -4880), (9128, 304, -4085)), 4,
    1, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0274 : BasePool := (.leaf ⟨((5125, -7900, 3380), (-6548,
    -6139, -4420), (5564, 52, -8315)), 4, 1, 17,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0275 : BasePool := (.node gPool8p36_pool36_part_0273
    gPool8p36_pool36_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0276 : BasePool := (.node gPool8p36_pool36_part_0272
    gPool8p36_pool36_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0277 : BasePool := (.leaf ⟨((-3323, -4564, -8260),
    (-9436,
    1477, 2980), (-140, 8780,
    -4795)), 4, 1, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0278 : BasePool := (.leaf ⟨((3629, 7720, -5228), (9128,
    -4085, 304), (-1900, -4880,
    -8525)), 4, 2, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0279 : BasePool := (.node gPool8p36_pool36_part_0277
    gPool8p36_pool36_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0280 : BasePool := (.leaf ⟨((-3667, 6520, -6644), (3160,
    -5845, -7480), (-8756,
    -4840, 83)), 4, 3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0281 : BasePool := (.leaf ⟨((-8525, -4000, 3380), (-4448,
    8939, -640), (-2764, -2048,
    -9395)), 4, 4, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0282 : BasePool := (.node gPool8p36_pool36_part_0280
    gPool8p36_pool36_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0283 : BasePool := (.node gPool8p36_pool36_part_0279
    gPool8p36_pool36_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0284 : BasePool := (.node gPool8p36_pool36_part_0276
    gPool8p36_pool36_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0285 : BasePool := (.node gPool8p36_pool36_part_0269
    gPool8p36_pool36_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0286 : BasePool := (.leaf ⟨((3973, -8764, -2740), (-9164,
    -3973, -580), (-580, 2740, -9605)), 4, 4, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0287 : BasePool := (.leaf ⟨((4019, -8492, -3440), (4820,
    -1235, 8680), (-7792, -5144, 3595)), 4, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0288 : BasePool := (.node gPool8p36_pool36_part_0286
    gPool8p36_pool36_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0289 : BasePool := (.leaf ⟨((7795, -5872, 2204),
    (6160, 7829, -928), (-1180, 2080, 9715)), 4, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0290 : BasePool := (.leaf ⟨((4235, -392, -9056), (7880,
    -4781, 3892), (-4480, -8780, -1715)), 4, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0291 : BasePool := (.node gPool8p36_pool36_part_0289
    gPool8p36_pool36_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0292 : BasePool := (.node gPool8p36_pool36_part_0288
    gPool8p36_pool36_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0293 : BasePool := (.leaf ⟨((3595, 3440,
    -8680), (7120, -7027, 164), (-6040, -6236, -4973)), 4, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0294 : BasePool := (.leaf ⟨((5075, -812, 8584),
    (-7700, -4909, 4088), (3880, -8680, -3115)), 4, 5, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0295 : BasePool := (.node gPool8p36_pool36_part_0293
    gPool8p36_pool36_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0296 : BasePool := (.leaf ⟨((-595, -1256,
    -9908), (9880, -1525, -400), (-1460, -9808, 1331)), 4, 5, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0297 : BasePool := (.leaf ⟨((-1555, -8060,
    -5720), (-8060, -2317, 5456), (-5720, 5456, -6133)), 4, 6, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0298 : BasePool := (.node gPool8p36_pool36_part_0296
    gPool8p36_pool36_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0299 : BasePool := (.node gPool8p36_pool36_part_0295
    gPool8p36_pool36_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0300 : BasePool := (.node gPool8p36_pool36_part_0292
    gPool8p36_pool36_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0301 : BasePool := (.leaf ⟨((7015, -4462, -5566), (-2530,
    -8855, 3910), (-6670, -1334, -7337)), 4, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0302 : BasePool := (.leaf ⟨((4595, 8576, -2332), (-8480,
    3445, -4040), (-2660, 3832, 8851)), 1, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0303 : BasePool := (.node gPool8p36_pool36_part_0301
    gPool8p36_pool36_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0304 : BasePool := (.leaf ⟨((1165, 580, -9920), (-9820,
    1595, -1060), (1520, 9860, 755)), 1, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0305 : BasePool := (.leaf ⟨((-2555, 6860, -6820), (9460,
    3245, -280), (2020, -6520, -7315)), 4, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0306 : BasePool := (.node gPool8p36_pool36_part_0304
    gPool8p36_pool36_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0307 : BasePool := (.node gPool8p36_pool36_part_0303
    gPool8p36_pool36_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0308 : BasePool := (.leaf ⟨((-4455, -930, -8910), (7818,
    4455, -4374), (4374, -8910, -1257)), 0, 3,
    8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0309 : BasePool := (.leaf ⟨((-1065, -2034, -9738),
    (-8730,
    4887, -66), (4770, 8490, -2295)), 0, 6, 1,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0310 : BasePool := (.node gPool8p36_pool36_part_0308
    gPool8p36_pool36_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0311 : BasePool := (.leaf ⟨((811, -2552, 9640), (-8600,
    -5075, -620), (5048, -8236, -2605)), 1, 1,
    13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0312 : BasePool := (.leaf ⟨((595, -4760, -8780), (-8680,
    -4597, 1904), (-4940, 7504, -4403)), 1, 5, 18,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0313 : BasePool := (.node gPool8p36_pool36_part_0311
    gPool8p36_pool36_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0314 : BasePool := (.node gPool8p36_pool36_part_0310
    gPool8p36_pool36_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0315 : BasePool := (.node gPool8p36_pool36_part_0307
    gPool8p36_pool36_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0316 : BasePool := (.node gPool8p36_pool36_part_0300
    gPool8p36_pool36_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0317 : BasePool := (.node gPool8p36_pool36_part_0285
    gPool8p36_pool36_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0318 : BasePool := (.leaf ⟨((7675, -6404, -428), (6380,
    7685, -580),
    (700, 172, 9979)), 1, 6, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0319 : BasePool := (.leaf ⟨((6157, 2660, 7424), (-7580,
    4595, 4640), (-2176,
    -8480, 4843)), 4, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0320 : BasePool := (.node gPool8p36_pool36_part_0318
    gPool8p36_pool36_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0321 : BasePool := (.leaf ⟨((4205, -8120, 4060), (-1624,
    -5075, -8468),
    (8932, 2900, -3451)), 4, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0322 : BasePool := (.leaf ⟨((9605, 2740, 580), (2540,
    -9395,
    2320), (1180,
    -2080, -9715)), 4, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0323 : BasePool := (.node gPool8p36_pool36_part_0321
    gPool8p36_pool36_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0324 : BasePool := (.node gPool8p36_pool36_part_0320
    gPool8p36_pool36_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0325 : BasePool := (.leaf ⟨((-2313, -2334, -9450),
    (-8250,
    5625,
    630), (5166, 7938, -3225)), 0, 1, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0326 : BasePool := (.leaf ⟨((-7335, 4470, 5130), (-5358,
    855, -8406),
    (-4194, -8910, 1767)), 0, 3, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0327 : BasePool := (.node gPool8p36_pool36_part_0325
    gPool8p36_pool36_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0328 : BasePool := (.leaf ⟨((-2295, -9330, 2790), (-8490,
    3321,
    4122), (-4770, -1422, -8679)), 0, 6, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0329 : BasePool := (.leaf ⟨((5895, 5058, 6306), (-6570,
    7545, 90),
    (-4710, -4194, 7767)), 0, 6, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0330 : BasePool := (.node gPool8p36_pool36_part_0328
    gPool8p36_pool36_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0331 : BasePool := (.node gPool8p36_pool36_part_0327
    gPool8p36_pool36_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0332 : BasePool := (.node gPool8p36_pool36_part_0324
    gPool8p36_pool36_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0333 : BasePool := (.leaf ⟨((-7675, -700, 6380),
    (6028, 2629, 7540), (-2204, 9628, -1595)), 1, 1, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0334 : BasePool := (.leaf ⟨((-571, 2660, -9628), (-7372,
    6395, 2204), (6740, 7220, 1595)), 1, 2, 22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0335 : BasePool := (.node gPool8p36_pool36_part_0333
    gPool8p36_pool36_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0336 : BasePool := (.leaf ⟨((4165, -6020, 6820), (6508,
    -3269, -6860), (6356, 7292, 2555)), 1, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0337 : BasePool := (.leaf ⟨((-7405, 4040, -5380), (-6520,
    -6283, 4256), (-1660, 6656, 7283)), 1, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0338 : BasePool := (.node gPool8p36_pool36_part_0336
    gPool8p36_pool36_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0339 : BasePool := (.node gPool8p36_pool36_part_0335
    gPool8p36_pool36_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0340 : BasePool := (.leaf ⟨((1421, -6500,
    -7472), (-9628, -2675, 496), (-2320, 7120, -6635)), 4, 2, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0341 : BasePool := (.leaf ⟨((-5675, -5656,
    -5992), (8120, -5075, -2900), (-1400, -6508, 7469)), 4, 6, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0342 : BasePool := (.node gPool8p36_pool36_part_0340
    gPool8p36_pool36_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0343 : BasePool := (.leaf ⟨((-4025,
    -5750, 7130), (8050, 1495, 5750), (-4370, 8050, 4025)), 2, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0344 : BasePool := (.leaf ⟨((-4025, 5750,
    -7130), (-8050, 1495, 5750), (4370, 8050, 4025)), 3, 0, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0345 : BasePool := (.node gPool8p36_pool36_part_0343
    gPool8p36_pool36_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0346 : BasePool := (.node gPool8p36_pool36_part_0342
    gPool8p36_pool36_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0347 : BasePool := (.node gPool8p36_pool36_part_0339
    gPool8p36_pool36_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0348 : BasePool := (.node gPool8p36_pool36_part_0332
    gPool8p36_pool36_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0349 : BasePool := (.leaf ⟨((69, -4140, 9108), (9108,
    3795,
    1656), (-4140, 8280, 3795)), 0, 3, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0350 : BasePool := (.leaf ⟨((-1035, 5520, -8280), (-9936,
    -1035, 552), (-552, 8280, 5589)), 0, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0351 : BasePool := (.node gPool8p36_pool36_part_0349
    gPool8p36_pool36_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0352 : BasePool := (.leaf ⟨((725, -8120, -5800), (3016,
    -5365, 7888), (-9512, -2320, 2059)), 3, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0353 : BasePool := (.leaf ⟨((-3451, -8468, 4060), (-2900,
    5075, 8120), (-8932, 1624, -4205)), 4, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0354 : BasePool := (.node gPool8p36_pool36_part_0352
    gPool8p36_pool36_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0355 : BasePool := (.node gPool8p36_pool36_part_0351
    gPool8p36_pool36_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0356 : BasePool := (.leaf ⟨((-5075, -5800, 6380), (2552,
    6061, 7540), (-8236, 5452, -1595)), 4, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0357 : BasePool := (.leaf ⟨((493, 9976, -580), (-1624,
    -493,
    -9860), (-9860, 580, 1595)), 2, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0358 : BasePool := (.node gPool8p36_pool36_part_0356
    gPool8p36_pool36_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0359 : BasePool := (.leaf ⟨((7685, 6380, 580), (-5452,
    6989,
    -4640), (-3364, 3248, 8845)), 2, 1, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0360 : BasePool := (.leaf ⟨((725, 8120, 5800), (-3016,
    -5365, 7888), (9512, -2320, 2059)), 2, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0361 : BasePool := (.node gPool8p36_pool36_part_0359
    gPool8p36_pool36_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0362 : BasePool := (.node gPool8p36_pool36_part_0358
    gPool8p36_pool36_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0363 : BasePool := (.node gPool8p36_pool36_part_0355
    gPool8p36_pool36_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0364 : BasePool := (.leaf ⟨((5497, -2254, 8050), (-8050,
    -4025, 4370), (2254, -8878, -4025)), 3, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0365 : BasePool := (.leaf ⟨((4393, -6670, 6026), (5474,
    -3335, -7682), (7130, 6670, 2185)), 4, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0366 : BasePool := (.node gPool8p36_pool36_part_0364
    gPool8p36_pool36_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0367 : BasePool := (.leaf ⟨((8441, -2530, 4738), (2990,
    9545, -230), (-4462, 1610, 8809)), 2, 2, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0368 : BasePool := (.leaf ⟨((-713, 9430, 3266), (1334,
    3335,
    -9338), (-9890, -230, -1495)), 2, 2, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0369 : BasePool := (.node gPool8p36_pool36_part_0367
    gPool8p36_pool36_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0370 : BasePool := (.node gPool8p36_pool36_part_0366
    gPool8p36_pool36_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0371 : BasePool := (.leaf ⟨((-3335, -230, -9430), (9338,
    -1495, -3266), (-1334, -9890, 713)), 2, 2, 0,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0372 : BasePool := (.leaf ⟨((1495, 9890, -230), (-3266,
    713,
    9430), (9338, -1334, 3335)), 3, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0373 : BasePool := (.node gPool8p36_pool36_part_0371
    gPool8p36_pool36_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0374 : BasePool := (.leaf ⟨((-3335, -6670, 6670), (7406,
    -6233, -2530), (5842, 4094, 7015)), 3, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0375 : BasePool := (.leaf ⟨((2185, 2530, -9430), (9614,
    1127, 2530), (1702, -9614, -2185)), 2, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0376 : BasePool := (.node gPool8p36_pool36_part_0374
    gPool8p36_pool36_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0377 : BasePool := (.node gPool8p36_pool36_part_0373
    gPool8p36_pool36_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0378 : BasePool := (.node gPool8p36_pool36_part_0370
    gPool8p36_pool36_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0379 : BasePool := (.node gPool8p36_pool36_part_0363
    gPool8p36_pool36_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0380 : BasePool := (.node gPool8p36_pool36_part_0348
    gPool8p36_pool36_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0381 : BasePool := (.node gPool8p36_pool36_part_0317
    gPool8p36_pool36_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0382 : BasePool := (.leaf ⟨((-3335, 6670, -6670), (-7406,
    -6233,
    -2530), (-5842, 4094, 7015)), 2, 1, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0383 : BasePool := (.leaf ⟨((-3335, 1334, -9338), (9430,
    713, -3266),
    (230, -9890, -1495)), 3, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0384 : BasePool := (.node gPool8p36_pool36_part_0382
    gPool8p36_pool36_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0385 : BasePool := (.leaf ⟨((-1495, -7774, 6118), (2990,
    5543, 7774),
    (-9430, 2990, 1495)), 2, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0386 : BasePool := (.leaf ⟨((-1495, -9430, -2990), (5750,
    -3289, 7498),
    (-8050, -598, 5911)), 2, 5, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0387 : BasePool := (.node gPool8p36_pool36_part_0385
    gPool8p36_pool36_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0388 : BasePool := (.node gPool8p36_pool36_part_0384
    gPool8p36_pool36_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0389 : BasePool := (.leaf ⟨((5911, -8050, 598), (-2990,
    -1495, 9430), (-7498, -5750, -3289)), 3, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0390 : BasePool := (.leaf ⟨((8775, -3150, 3630), (2850,
    9495,
    1350), (-3870, -150, 9225)), 0, 0, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0391 : BasePool := (.node gPool8p36_pool36_part_0389
    gPool8p36_pool36_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0392 : BasePool := (.leaf ⟨((5145, -1890, 8370), (-8370,
    -3255, 4410), (1890, -9270, -3255)), 0, 0, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0393 : BasePool := (.leaf ⟨((-1495, 8050, 5750), (-2990,
    -5911, 7498), (9430, -598, 3289)), 3, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0394 : BasePool := (.node gPool8p36_pool36_part_0392
    gPool8p36_pool36_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0395 : BasePool := (.node gPool8p36_pool36_part_0391
    gPool8p36_pool36_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0396 : BasePool := (.node gPool8p36_pool36_part_0388
    gPool8p36_pool36_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0397 : BasePool := (.leaf ⟨((-3335,
    -9338, 1334), (-9430, 3335, -230), (-230, -1334, -9913)), 2, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0398 : BasePool := (.leaf ⟨((-3335, -9338,
    1334), (-230, 1495, 9890), (-9430, 3266, -713)), 2, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0399 : BasePool := (.node gPool8p36_pool36_part_0397
    gPool8p36_pool36_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0400 : BasePool := (.leaf ⟨((-1495, -8050,
    -5750), (2990, -5911, 7498), (-9430, -598, 3289)), 2, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0401 : BasePool := (.leaf ⟨((825, -8550, 5130),
    (-8550, -3255, -4050), (5130, -4050, -7575)), 0, 0, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0402 : BasePool := (.node gPool8p36_pool36_part_0400
    gPool8p36_pool36_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0403 : BasePool := (.node gPool8p36_pool36_part_0399
    gPool8p36_pool36_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0404 : BasePool := (.leaf ⟨((2295,
    2790, -9330), (-3930, -8505, -3510), (-8910, 4470, -855)), 0, 0, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0405 : BasePool := (.leaf ⟨((1305, 6090,
    -7830), (-5130, -6345, -5790), (-8490, 4770, 2295)), 0, 0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0406 : BasePool := (.node gPool8p36_pool36_part_0404
    gPool8p36_pool36_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0407 : BasePool := (.leaf ⟨((2295,
    -7830, 5790), (8490, -1305, -5130), (4770, 6090, 6345)), 0, 0, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0408 : BasePool := (.leaf ⟨((-1305, -5130,
    8490), (6090, 6345, 4770), (-7830, 5790, 2295)), 0, 0, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0409 : BasePool := (.node gPool8p36_pool36_part_0407
    gPool8p36_pool36_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0410 : BasePool := (.node gPool8p36_pool36_part_0406
    gPool8p36_pool36_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0411 : BasePool := (.node gPool8p36_pool36_part_0403
    gPool8p36_pool36_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0412 : BasePool := (.node gPool8p36_pool36_part_0396
    gPool8p36_pool36_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0413 : BasePool := (.leaf ⟨((1305, -2610, 9570), (9870,
    1305, -990), (-990, 9570, 2745)), 0, 0, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0414 : BasePool := (.leaf ⟨((1305, 2610, -9570), (-9870,
    1305, -990), (990, 9570, 2745)), 0, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0415 : BasePool := (.node gPool8p36_pool36_part_0413
    gPool8p36_pool36_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0416 : BasePool := (.leaf ⟨((855, -2790, 9570), (-1770,
    -9495, -2610), (9810, -1470, -1305)), 0, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0417 : BasePool := (.leaf ⟨((4455, -6090, -6570), (-8730,
    -1305, -4710), (2010, 7830, -5895)), 0, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0418 : BasePool := (.node gPool8p36_pool36_part_0416
    gPool8p36_pool36_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0419 : BasePool := (.node gPool8p36_pool36_part_0415
    gPool8p36_pool36_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0420 : BasePool := (.leaf ⟨((-7065, 6930, -1470), (1470,
    3465, 9270), (6930, 6330, -3465)), 0, 0,
    11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0421 : BasePool := (.leaf ⟨((-3255, -4050, 8550), (-4050,
    -7575, -5130), (8550, -5130, 825)), 0, 0, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0422 : BasePool := (.node gPool8p36_pool36_part_0420
    gPool8p36_pool36_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0423 : BasePool := (.leaf ⟨((1575, 8370, -5250), (9870,
    -1575, 450), (-450, -5250, -8505)), 0, 0,
    13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0424 : BasePool := (.leaf ⟨((-1305, -8490, 5130), (7830,
    2295, 5790), (-6090, 4770, 6345)), 0, 0, 15,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0425 : BasePool := (.node gPool8p36_pool36_part_0423
    gPool8p36_pool36_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0426 : BasePool := (.node gPool8p36_pool36_part_0422
    gPool8p36_pool36_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0427 : BasePool := (.node gPool8p36_pool36_part_0419
    gPool8p36_pool36_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0428 : BasePool := (.leaf ⟨((1065, 4770, -8730), (-7470,
    -5415, -3870), (-6570,
    6930, 2985)), 0, 0, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0429 : BasePool := (.leaf ⟨((5145, -8370, -1890), (-1890,
    -3255, 9270), (-8370,
    -4410, -3255)), 0, 0, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0430 : BasePool := (.node gPool8p36_pool36_part_0428
    gPool8p36_pool36_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0431 : BasePool := (.leaf ⟨((2295, -2790, 9330), (3930,
    -8505, -3510),
    (8910, 4470, -855)), 0, 0, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0432 : BasePool := (.leaf ⟨((-3255, 8370, 4410), (1890,
    5145, -8370), (-9270,
    -1890, -3255)), 0, 0, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0433 : BasePool := (.node gPool8p36_pool36_part_0431
    gPool8p36_pool36_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0434 : BasePool := (.node gPool8p36_pool36_part_0430
    gPool8p36_pool36_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0435 : BasePool := (.leaf ⟨((-5625, 8250, -630), (4950,
    2745,
    -8250), (-6630, -4950, -5625)), 0, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0436 : BasePool := (.leaf ⟨((-3255, 4050, -8550), (4050,
    -7575,
    -5130), (-8550, -5130, 825)), 0, 0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0437 : BasePool := (.node gPool8p36_pool36_part_0435
    gPool8p36_pool36_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0438 : BasePool := (.leaf ⟨((-9495, 2610, -1770), (1470,
    -1305, -9810), (-2790, -9570, 855)), 0, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0439 : BasePool := (.leaf ⟨((-1305, 1470, -9810), (2610,
    -9495, -1770), (-9570, -2790, 855)), 0, 0, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0440 : BasePool := (.node gPool8p36_pool36_part_0438
    gPool8p36_pool36_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0441 : BasePool := (.node gPool8p36_pool36_part_0437
    gPool8p36_pool36_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0442 : BasePool := (.node gPool8p36_pool36_part_0434
    gPool8p36_pool36_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0443 : BasePool := (.node gPool8p36_pool36_part_0427
    gPool8p36_pool36_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0444 : BasePool := (.node gPool8p36_pool36_part_0412
    gPool8p36_pool36_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0445 : BasePool := (.leaf ⟨((2295, 7830, -5790), (-8490,
    -1305, -5130), (-4770, 6090, 6345)), 0, 0, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0446 : BasePool := (.leaf ⟨((1305, -990, 9870), (9570,
    2745,
    -990), (-2610, 9570, 1305)), 0, 0, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0447 : BasePool := (.node gPool8p36_pool36_part_0445
    gPool8p36_pool36_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0448 : BasePool := (.leaf ⟨((-5555, -6740, 4880), (7540,
    -1595, 6380), (-3520, 7220, 5965)), 2, 0, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0449 : BasePool := (.leaf ⟨((2995, 9460, 1280), (9260,
    -3205, 2020), (2320, 580, -9715)), 2, 0, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0450 : BasePool := (.node gPool8p36_pool36_part_0448
    gPool8p36_pool36_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0451 : BasePool := (.node gPool8p36_pool36_part_0447
    gPool8p36_pool36_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0452 : BasePool := (.leaf ⟨((1805, -9820, 640), (-9220,
    -1915, -3380), (3440, 20, -9395)), 2, 0, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0453 : BasePool := (.leaf ⟨((-2125, 8000, 5620), (-7120,
    2675, -6500), (-6700, -5380, 5125)), 2, 0, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0454 : BasePool := (.node gPool8p36_pool36_part_0452
    gPool8p36_pool36_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0455 : BasePool := (.leaf ⟨((-6355, 7720, -340), (-7480,
    -6035, 2780), (1940, 2020, 9605)), 3, 0, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0456 : BasePool := (.leaf ⟨((7405, -1660, 6520), (6460,
    -955, -7580), (1880, 9820, 365)), 3, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0457 : BasePool := (.node gPool8p36_pool36_part_0455
    gPool8p36_pool36_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0458 : BasePool := (.node gPool8p36_pool36_part_0454
    gPool8p36_pool36_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0459 : BasePool := (.node gPool8p36_pool36_part_0451
    gPool8p36_pool36_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0460 : BasePool := (.leaf ⟨((2605, 6740, -6920), (-8660,
    4805, 1420), (4280, 5620, 7085)), 3, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0461 : BasePool := (.leaf ⟨((5645, 6940, -4480), (-8260,
    4795, -2980), (80, 5380, 8435)), 3, 0, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0462 : BasePool := (.node gPool8p36_pool36_part_0460
    gPool8p36_pool36_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0463 : BasePool := (.leaf ⟨((2605, -9640, -620), (-3560,
    -1555, 9220), (-8980, -2180, -3835)), 3, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0464 : BasePool := (.leaf ⟨((-595, -8780, 4760), (-3980,
    -4165, -8180), (9160, -2380, -3245)), 3, 0, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0465 : BasePool := (.node gPool8p36_pool36_part_0463
    gPool8p36_pool36_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0466 : BasePool := (.node gPool8p36_pool36_part_0462
    gPool8p36_pool36_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0467 : BasePool := (.leaf ⟨((1595, 6740, -7220), (7540,
    -5555, -3520), (-6380, -4880, -5965)), 2,
    0, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0468 : BasePool := (.leaf ⟨((-3245, -7400, 5900), (-9400,
    3245, -1100), (-1100, -5900, -8005)), 2, 0,
    7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0469 : BasePool := (.node gPool8p36_pool36_part_0467
    gPool8p36_pool36_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0470 : BasePool := (.leaf ⟨((9395, -2080, 2740), (-2320,
    -9715, 580), (2540, -1180, -9605)), 2, 0,
    7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0471 : BasePool := (.leaf ⟨((-5755, 8180, -260), (1420,
    685,
    -9880), (-8060, -5720, -1555)), 2, 0, 17,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0472 : BasePool := (.node gPool8p36_pool36_part_0470
    gPool8p36_pool36_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0473 : BasePool := (.node gPool8p36_pool36_part_0469
    gPool8p36_pool36_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0474 : BasePool := (.node gPool8p36_pool36_part_0466
    gPool8p36_pool36_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0475 : BasePool := (.node gPool8p36_pool36_part_0459
    gPool8p36_pool36_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0476 : BasePool := (.leaf ⟨((-5995, -6640, 4480), (-6160,
    245, -7880),
    (5120, -7480, -4235)), 2, 0, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0477 : BasePool := (.leaf ⟨((-4795, -7340, 4820), (140,
    -5555, -8320),
    (8780, -3920, 2765)), 3, 0, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0478 : BasePool := (.node gPool8p36_pool36_part_0476
    gPool8p36_pool36_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0479 : BasePool := (.leaf ⟨((-955, -6860, 7220), (-9940,
    205, -1120),
    (620, -7280, -6835)), 3, 0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0480 : BasePool := (.leaf ⟨((-5555, -8320, -140), (-3920,
    2765, -8780),
    (7340, -4820, -4795)), 3, 0, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0481 : BasePool := (.node gPool8p36_pool36_part_0479
    gPool8p36_pool36_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0482 : BasePool := (.node gPool8p36_pool36_part_0478
    gPool8p36_pool36_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0483 : BasePool := (.leaf ⟨((3245, -6860, -6520), (9460,
    2555, 2020), (280, -6820, 7315)), 3, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0484 : BasePool := (.leaf ⟨((-4165, 1180, -9020), (-6020,
    -7795,
    1760), (-6820, 6160, 3955)), 4, 0, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0485 : BasePool := (.node gPool8p36_pool36_part_0483
    gPool8p36_pool36_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0486 : BasePool := (.leaf ⟨((1715, -2320, 9580), (4480,
    8845,
    1340), (-8780, 4060, 2555)), 2, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0487 : BasePool := (.leaf ⟨((-6835, 7280, -620), (1120,
    205,
    -9940),
    (-7220, -6860, -955)), 2, 0, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0488 : BasePool := (.node gPool8p36_pool36_part_0486
    gPool8p36_pool36_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0489 : BasePool := (.node gPool8p36_pool36_part_0485
    gPool8p36_pool36_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0490 : BasePool := (.node gPool8p36_pool36_part_0482
    gPool8p36_pool36_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0491 : BasePool := (.leaf ⟨((-4795, 8780, -140),
    (4820, 2765, 8320), (7340, 3920, -5555)), 2, 0, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0492 : BasePool := (.leaf ⟨((-7795, 1760, -6020), (6160,
    3955, -6820), (1180, -9020, -4165)), 2, 0, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0493 : BasePool := (.node gPool8p36_pool36_part_0491
    gPool8p36_pool36_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0494 : BasePool := (.leaf ⟨((-5555, 6740, -4880),
    (-7540, -1595, 6380), (3520, 7220, 5965)), 3, 0, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0495 : BasePool := (.leaf ⟨((6005, 6520, -4640), (6280,
    -7435, -2320), (-4960, -1520, -8555)), 4, 0, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0496 : BasePool := (.node gPool8p36_pool36_part_0494
    gPool8p36_pool36_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0497 : BasePool := (.node gPool8p36_pool36_part_0493
    gPool8p36_pool36_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0498 : BasePool := (.leaf ⟨((-8555, 4640,
    -2320), (4960, 6005, -6280), (-1520, -6520, -7435)), 4, 0, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0499 : BasePool := (.leaf ⟨((-245, 4280,
    -9040), (-8120, -5365, -2320), (-5840, 7280, 3605)), 4, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0500 : BasePool := (.node gPool8p36_pool36_part_0498
    gPool8p36_pool36_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0501 : BasePool := (.leaf ⟨((4165,
    -2380, 8780), (-8180, 3245, 4760), (-3980, -9160, -595)), 4, 0, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0502 : BasePool := (.leaf ⟨((3205, -2020,
    9260), (580, -9715, -2320), (9460, 1280, -2995)), 4, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0503 : BasePool := (.node gPool8p36_pool36_part_0501
    gPool8p36_pool36_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0504 : BasePool := (.node gPool8p36_pool36_part_0500
    gPool8p36_pool36_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0505 : BasePool := (.node gPool8p36_pool36_part_0497
    gPool8p36_pool36_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0506 : BasePool := (.node gPool8p36_pool36_part_0490
    gPool8p36_pool36_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0507 : BasePool := (.node gPool8p36_pool36_part_0475
    gPool8p36_pool36_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0508 : BasePool := (.node gPool8p36_pool36_part_0444
    gPool8p36_pool36_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0509 : BasePool := (.node gPool8p36_pool36_part_0381
    gPool8p36_pool36_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p36_pool36_part_0510 : BasePool := (.node gPool8p36_pool36_part_0254
    gPool8p36_pool36_part_0509)

/-- Generated certificate root. -/
noncomputable def pool36 : BasePool := gPool8p36_pool36_part_0510

theorem pool36_ok : poolValid 23 29 dirs23 dirs29 pool36 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
