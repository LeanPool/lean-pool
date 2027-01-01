/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p9 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool9` for the quad geo pool2p9 case. -/
noncomputable abbrev gPool2p9_pool9Part0000 : BasePool := (.leaf ⟨((4415, -2740, -2720), (-1004,
    3175, -4828), (3728, 4100, 1921)), 2, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0001 : BasePool := (.leaf ⟨((-4993, -3040, -476), (2800,
    -4865,
    1700), (-1276, 1220, 5593)), 2, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0002 : BasePool := (.node gPool2p9_pool9Part0000
    gPool2p9_pool9Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0003 : BasePool := (.leaf ⟨((-4769, 3160, 1292), (1592, 95,
    5644), (3020, 4940, -935)), 2, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0004 : BasePool := (.leaf ⟨((-5815, -760, -80), (-136, 425,
    5848),
    (-752, 5800, -439)), 2, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0005 : BasePool := (.node gPool2p9_pool9Part0003
    gPool2p9_pool9Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0006 : BasePool := (.node gPool2p9_pool9Part0002
    gPool2p9_pool9Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0007 : BasePool := (.leaf ⟨((-2201, -2420, 4868), (5332,
    -1985,
    1424), (1060, 4960, 2945)), 2, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0008 : BasePool := (.leaf ⟨((-3647, -4340, -1504), (-940,
    2585, -5180),
    (4496, -2980, -2303)), 2, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0009 : BasePool := (.node gPool2p9_pool9Part0007
    gPool2p9_pool9Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0010 : BasePool := (.leaf ⟨((-4279, -1480, -3728), (3272,
    1865,
    -4496), (2320, -5360, -535)), 2, 3, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0011 : BasePool := (.leaf ⟨((-3455, -3260, 3440), (1636,
    3175,
    4652), (-4448, 3700, -961)), 2, 3, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0012 : BasePool := (.node gPool2p9_pool9Part0010
    gPool2p9_pool9Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0013 : BasePool := (.node gPool2p9_pool9Part0009
    gPool2p9_pool9Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0014 : BasePool := (.node gPool2p9_pool9Part0006
    gPool2p9_pool9Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0015 : BasePool := (.leaf ⟨((2329, 4828,
    -2380), (4900, -2975, -1240), (-2228, -1496, -5215)), 2, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0016 : BasePool := (.leaf ⟨((3391, -788,
    -4720), (-3020, 4135, -2860), (3712, 4084, 1985)), 2, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0017 : BasePool := (.node gPool2p9_pool9Part0015
    gPool2p9_pool9Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0018 : BasePool := (.leaf ⟨((-5017,
    2156, 2140), (-2956, -4417, -2480), (700, -3200, 4865)), 2, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0019 : BasePool := (.leaf ⟨((1943, 1376,
    -5360), (5024, 1943, 2320), (2320, -5360, -535)), 2, 4, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0020 : BasePool := (.node gPool2p9_pool9Part0018
    gPool2p9_pool9Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0021 : BasePool := (.node gPool2p9_pool9Part0017
    gPool2p9_pool9Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0022 : BasePool := (.leaf ⟨((-3041, 388, 5000), (-4100,
    3175,
    -2740), (-2888, -4916, -1375)), 2, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0023 : BasePool := (.leaf ⟨((-3545, -3140, -3460), (-3932,
    4351, 80), (2524, 2368, -4735)), 2, 4, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0024 : BasePool := (.node gPool2p9_pool9Part0022
    gPool2p9_pool9Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0025 : BasePool := (.leaf ⟨((1375, 5644, -808), (5260,
    -935,
    2420), (2200, -1292, -5281)), 2, 5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0026 : BasePool := (.leaf ⟨((-4225, -2992, -2756), (-1600,
    -2431, 5092), (-3740, 4420, 935)), 2, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0027 : BasePool := (.node gPool2p9_pool9Part0025
    gPool2p9_pool9Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0028 : BasePool := (.node gPool2p9_pool9Part0024
    gPool2p9_pool9Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0029 : BasePool := (.node gPool2p9_pool9Part0021
    gPool2p9_pool9Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0030 : BasePool := (.node gPool2p9_pool9Part0014
    gPool2p9_pool9Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0031 : BasePool := (.leaf ⟨((385, -5600, 1700), (-2000,
    -1727,
    -5236), (5500, -236, -2023)),
    2, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0032 : BasePool := (.leaf ⟨((-4735, 2816, -2012), (3440,
    3455,
    -3260), (-380, -3812, -4441)), 2, 5,
    5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0033 : BasePool := (.node gPool2p9_pool9Part0031
    gPool2p9_pool9Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0034 : BasePool := (.leaf ⟨((5375, -2212, 784), (700, -359,
    -5812), (2240, 5420, -65)), 2, 5, 7,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0035 : BasePool := (.leaf ⟨((-2615, -1160, 5120), (-5000,
    -1193, -2824), (1600, -5624, -457)), 2, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0036 : BasePool := (.node gPool2p9_pool9Part0034
    gPool2p9_pool9Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0037 : BasePool := (.node gPool2p9_pool9Part0033
    gPool2p9_pool9Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0038 : BasePool := (.leaf ⟨((2585, -364, -5252), (-4940,
    1855,
    -2560), (1820, 5552, 511)), 2, 5, 9,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0039 : BasePool := (.leaf ⟨((-3145, -4624, 1768), (-3440,
    535,
    -4720), (3560, -3568, -2999)), 2, 5, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0040 : BasePool := (.node gPool2p9_pool9Part0038
    gPool2p9_pool9Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0041 : BasePool := (.leaf ⟨((3415, 3976, -2632), (-3640,
    4265,
    1720), (3080, 632, 4951)), 2, 5, 12,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0042 : BasePool := (.leaf ⟨((-4415, -80, 3860), (-2720,
    -4097,
    -3196), (2740, -4196, 3047)), 2, 5, 12,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0043 : BasePool := (.node gPool2p9_pool9Part0041
    gPool2p9_pool9Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0044 : BasePool := (.node gPool2p9_pool9Part0040
    gPool2p9_pool9Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0045 : BasePool := (.node gPool2p9_pool9Part0037
    gPool2p9_pool9Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0046 : BasePool := (.leaf ⟨((-4225, -3952, 964), (4000,
    -4289,
    -52), (740, 620,
    5785)), 2, 5, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0047 : BasePool := (.leaf ⟨((3895, 4384, -88), (3040,
    -2615,
    4280), (3160, -2888, -4009)),
    2, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0048 : BasePool := (.node gPool2p9_pool9Part0046
    gPool2p9_pool9Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0049 : BasePool := (.leaf ⟨((2215, 4540, -2980), (-5380,
    2273,
    -536), (740, 2936, 5023)),
    2, 5, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0050 : BasePool := (.leaf ⟨((3815, 3740, -2420), (-1540,
    4097,
    3904), (4180, -1904, 3647)), 2, 6,
    3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0051 : BasePool := (.node gPool2p9_pool9Part0049
    gPool2p9_pool9Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0052 : BasePool := (.node gPool2p9_pool9Part0048
    gPool2p9_pool9Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0053 : BasePool := (.leaf ⟨((5215, 2632, 524), (-1720,
    2399,
    5068), (2060, -4660, 2905)),
    2, 6, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0054 : BasePool := (.leaf ⟨((2665, 4720, 2240), (-4720,
    1097,
    3304), (2240, -3304, 4297)), 2, 6, 9,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0055 : BasePool := (.node gPool2p9_pool9Part0053
    gPool2p9_pool9Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0056 : BasePool := (.leaf ⟨((535, -4496, 3728), (-5360,
    -1865,
    -1480), (2320, -3272, -4279)), 2, 6,
    14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0057 : BasePool := (.leaf ⟨((3295, 2104, -4372), (4840,
    -1055,
    3140), (340, -5372, -2329)), 2, 6, 15,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0058 : BasePool := (.node gPool2p9_pool9Part0056
    gPool2p9_pool9Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0059 : BasePool := (.node gPool2p9_pool9Part0055
    gPool2p9_pool9Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0060 : BasePool := (.node gPool2p9_pool9Part0052
    gPool2p9_pool9Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0061 : BasePool := (.node gPool2p9_pool9Part0045
    gPool2p9_pool9Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0062 : BasePool := (.node gPool2p9_pool9Part0030
    gPool2p9_pool9Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0063 : BasePool := (.leaf ⟨((-5281, 2200, 1292), (-808,
    1375,
    -5644),
    (-2420, -5260, -935)), 3, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0064 : BasePool := (.leaf ⟨((-1313, -40, 5716), (-5240,
    -2335,
    -1220), (2284,
    -5380, 487)), 3, 2, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0065 : BasePool := (.node gPool2p9_pool9Part0063
    gPool2p9_pool9Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0066 : BasePool := (.leaf ⟨((-5593, -1700, 476), (380, 385,
    5840), (-1724,
    5600, -257)), 3, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0067 : BasePool := (.leaf ⟨((5407, -1480, -1724), (-1880,
    -415, -5540), (1276, 5660,
    -857)), 3, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0068 : BasePool := (.node gPool2p9_pool9Part0066
    gPool2p9_pool9Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0069 : BasePool := (.node gPool2p9_pool9Part0065
    gPool2p9_pool9Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0070 : BasePool := (.leaf ⟨((-2215, 340, 5420), (-2636,
    -5185,
    -752),
    (4748, -2720, 2111)), 3, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0071 : BasePool := (.leaf ⟨((-4183, -1160, 3944), (1160,
    5065,
    2720), (-3944,
    2720, -3383)), 3, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0072 : BasePool := (.node gPool2p9_pool9Part0070
    gPool2p9_pool9Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0073 : BasePool := (.leaf ⟨((-2849, 980, 5032), (1132,
    5735,
    -476), (-5000,
    740, -2975)), 3, 3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0074 : BasePool := (.leaf ⟨((4505, -3740, -340), (-1276,
    -1025, -5632), (3532, 4400,
    -1601)), 3, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0075 : BasePool := (.node gPool2p9_pool9Part0073
    gPool2p9_pool9Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0076 : BasePool := (.node gPool2p9_pool9Part0072
    gPool2p9_pool9Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0077 : BasePool := (.node gPool2p9_pool9Part0069
    gPool2p9_pool9Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0078 : BasePool := (.leaf ⟨((-5215, -140, -2680), (436,
    5735,
    -1148), (2648, -1220, -5089)), 3, 3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0079 : BasePool := (.leaf ⟨((-3553, 760, 4604), (3400,
    4385,
    1900),
    (-3196, 3820, -3097)), 3, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0080 : BasePool := (.node gPool2p9_pool9Part0078
    gPool2p9_pool9Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0081 : BasePool := (.leaf ⟨((-2377, 136, 5360), (-3064,
    4777,
    -1480), (-4400, -3400, -1865)), 3, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0082 : BasePool := (.leaf ⟨((1831, 1292, -5420), (940,
    -5695,
    -1040), (-5492, -544, -1985)), 3, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0083 : BasePool := (.node gPool2p9_pool9Part0081
    gPool2p9_pool9Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0084 : BasePool := (.node gPool2p9_pool9Part0080
    gPool2p9_pool9Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0085 : BasePool := (.leaf ⟨((4007, 2524, -3460),
    (3076, -4993, -80), (-2980, -1760, -4735)), 3, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0086 : BasePool := (.leaf ⟨((961, 4652, -3440), (3700,
    -3175, -3260), (-4448, -1636, -3455)), 3, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0087 : BasePool := (.node gPool2p9_pool9Part0085
    gPool2p9_pool9Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0088 : BasePool := (.leaf ⟨((1831, 5492, 940),
    (-5420, 1985, -1040), (-1292, -544, 5695)), 3, 4, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0089 : BasePool := (.leaf ⟨((4825, -700, -3260),
    (3332, 799, 4760), (-124, -5768, 1055)), 3, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0090 : BasePool := (.node gPool2p9_pool9Part0088
    gPool2p9_pool9Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0091 : BasePool := (.node gPool2p9_pool9Part0087
    gPool2p9_pool9Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0092 : BasePool := (.node gPool2p9_pool9Part0084
    gPool2p9_pool9Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0093 : BasePool := (.node gPool2p9_pool9Part0077
    gPool2p9_pool9Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0094 : BasePool := (.leaf ⟨((-2585, -220, 5260), (-4708,
    2719,
    -2200), (-2356, -5192, -1375)), 3, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0095 : BasePool := (.leaf ⟨((5185, -2380, 1360), (-2732,
    -4249, 2980), (-224, -3268, -4865)), 3, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0096 : BasePool := (.node gPool2p9_pool9Part0094
    gPool2p9_pool9Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0097 : BasePool := (.leaf ⟨((935, 4828, -3196), (1220,
    -3329,
    -4672), (-5660, 80, -1535)), 3, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0098 : BasePool := (.leaf ⟨((-5735, 1220, -140), (740,
    3967,
    4256), (980, 4144, -4033)), 3, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0099 : BasePool := (.node gPool2p9_pool9Part0097
    gPool2p9_pool9Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0100 : BasePool := (.node gPool2p9_pool9Part0096
    gPool2p9_pool9Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0101 : BasePool := (.leaf ⟨((-385, 64, 5852), (5840, 385,
    380), (-380, 5852, -89)), 3, 5, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0102 : BasePool := (.leaf ⟨((-3815, -1540, 4180), (-3740,
    4097, -1904), (-2420, -3904, -3647)), 3, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0103 : BasePool := (.node gPool2p9_pool9Part0101
    gPool2p9_pool9Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0104 : BasePool := (.leaf ⟨((-1055, -1852, 5464), (4540,
    3161,
    1948), (-3560, 4580, 865)), 3, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0105 : BasePool := (.leaf ⟨((-2975, -5032, -476), (-3400,
    2401, -4132), (3740, -1820, -4135)), 3, 5, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0106 : BasePool := (.node gPool2p9_pool9Part0104
    gPool2p9_pool9Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0107 : BasePool := (.node gPool2p9_pool9Part0103
    gPool2p9_pool9Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0108 : BasePool := (.node gPool2p9_pool9Part0100
    gPool2p9_pool9Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0109 : BasePool := (.leaf ⟨((-535, 1360, -5680), (5680,
    -1207,
    -824), (-1360, -5576, -1207)), 3, 6,
    2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0110 : BasePool := (.leaf ⟨((-4825, -3332, -124), (-700,
    799,
    5768), (-3260, 4760, -1055)), 3, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0111 : BasePool := (.node gPool2p9_pool9Part0109
    gPool2p9_pool9Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0112 : BasePool := (.leaf ⟨((1855, 5552, 364), (-2560, 511,
    5252), (4940, -1820, 2585)), 3, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0113 : BasePool := (.leaf ⟨((2215, 5108, -1844), (-3820,
    2881,
    3392), (3860, -80, 4415)), 3, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0114 : BasePool := (.node gPool2p9_pool9Part0112
    gPool2p9_pool9Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0115 : BasePool := (.node gPool2p9_pool9Part0111
    gPool2p9_pool9Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0116 : BasePool := (.leaf ⟨((-1865, -2032, 5176), (80,
    5449,
    2168), (-5560, 760, -1705)), 3, 6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0117 : BasePool := (.leaf ⟨((-5215, -2420, 1160), (140,
    -2777,
    -5164), (2680, -4564, 2527)), 3, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0118 : BasePool := (.node gPool2p9_pool9Part0116
    gPool2p9_pool9Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0119 : BasePool := (.leaf ⟨((1975, 4760, -2800), (5096,
    -425,
    2872), (2128, -3400, -4279)), 4, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0120 : BasePool := (.leaf ⟨((5569, -340, 1808), (908,
    -4505,
    -3644), (1600, 3740, -4225)), 4, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0121 : BasePool := (.node gPool2p9_pool9Part0119
    gPool2p9_pool9Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0122 : BasePool := (.node gPool2p9_pool9Part0118
    gPool2p9_pool9Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0123 : BasePool := (.node gPool2p9_pool9Part0115
    gPool2p9_pool9Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0124 : BasePool := (.node gPool2p9_pool9Part0108
    gPool2p9_pool9Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0125 : BasePool := (.node gPool2p9_pool9Part0093
    gPool2p9_pool9Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0126 : BasePool := (.node gPool2p9_pool9Part0062
    gPool2p9_pool9Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0127 : BasePool := (.leaf ⟨((-2377, -5360, 136), (-4400,
    1865,
    -3400),
    (3064, -1480, -4777)), 4, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0128 : BasePool := (.leaf ⟨((5785, 740, 620), (964, -4225,
    -3952), (-52,
    4000, -4289)), 4, 3, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0129 : BasePool := (.node gPool2p9_pool9Part0127
    gPool2p9_pool9Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0130 : BasePool := (.leaf ⟨((-4417, -2480, 2956), (3200,
    -4865, 700), (2156,
    2140, 5017)), 4, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0131 : BasePool := (.leaf ⟨((-5209, -1820, -1988), (2212,
    -415, -5416), (1540, -5560,
    1055)), 4, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0132 : BasePool := (.node gPool2p9_pool9Part0130
    gPool2p9_pool9Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0133 : BasePool := (.node gPool2p9_pool9Part0129
    gPool2p9_pool9Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0134 : BasePool := (.leaf ⟨((-4961, 3080, 548), (952, 2465,
    -5236), (-2980,
    -4340, -2585)), 4, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0135 : BasePool := (.leaf ⟨((3169, -1180, -4792), (-4708,
    985,
    -3356), (1480, 5660,
    -415)), 4, 3, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0136 : BasePool := (.node gPool2p9_pool9Part0134
    gPool2p9_pool9Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0137 : BasePool := (.leaf ⟨((-4993, -476, 3040), (1276,
    -5593,
    1220), (2800, 1700,
    4865)), 4, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0138 : BasePool := (.leaf ⟨((3937, -4216, -1060), (-4184,
    -4063, 620), (-1180, 340, -5735)),
    4, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0139 : BasePool := (.node gPool2p9_pool9Part0137
    gPool2p9_pool9Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0140 : BasePool := (.node gPool2p9_pool9Part0136
    gPool2p9_pool9Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0141 : BasePool := (.node gPool2p9_pool9Part0133
    gPool2p9_pool9Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0142 : BasePool := (.leaf ⟨((-3481, -1292, 4540), (340,
    -5695,
    -1360),
    (4708, -544, 3455)), 4, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0143 : BasePool := (.leaf ⟨((-2729, 2072, 4760), (4760,
    3145,
    1360), (-2072,
    4496, -3145)), 4, 4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0144 : BasePool := (.node gPool2p9_pool9Part0142
    gPool2p9_pool9Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0145 : BasePool := (.leaf ⟨((-3553, -1496, 4420), (4504,
    353,
    3740), (-1220,
    5660, 935)), 4, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0146 : BasePool := (.leaf ⟨((1631, 3592, -4340), (-3400,
    -2975, -3740), (-4492, 3556,
    1255)), 4, 4, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0147 : BasePool := (.node gPool2p9_pool9Part0145
    gPool2p9_pool9Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0148 : BasePool := (.node gPool2p9_pool9Part0144
    gPool2p9_pool9Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0149 : BasePool := (.leaf ⟨((-4169, 3992, 1040), (-2840,
    -1705, -4840),
    (-2992, -3944, 3145)), 4, 4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0150 : BasePool := (.leaf ⟨((5015, -2720, 1360), (-928,
    1129,
    5680), (-2896,
    -5072, 535)), 4, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0151 : BasePool := (.node gPool2p9_pool9Part0149
    gPool2p9_pool9Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0152 : BasePool := (.leaf ⟨((95, -3560, 4660), (-5848, 289,
    340), (-436,
    -4652, -3545)), 4, 4, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0153 : BasePool := (.leaf ⟨((415, 4580, -3640), (-4828,
    2329,
    2380), (3304, 2828,
    3935)), 4, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0154 : BasePool := (.node gPool2p9_pool9Part0152
    gPool2p9_pool9Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0155 : BasePool := (.node gPool2p9_pool9Part0151
    gPool2p9_pool9Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0156 : BasePool := (.node gPool2p9_pool9Part0148
    gPool2p9_pool9Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0157 : BasePool := (.node gPool2p9_pool9Part0141
    gPool2p9_pool9Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0158 : BasePool := (.leaf ⟨((3415, 3080, -3640), (-2632,
    4951, 1720), (3976, 632, 4265)), 4, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0159 : BasePool := (.leaf ⟨((-3913, -4016, 1720), (2416,
    -3913,
    -3640), (3640, -1720, 4265)), 4, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0160 : BasePool := (.node gPool2p9_pool9Part0158
    gPool2p9_pool9Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0161 : BasePool := (.leaf ⟨((4097, 2404, -3440), (-3196,
    4903, -380), (2720, 2140, 4735)), 4, 4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0162 : BasePool := (.leaf ⟨((3145, 3440, 3560), (2992,
    -4681,
    1880), (3944, 808, -4265)), 4, 4, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0163 : BasePool := (.node gPool2p9_pool9Part0161
    gPool2p9_pool9Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0164 : BasePool := (.node gPool2p9_pool9Part0160
    gPool2p9_pool9Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0165 : BasePool := (.leaf ⟨((-2975, -4900, -1240),
    (-4828, 2329, 2380), (-1496, 2228, -5215)), 4, 4, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0166 : BasePool := (.leaf ⟨((-5785, -884, 388), (-940,
    5695, -1040), (-220, -1088, -5759)), 4, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0167 : BasePool := (.node gPool2p9_pool9Part0165
    gPool2p9_pool9Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0168 : BasePool := (.leaf ⟨((4895, 472, 3196), (-760,
    -5471, 1972), (3140, -2060, -4505)), 4, 5, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0169 : BasePool := (.leaf ⟨((3785, 4312, 1216), (-3880,
    2359,
    3712), (2240, -3200, 4375)), 4, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0170 : BasePool := (.node gPool2p9_pool9Part0168
    gPool2p9_pool9Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0171 : BasePool := (.node gPool2p9_pool9Part0167
    gPool2p9_pool9Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0172 : BasePool := (.node gPool2p9_pool9Part0164
    gPool2p9_pool9Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0173 : BasePool := (.leaf ⟨((-2135, -2200,
    5000), (1240, 5033, 2744), (-5320, 2056, -1367)), 4, 5, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0174 : BasePool := (.leaf ⟨((5735, 844, 892),
    (-340, 5185, -2720), (-1180, 2608, 5119)), 4, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0175 : BasePool := (.node gPool2p9_pool9Part0173
    gPool2p9_pool9Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0176 : BasePool := (.leaf ⟨((2465, 2380, -4760),
    (4340, 2137, 3316), (3080, -4916, -863)), 4, 5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0177 : BasePool := (.leaf ⟨((-5185, 1360, 2380), (-2560,
    -4223, -3164), (980, -3836, 4327)), 4, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0178 : BasePool := (.node gPool2p9_pool9Part0176
    gPool2p9_pool9Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0179 : BasePool := (.node gPool2p9_pool9Part0175
    gPool2p9_pool9Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0180 : BasePool := (.leaf ⟨((-3425, -2776,
    -3868), (-760, -4385, 3820), (-4700, 2732, 2201)), 4, 5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0181 : BasePool := (.leaf ⟨((3785, -4352,
    -1064), (-4480, -3689, -848), (-40, 1360, -5705)), 4, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0182 : BasePool := (.node gPool2p9_pool9Part0180
    gPool2p9_pool9Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0183 : BasePool := (.leaf ⟨((5735, 340,
    1180), (-620, -4063, 4184), (1060, -4216, -3937)), 4, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0184 : BasePool := (.leaf ⟨((-5785, 388, -884),
    (-220, -5759, -1088), (-940, -1040, 5695)), 4, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0185 : BasePool := (.node gPool2p9_pool9Part0183
    gPool2p9_pool9Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0186 : BasePool := (.node gPool2p9_pool9Part0182
    gPool2p9_pool9Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0187 : BasePool := (.node gPool2p9_pool9Part0179
    gPool2p9_pool9Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0188 : BasePool := (.node gPool2p9_pool9Part0172
    gPool2p9_pool9Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0189 : BasePool := (.node gPool2p9_pool9Part0157
    gPool2p9_pool9Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0190 : BasePool := (.leaf ⟨((-5185, -1088, -2516), (2320,
    -4609, -2788), (-1460, -3460, 4505)), 4, 6, 4,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0191 : BasePool := (.leaf ⟨((-2585, -2980, 4340), (5180,
    -2303, 1504), (940, 4496, 3647)), 4, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0192 : BasePool := (.node gPool2p9_pool9Part0190
    gPool2p9_pool9Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0193 : BasePool := (.leaf ⟨((3785, 40, 4480), (-3880,
    -2903,
    3304), (2240, -5096, -1847)), 4, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0194 : BasePool := (.leaf ⟨((5665, -616, 1388), (-1160,
    -5215,
    2420), (980, -2612, -5159)), 4, 6, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0195 : BasePool := (.node gPool2p9_pool9Part0193
    gPool2p9_pool9Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0196 : BasePool := (.node gPool2p9_pool9Part0192
    gPool2p9_pool9Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0197 : BasePool := (.leaf ⟨((4385, 520, -3860), (2600,
    3937,
    3484), (2900, -4316, 2713)), 4, 6, 15,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0198 : BasePool := (.leaf ⟨((5635, 230, 1610), (230, 5635,
    -1610), (-1610, 1610, 5405)), 4, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0199 : BasePool := (.node gPool2p9_pool9Part0197
    gPool2p9_pool9Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0200 : BasePool := (.leaf ⟨((-5175, 0, 2760), (2208, -3519,
    4140), (1656, 4692, 3105)), 0, 4, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0201 : BasePool := (.leaf ⟨((-5175, 1656, 2208), (-2760,
    -3105, -4140), (0, -4692, 3519)), 0, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0202 : BasePool := (.node gPool2p9_pool9Part0200
    gPool2p9_pool9Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0203 : BasePool := (.node gPool2p9_pool9Part0199
    gPool2p9_pool9Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0204 : BasePool := (.node gPool2p9_pool9Part0196
    gPool2p9_pool9Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0205 : BasePool := (.leaf ⟨((935, 3740, -4420), (340,
    -4505,
    -3740), (-5780, 340, -935)), 1,
    0, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0206 : BasePool := (.leaf ⟨((3315, -1530, -4590), (1530,
    -4947, 2754), (-4590, -2754, -2397)), 0, 5,
    0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0207 : BasePool := (.node gPool2p9_pool9Part0205
    gPool2p9_pool9Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0208 : BasePool := (.leaf ⟨((1965, -1530, 5310), (4770,
    3315,
    -810), (-2790, 4590, 2355)), 0, 0,
    3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0209 : BasePool := (.leaf ⟨((4125, 4050, -990), (-3510,
    4125,
    2250), (2250, -990, 5325)), 0, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0210 : BasePool := (.node gPool2p9_pool9Part0208
    gPool2p9_pool9Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0211 : BasePool := (.node gPool2p9_pool9Part0207
    gPool2p9_pool9Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0212 : BasePool := (.leaf ⟨((1485, -3570, 4410), (5670,
    765,
    -1290), (210, 4590, 3645)), 0, 0, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0213 : BasePool := (.leaf ⟨((-5085, 1710, 2370), (2490, 45,
    5310), (1530, 5610, -765)), 0, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0214 : BasePool := (.node gPool2p9_pool9Part0212
    gPool2p9_pool9Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0215 : BasePool := (.leaf ⟨((45, 2490, -5310), (1710,
    -5085,
    -2370), (-5610, -1530, -765)), 0, 0, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0216 : BasePool := (.leaf ⟨((-3383, -4760, 544), (-3944,
    3145,
    2992), (-2720, 1360, -5015)), 1, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0217 : BasePool := (.node gPool2p9_pool9Part0215
    gPool2p9_pool9Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0218 : BasePool := (.node gPool2p9_pool9Part0214
    gPool2p9_pool9Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0219 : BasePool := (.node gPool2p9_pool9Part0211
    gPool2p9_pool9Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0220 : BasePool := (.node gPool2p9_pool9Part0204
    gPool2p9_pool9Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0221 : BasePool := (.leaf ⟨((865, -5540, 1720), (4580,
    -415,
    -3640), (3560, 1880,
    4265)), 1, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0222 : BasePool := (.leaf ⟨((-1055, 3560, -4540), (-4760,
    -3145, -1360), (-3260, 3440,
    3455)), 4, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0223 : BasePool := (.node gPool2p9_pool9Part0221
    gPool2p9_pool9Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0224 : BasePool := (.leaf ⟨((-3645, -4302, -1614), (4590,
    -3315, -1530), (210,
    -2214, 5427)), 0, 6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0225 : BasePool := (.leaf ⟨((-3645, -4590, -210), (-1290,
    765,
    5670), (-4410, 3570,
    -1485)), 0, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0226 : BasePool := (.node gPool2p9_pool9Part0224
    gPool2p9_pool9Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0227 : BasePool := (.node gPool2p9_pool9Part0223
    gPool2p9_pool9Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0228 : BasePool := (.leaf ⟨((-765, 5610, -1530), (5310, 45,
    -2490), (-2370,
    -1710, -5085)), 0, 0, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0229 : BasePool := (.leaf ⟨((65, -2380, 5360), (-1460,
    5185,
    2320), (-5680, -1360,
    -535)), 1, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0230 : BasePool := (.node gPool2p9_pool9Part0228
    gPool2p9_pool9Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0231 : BasePool := (.leaf ⟨((-65, -1460, 5680), (2380,
    5185,
    1360), (-5360, 2320,
    535)), 1, 0, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0232 : BasePool := (.leaf ⟨((3785, -2240, -3880), (2720,
    5185,
    -340), (3560, -1580, 4385)),
    3, 0, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0233 : BasePool := (.node gPool2p9_pool9Part0231
    gPool2p9_pool9Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0234 : BasePool := (.node gPool2p9_pool9Part0230
    gPool2p9_pool9Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0235 : BasePool := (.node gPool2p9_pool9Part0227
    gPool2p9_pool9Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0236 : BasePool := (.leaf ⟨((385, -3460, 4720), (-380,
    -4735,
    -3440),
    (5840, -80, -535)), 3, 0, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0237 : BasePool := (.leaf ⟨((-4385, 2900, -2600), (1900,
    -1825, -5240), (-3400,
    -4760, 425)), 3, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0238 : BasePool := (.node gPool2p9_pool9Part0236
    gPool2p9_pool9Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0239 : BasePool := (.leaf ⟨((-2335, 5380, -40), (3460,
    1535,
    4480), (4120,
    1760, -3785)), 3, 0, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0240 : BasePool := (.leaf ⟨((-5215, -2060, 1720), (2420,
    -1985, 4960), (-1160, 5120,
    2615)), 4, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0241 : BasePool := (.node gPool2p9_pool9Part0239
    gPool2p9_pool9Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0242 : BasePool := (.node gPool2p9_pool9Part0238
    gPool2p9_pool9Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0243 : BasePool := (.leaf ⟨((1155, -3366, -4662), (3690,
    -3213, 3234),
    (-4410, -3570, 1485)), 0, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0244 : BasePool := (.leaf ⟨((2925, 1302, 4914), (-3990,
    -2925,
    3150), (3150,
    -4914, -573)), 0, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0245 : BasePool := (.node gPool2p9_pool9Part0243
    gPool2p9_pool9Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0246 : BasePool := (.leaf ⟨((675, -5490, 1950), (-4650,
    675,
    3510), (-3510,
    -1950, -4275)), 0, 0, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0247 : BasePool := (.leaf ⟨((675, -1950, -5490), (3510,
    -4275,
    1950), (-4650,
    -3510, 675)), 0, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0248 : BasePool := (.node gPool2p9_pool9Part0246
    gPool2p9_pool9Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0249 : BasePool := (.node gPool2p9_pool9Part0245
    gPool2p9_pool9Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0250 : BasePool := (.node gPool2p9_pool9Part0242
    gPool2p9_pool9Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0251 : BasePool := (.node gPool2p9_pool9Part0235
    gPool2p9_pool9Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0252 : BasePool := (.node gPool2p9_pool9Part0220
    gPool2p9_pool9Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0253 : BasePool := (.node gPool2p9_pool9Part0189
    gPool2p9_pool9Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0254 : BasePool := (.node gPool2p9_pool9Part0126
    gPool2p9_pool9Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0255 : BasePool := (.leaf ⟨((-385, 1700, 5600), (4900,
    -2975,
    1240), (3200, 4760, -1225)), 1, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0256 : BasePool := (.leaf ⟨((2615,
    3400, -4000), (-5000, 2975, -740), (1600, 3740, 4225)), 3, 0, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0257 : BasePool := (.node gPool2p9_pool9Part0255
    gPool2p9_pool9Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0258 : BasePool := (.leaf ⟨((2135,
    -4760, -2680), (5320, 2465, -140), (1240, -2380, 5215)), 3, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0259 : BasePool := (.leaf ⟨((-4135, -3740,
    1820), (-3020, 935, -4940), (2860, -4420, -2585)), 3, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0260 : BasePool := (.node gPool2p9_pool9Part0258
    gPool2p9_pool9Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0261 : BasePool := (.node gPool2p9_pool9Part0257
    gPool2p9_pool9Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0262 : BasePool := (.leaf ⟨((-2585, -2860, 4420), (-1820,
    -4135, -3740), (4940, -3020, 935)), 3, 0, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0263 : BasePool := (.leaf ⟨((-3745, -4340, -1240), (-4340,
    3905, -560), (1240, 560, -5705)), 3, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0264 : BasePool := (.node gPool2p9_pool9Part0262
    gPool2p9_pool9Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0265 : BasePool := (.leaf ⟨((-5185, 1360, 2380), (80,
    -5015,
    3040), (2740, 2720, 4415)), 4, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0266 : BasePool := (.leaf ⟨((1535, -80, -5660), (-5360,
    1865,
    -1480), (1820, 5560, 415)), 4, 0, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0267 : BasePool := (.node gPool2p9_pool9Part0265
    gPool2p9_pool9Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0268 : BasePool := (.node gPool2p9_pool9Part0264
    gPool2p9_pool9Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0269 : BasePool := (.node gPool2p9_pool9Part0261
    gPool2p9_pool9Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0270 : BasePool := (.leaf ⟨((3843, -4410, 426), (1926,
    1155,
    -5418), (3990, 3690, 2205)), 0, 3, 9,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0271 : BasePool := (.leaf ⟨((-4221, -3690, -1722), (-3690,
    4515, -630), (1722, 630, -5571)), 0, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0272 : BasePool := (.node gPool2p9_pool9Part0270
    gPool2p9_pool9Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0273 : BasePool := (.leaf ⟨((-627, 4230, -4014), (-5814,
    -765,
    102), (-450, 3990, 4275)), 0, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0274 : BasePool := (.leaf ⟨((4797, 2754, -1950), (-3330,
    3315,
    -3510), (-546, 3978, 4275)), 0, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0275 : BasePool := (.node gPool2p9_pool9Part0273
    gPool2p9_pool9Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0276 : BasePool := (.node gPool2p9_pool9Part0272
    gPool2p9_pool9Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0277 : BasePool := (.leaf ⟨((-765, 3570, -4590), (-654,
    -4653,
    -3510), (-5778, 54, 1005)), 0, 4, 9,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0278 : BasePool := (.leaf ⟨((-5859, 162, 210), (162, -1491,
    5670), (210, 5670, 1485)), 0, 4, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0279 : BasePool := (.node gPool2p9_pool9Part0277
    gPool2p9_pool9Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0280 : BasePool := (.leaf ⟨((-4557, 126, 3690), (-3150,
    2925,
    -3990), (-1926, -5082, -2205)), 0, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0281 : BasePool := (.leaf ⟨((-2205, 3990, -3690), (426,
    -3843,
    -4410), (-5418, -1926, 1155)), 0, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0282 : BasePool := (.node gPool2p9_pool9Part0280
    gPool2p9_pool9Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0283 : BasePool := (.node gPool2p9_pool9Part0279
    gPool2p9_pool9Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0284 : BasePool := (.node gPool2p9_pool9Part0276
    gPool2p9_pool9Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0285 : BasePool := (.node gPool2p9_pool9Part0269
    gPool2p9_pool9Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0286 : BasePool := (.leaf ⟨((4461, -3798, -270), (-3402,
    -3789, -2910), (1710, 2370,
    -5085)), 0, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0287 : BasePool := (.leaf ⟨((-1683, -4806, 2910), (1530,
    -3315, -4590), (5406, -558,
    2205)), 0, 4, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0288 : BasePool := (.node gPool2p9_pool9Part0286
    gPool2p9_pool9Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0289 : BasePool := (.leaf ⟨((2835, -3246, -3978), (5070,
    1053,
    2754), (-810,
    -4770, 3315)), 0, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0290 : BasePool := (.leaf ⟨((-675, 1614, -5598), (-1950,
    -5373, -1314), (-5490,
    1710, 1155)), 0, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0291 : BasePool := (.node gPool2p9_pool9Part0289
    gPool2p9_pool9Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0292 : BasePool := (.node gPool2p9_pool9Part0288
    gPool2p9_pool9Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0293 : BasePool := (.leaf ⟨((-5085, -2370, 1710), (-2910,
    3789,
    -3402), (270, -3798, -4461)), 0, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0294 : BasePool := (.leaf ⟨((-1965, 4014, 3798), (-3330,
    -4077,
    2586), (4410, -1290, 3645)), 0, 6, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0295 : BasePool := (.node gPool2p9_pool9Part0293
    gPool2p9_pool9Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0296 : BasePool := (.leaf ⟨((-5715, 870, 990), (-870, 819,
    -5742), (-990, -5742, -669)), 0, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0297 : BasePool := (.leaf ⟨((-4995, 3006, 642), (990, 2733,
    -5094),
    (-2910, -4230, -2835)), 0, 6, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0298 : BasePool := (.node gPool2p9_pool9Part0296
    gPool2p9_pool9Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0299 : BasePool := (.node gPool2p9_pool9Part0295
    gPool2p9_pool9Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0300 : BasePool := (.node gPool2p9_pool9Part0292
    gPool2p9_pool9Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0301 : BasePool := (.leaf ⟨((-45, 4734, -3462),
    (5310, -1437, -2034), (-2490, -3150, -4275)), 0, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0302 : BasePool := (.leaf ⟨((2925, -1302, -4914),
    (3990, -2925, 3150), (-3150, -4914, -573)), 0, 6, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0303 : BasePool := (.node gPool2p9_pool9Part0301
    gPool2p9_pool9Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0304 : BasePool := (.leaf ⟨((3145, 1360,
    -4760), (4496, -3145, 2072), (-2072, -4760, -2729)), 1, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0305 : BasePool := (.leaf ⟨((-1825, 4760,
    2900), (-1624, 2465, -5068), (-5332, -2380, 551)), 1, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0306 : BasePool := (.node gPool2p9_pool9Part0304
    gPool2p9_pool9Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0307 : BasePool := (.node gPool2p9_pool9Part0303
    gPool2p9_pool9Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0308 : BasePool := (.leaf ⟨((-4639, 3560, 452), (248, 1055,
    -5764), (-3580, -4540, -985)), 1, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0309 : BasePool := (.leaf ⟨((-3041, -5000, 388), (2888,
    -1375,
    4916), (-4100, 2740, 3175)), 1, 3, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0310 : BasePool := (.node gPool2p9_pool9Part0308
    gPool2p9_pool9Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0311 : BasePool := (.leaf ⟨((-5185, -2560, 980), (1904,
    -1855,
    5228), (-1972, 4940, 2471)), 1, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0312 : BasePool := (.leaf ⟨((5537, 1484, -1240), (884,
    -5287,
    -2380), (-1720, 2060, -5215)), 1, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0313 : BasePool := (.node gPool2p9_pool9Part0311
    gPool2p9_pool9Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0314 : BasePool := (.node gPool2p9_pool9Part0310
    gPool2p9_pool9Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0315 : BasePool := (.node gPool2p9_pool9Part0307
    gPool2p9_pool9Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0316 : BasePool := (.node gPool2p9_pool9Part0300
    gPool2p9_pool9Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0317 : BasePool := (.node gPool2p9_pool9Part0285
    gPool2p9_pool9Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0318 : BasePool := (.leaf ⟨((4825, 700, -3260), (1052,
    -5761,
    320), (-3164, -848,
    -4865)), 1, 4, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0319 : BasePool := (.leaf ⟨((2839, -4352, -2720), (-5120,
    -2615, -1160), (-352, 2936,
    -5065)), 1, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0320 : BasePool := (.node gPool2p9_pool9Part0318
    gPool2p9_pool9Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0321 : BasePool := (.leaf ⟨((2215, -3524, 4132), (-740,
    4225,
    4000), (-5380,
    -2032, 1151)), 1, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0322 : BasePool := (.leaf ⟨((-4225, -3952, -964), (4000,
    -4289, 52), (-740, -620,
    5785)), 1, 6, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0323 : BasePool := (.node gPool2p9_pool9Part0321
    gPool2p9_pool9Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0324 : BasePool := (.node gPool2p9_pool9Part0320
    gPool2p9_pool9Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0325 : BasePool := (.leaf ⟨((1375, -2740, -5000), (-4916,
    -3175, 388),
    (-2888, 4100, -3041)), 3, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0326 : BasePool := (.leaf ⟨((-425, -760, 5800), (5576,
    1705,
    632), (-1768,
    5560, 599)), 3, 3, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0327 : BasePool := (.node gPool2p9_pool9Part0325
    gPool2p9_pool9Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0328 : BasePool := (.leaf ⟨((2465, 952, -5236), (-5320,
    289,
    -2452), (-140,
    5780, 985)), 3, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0329 : BasePool := (.leaf ⟨((-4865, -2800, -1700), (3040,
    -4993, -476), (-1220, -1276,
    5593)), 3, 6, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0330 : BasePool := (.node gPool2p9_pool9Part0328
    gPool2p9_pool9Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0331 : BasePool := (.node gPool2p9_pool9Part0327
    gPool2p9_pool9Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0332 : BasePool := (.node gPool2p9_pool9Part0324
    gPool2p9_pool9Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0333 : BasePool := (.leaf ⟨((679, 1700, -5572), (4828,
    2975,
    1496),
    (3260, -4760, -1055)), 4, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0334 : BasePool := (.leaf ⟨((-4169, 1040, 3992), (2992,
    -3145,
    3944), (2840,
    4840, 1705)), 4, 3, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0335 : BasePool := (.node gPool2p9_pool9Part0333
    gPool2p9_pool9Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0336 : BasePool := (.leaf ⟨((5015, 1360, -2720), (2896,
    -535,
    5072), (928,
    -5680, -1129)), 4, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0337 : BasePool := (.leaf ⟨((5719, -520, -1192), (392,
    5815,
    -656), (1240, 560,
    5705)), 4, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0338 : BasePool := (.node gPool2p9_pool9Part0336
    gPool2p9_pool9Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0339 : BasePool := (.node gPool2p9_pool9Part0335
    gPool2p9_pool9Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0340 : BasePool := (.leaf ⟨((-641, 3140, -4912), (-2788,
    -4505, -2516),
    (-5120, 2060, 1985)), 4, 3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0341 : BasePool := (.leaf ⟨((2975, -4760, -1700), (1496,
    -1055, 5572),
    (-4828, -3260, 679)), 4, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0342 : BasePool := (.node gPool2p9_pool9Part0340
    gPool2p9_pool9Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0343 : BasePool := (.leaf ⟨((-1601, 1568, 5420), (2480,
    -4865,
    2140),
    (5068, 2876, 665)), 4, 4, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0344 : BasePool := (.leaf ⟨((3745, 4340, -1240), (-1612,
    2791,
    4900), (4216,
    -2788, 2975)), 4, 4, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0345 : BasePool := (.node gPool2p9_pool9Part0343
    gPool2p9_pool9Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0346 : BasePool := (.node gPool2p9_pool9Part0342
    gPool2p9_pool9Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0347 : BasePool := (.node gPool2p9_pool9Part0339
    gPool2p9_pool9Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0348 : BasePool := (.node gPool2p9_pool9Part0332
    gPool2p9_pool9Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0349 : BasePool := (.leaf ⟨((-4385, -520, 3860),
    (-3512, 3041, -3580), (-1684, -4988, -2585)), 4, 4, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0350 : BasePool := (.leaf ⟨((-3455, -4708, -544),
    (4540, -3481, 1292), (-1360, 340, 5695)), 4, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0351 : BasePool := (.node gPool2p9_pool9Part0349
    gPool2p9_pool9Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0352 : BasePool := (.leaf ⟨((-5735, 980, 740),
    (140, 4033, -4256), (-1220, -4144, -3967)), 4, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0353 : BasePool := (.leaf ⟨((-4135, 3700, 1900),
    (-1900, 703, -5504), (-3700, -4496, 703)), 4, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0354 : BasePool := (.node gPool2p9_pool9Part0352
    gPool2p9_pool9Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0355 : BasePool := (.node gPool2p9_pool9Part0351
    gPool2p9_pool9Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0356 : BasePool := (.leaf ⟨((2215, 3524,
    -4132), (740, 4225, 4000), (5380, -2032, 1151)), 4, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0357 : BasePool := (.leaf ⟨((2665, -3472, -3904),
    (4720, 3479, 128), (2240, -3200, 4375)), 4, 6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0358 : BasePool := (.node gPool2p9_pool9Part0356
    gPool2p9_pool9Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0359 : BasePool := (.leaf ⟨((-765, 1530, -5610),
    (4590, -3315, -1530), (-3570, -4590, -765)), 0, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0360 : BasePool := (.leaf ⟨((-3105, 4140, -2760),
    (4140, 345, -4140), (-2760, -4140, -3105)), 0, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0361 : BasePool := (.node gPool2p9_pool9Part0359
    gPool2p9_pool9Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0362 : BasePool := (.node gPool2p9_pool9Part0358
    gPool2p9_pool9Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0363 : BasePool := (.node gPool2p9_pool9Part0355
    gPool2p9_pool9Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0364 : BasePool := (.leaf ⟨((-3315, -4590, 1530), (-1530,
    -765, -5610), (4590, -3570, -765)), 0, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0365 : BasePool := (.leaf ⟨((-3565, -3910, -2530), (1610,
    1955, -5290), (4370, -3910, -115)), 1, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0366 : BasePool := (.node gPool2p9_pool9Part0364
    gPool2p9_pool9Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0367 : BasePool := (.leaf ⟨((-1955, 782, 5474), (5290,
    1955,
    1610), (-1610, 5474, -1357)), 4, 6, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0368 : BasePool := (.leaf ⟨((1955, 1610, -5290), (-782,
    5635,
    1426), (5474, 230, 2093)), 1, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0369 : BasePool := (.node gPool2p9_pool9Part0367
    gPool2p9_pool9Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0370 : BasePool := (.node gPool2p9_pool9Part0366
    gPool2p9_pool9Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0371 : BasePool := (.leaf ⟨((3059, -4370, 2438), (-1610,
    -3565, -4370), (4738, 1610, -3059)), 3, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0372 : BasePool := (.leaf ⟨((-4505, -3740, 340), (340,
    -935,
    -5780), (3740, -4420, 935)), 1, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0373 : BasePool := (.node gPool2p9_pool9Part0371
    gPool2p9_pool9Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0374 : BasePool := (.leaf ⟨((5185, 2720, -340), (2560,
    -5065,
    -1480), (-980, 1160, -5665)), 4, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0375 : BasePool := (.leaf ⟨((1025, 5500, -1760), (-5500,
    385,
    -2000), (-1760, 2000, 5225)), 4, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0376 : BasePool := (.node gPool2p9_pool9Part0374
    gPool2p9_pool9Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0377 : BasePool := (.node gPool2p9_pool9Part0373
    gPool2p9_pool9Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0378 : BasePool := (.node gPool2p9_pool9Part0370
    gPool2p9_pool9Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0379 : BasePool := (.node gPool2p9_pool9Part0363
    gPool2p9_pool9Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0380 : BasePool := (.node gPool2p9_pool9Part0348
    gPool2p9_pool9Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0381 : BasePool := (.node gPool2p9_pool9Part0317
    gPool2p9_pool9Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0382 : BasePool := (.leaf ⟨((-2355, -5310, -810), (5346,
    -2403, 210), (-522,
    -654, 5805)), 0, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0383 : BasePool := (.leaf ⟨((-765, 5814, -102), (-4230,
    -627,
    -4014), (-3990, -450,
    4275)), 0, 6, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0384 : BasePool := (.node gPool2p9_pool9Part0382
    gPool2p9_pool9Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0385 : BasePool := (.leaf ⟨((4515, 3330, 1710), (3330,
    -2349,
    -4218), (-1710, 4218,
    -3699)), 0, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0386 : BasePool := (.leaf ⟨((-3565, -2530, -3910), (-1334,
    -4163, 3910), (-4462, 3266,
    1955)), 1, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0387 : BasePool := (.node gPool2p9_pool9Part0385
    gPool2p9_pool9Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0388 : BasePool := (.node gPool2p9_pool9Part0384
    gPool2p9_pool9Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0389 : BasePool := (.leaf ⟨((2585, -2980, 4340), (3860,
    -2215,
    -3820),
    (3580, 4540, 985)), 1, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0390 : BasePool := (.leaf ⟨((-1055, 4840, -3140), (5560,
    1705,
    760), (1540,
    -2840, -4895)), 1, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0391 : BasePool := (.node gPool2p9_pool9Part0389
    gPool2p9_pool9Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0392 : BasePool := (.leaf ⟨((2585, -4940, 1820), (4420,
    935,
    -3740), (2860,
    3020, 4135)), 3, 0, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0393 : BasePool := (.leaf ⟨((5015, 1360, -2720), (2480,
    -4865,
    2140), (-1760, -2980,
    -4735)), 4, 0, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0394 : BasePool := (.node gPool2p9_pool9Part0392
    gPool2p9_pool9Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0395 : BasePool := (.node gPool2p9_pool9Part0391
    gPool2p9_pool9Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0396 : BasePool := (.node gPool2p9_pool9Part0388
    gPool2p9_pool9Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0397 : BasePool := (.leaf ⟨((-415, -4580, 3640), (5540,
    865,
    1720), (-1880, 3560, 4265)), 4, 0, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0398 : BasePool := (.leaf ⟨((819, 4590, 3558), (3330,
    -3315,
    3510),
    (4758, 1530, -3069)), 0, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0399 : BasePool := (.node gPool2p9_pool9Part0397
    gPool2p9_pool9Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0400 : BasePool := (.leaf ⟨((3843, 3990, 1926), (426, 2205,
    -5418),
    (-4410, 3690, 1155)), 0, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0401 : BasePool := (.leaf ⟨((2835, -4230, 2910), (-5094,
    -2733, 990), (642,
    -3006, -4995)), 0, 4, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0402 : BasePool := (.node gPool2p9_pool9Part0400
    gPool2p9_pool9Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0403 : BasePool := (.node gPool2p9_pool9Part0399
    gPool2p9_pool9Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0404 : BasePool := (.leaf ⟨((4275, 1950, 3510), (-546,
    -4797,
    3330), (3978, -2754, -3315)), 0, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0405 : BasePool := (.leaf ⟨((-1053, -3246, 4770), (5070,
    -2835, -810),
    (2754, 3978, 3315)), 0, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0406 : BasePool := (.node gPool2p9_pool9Part0404
    gPool2p9_pool9Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0407 : BasePool := (.leaf ⟨((2835, -3246, 3978), (5070,
    1053,
    -2754),
    (810, 4770, 3315)), 0, 6, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0408 : BasePool := (.leaf ⟨((-1727, 5600, 236), (-2000,
    -385,
    -5500), (-5236,
    -1700, 2023)), 4, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0409 : BasePool := (.node gPool2p9_pool9Part0407
    gPool2p9_pool9Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0410 : BasePool := (.node gPool2p9_pool9Part0406
    gPool2p9_pool9Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0411 : BasePool := (.node gPool2p9_pool9Part0403
    gPool2p9_pool9Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0412 : BasePool := (.node gPool2p9_pool9Part0396
    gPool2p9_pool9Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0413 : BasePool := (.leaf ⟨((5735, -980, -740),
    (-1132, -2849, -5000), (476, 5032, -2975)), 4, 4, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0414 : BasePool := (.leaf ⟨((4735, 1760, -2980), (80,
    4993, 3076), (3460, -2524, 4007)), 4, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0415 : BasePool := (.node gPool2p9_pool9Part0413
    gPool2p9_pool9Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0416 : BasePool := (.leaf ⟨((765, -5406, -2142), (4590,
    -765, 3570), (-3570, -2142, 4131)), 0, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0417 : BasePool := (.leaf ⟨((3105, -276, -4968), (4140,
    -3105,
    2760), (-2760, -4968, -1449)), 0, 5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0418 : BasePool := (.node gPool2p9_pool9Part0416
    gPool2p9_pool9Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0419 : BasePool := (.node gPool2p9_pool9Part0415
    gPool2p9_pool9Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0420 : BasePool := (.leaf ⟨((-115, -2714, -5198),
    (-4370, -3427, 1886), (-3910, 3910, -1955)), 4, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0421 : BasePool := (.leaf ⟨((-345, 5796, 828), (-4140,
    345, -4140), (-4140, -828, 4071)), 0, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0422 : BasePool := (.node gPool2p9_pool9Part0420
    gPool2p9_pool9Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0423 : BasePool := (.leaf ⟨((2975, -1496, 4828), (3400,
    -3553, -3196), (3740, 4420, -935)), 4, 6, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0424 : BasePool := (.leaf ⟨((-2835, 210, -5130), (-810,
    -5805,
    210), (-5070, 810, 2835)), 0, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0425 : BasePool := (.node gPool2p9_pool9Part0423
    gPool2p9_pool9Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0426 : BasePool := (.node gPool2p9_pool9Part0422
    gPool2p9_pool9Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0427 : BasePool := (.node gPool2p9_pool9Part0419
    gPool2p9_pool9Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0428 : BasePool := (.leaf ⟨((-1395, -990, 5610),
    (5610, 765, 1530), (-990, 5730, 765)), 0, 0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0429 : BasePool := (.leaf ⟨((289, 1880, 5548), (5848, -415,
    -164), (340, 5540, -1895)), 3, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0430 : BasePool := (.node gPool2p9_pool9Part0428
    gPool2p9_pool9Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0431 : BasePool := (.leaf ⟨((1825, 536, 5548), (5240, 1825,
    -1900), (-1900, 5548, 89)), 3, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0432 : BasePool := (.leaf ⟨((-1865, -1480, 5360), (3272,
    4279,
    2320),
    (-4496, 3728, -535)), 4, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0433 : BasePool := (.node gPool2p9_pool9Part0431
    gPool2p9_pool9Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0434 : BasePool := (.node gPool2p9_pool9Part0430
    gPool2p9_pool9Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0435 : BasePool := (.leaf ⟨((385, -4900, 3200), (5500,
    -793,
    -1876), (2000, 3124, 4543)), 4, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0436 : BasePool := (.leaf ⟨((1955, -5474, 782), (3910,
    1955,
    3910),
    (-3910, -782, 4301)), 3, 6, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0437 : BasePool := (.node gPool2p9_pool9Part0435
    gPool2p9_pool9Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0438 : BasePool := (.leaf ⟨((1449, -2760, 4968), (4968,
    3105,
    276),
    (-2760, 4140, 3105)), 0, 3, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0439 : BasePool := (.leaf ⟨((-115, 2530, 5290), (-5750,
    989,
    -598), (-1150,
    -5198, 2461)), 4, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0440 : BasePool := (.node gPool2p9_pool9Part0438
    gPool2p9_pool9Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0441 : BasePool := (.node gPool2p9_pool9Part0437
    gPool2p9_pool9Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0442 : BasePool := (.node gPool2p9_pool9Part0434
    gPool2p9_pool9Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0443 : BasePool := (.node gPool2p9_pool9Part0427
    gPool2p9_pool9Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0444 : BasePool := (.node gPool2p9_pool9Part0412
    gPool2p9_pool9Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0445 : BasePool := (.leaf ⟨((-3315, -4590,
    1530), (3510, -1005, 4590), (-3330, 3510, 3315)), 0, 0, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0446 : BasePool := (.leaf ⟨((3383, -3944, -2720),
    (4760, 3145, 1360), (544, -2992, 5015)), 4, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0447 : BasePool := (.node gPool2p9_pool9Part0445
    gPool2p9_pool9Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0448 : BasePool := (.leaf ⟨((989, 598, -5750),
    (-5198, -2461, -1150), (-2530, 5290, 115)), 4, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0449 : BasePool := (.leaf ⟨((5185, 340, -2720), (340,
    5695, 1360), (2720, -1360, 5015)), 1, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0450 : BasePool := (.node gPool2p9_pool9Part0448
    gPool2p9_pool9Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0451 : BasePool := (.node gPool2p9_pool9Part0447
    gPool2p9_pool9Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0452 : BasePool := (.leaf ⟨((765, -5406, 2142),
    (4590, -765, -3570), (3570, 2142, 4131)), 0, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0453 : BasePool := (.leaf ⟨((1965, 1530, 5310), (-4770,
    3315, 810), (-2790, -4590, 2355)), 0, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0454 : BasePool := (.node gPool2p9_pool9Part0452
    gPool2p9_pool9Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0455 : BasePool := (.leaf ⟨((-5015, -1360, 2720), (1360,
    3689, 4352), (-2720, 4352, -2839)), 4, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0456 : BasePool := (.leaf ⟨((-2215, 3820, -3860), (4540,
    -985,
    -3580), (-2980, -4340, -2585)), 4, 0, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0457 : BasePool := (.node gPool2p9_pool9Part0455
    gPool2p9_pool9Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0458 : BasePool := (.node gPool2p9_pool9Part0454
    gPool2p9_pool9Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0459 : BasePool := (.node gPool2p9_pool9Part0451
    gPool2p9_pool9Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0460 : BasePool := (.leaf ⟨((2637, 870,
    -5166), (-2166, -5085, -1962), (-4770, 2790, -1965)), 0, 3, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0461 : BasePool := (.leaf ⟨((1155, -5598,
    1314), (5490, 675, -1950), (1710, 1614, 5373)), 0, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0462 : BasePool := (.node gPool2p9_pool9Part0460
    gPool2p9_pool9Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0463 : BasePool := (.leaf ⟨((2975, 1496,
    -4828), (-3400, -3553, -3196), (-3740, 4420, -935)), 1, 6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0464 : BasePool := (.leaf ⟨((2135, -2680,
    4760), (1240, 5215, 2380), (-5320, 140, 2465)), 1, 0, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0465 : BasePool := (.node gPool2p9_pool9Part0463
    gPool2p9_pool9Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0466 : BasePool := (.node gPool2p9_pool9Part0462
    gPool2p9_pool9Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0467 : BasePool := (.leaf ⟨((-1705,
    5560, 760), (4840, 1055, 3140), (2840, 1540, -4895)), 4, 0, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0468 : BasePool := (.leaf ⟨((-415, 3640,
    -4580), (1880, -4265, -3560), (-5540, -1720, -865)), 4, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0469 : BasePool := (.node gPool2p9_pool9Part0467
    gPool2p9_pool9Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0470 : BasePool := (.leaf ⟨((-3175,
    3700, -3260), (4100, 4135, 700), (2740, -1900, -4825)), 4, 0, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0471 : BasePool := (.leaf ⟨((353, 3740,
    -4504), (5660, 935, 1220), (1496, -4420, -3553)), 1, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0472 : BasePool := (.node gPool2p9_pool9Part0470
    gPool2p9_pool9Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0473 : BasePool := (.node gPool2p9_pool9Part0469
    gPool2p9_pool9Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0474 : BasePool := (.node gPool2p9_pool9Part0466
    gPool2p9_pool9Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0475 : BasePool := (.node gPool2p9_pool9Part0459
    gPool2p9_pool9Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0476 : BasePool := (.leaf ⟨((1895, 5548, 164), (340, -289,
    5848), (5540, -1880, -415)), 3, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0477 : BasePool := (.leaf ⟨((3785, 1216, -4312), (2240,
    4375,
    3200), (3880, -3712, 2359)), 3, 5, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0478 : BasePool := (.node gPool2p9_pool9Part0476
    gPool2p9_pool9Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0479 : BasePool := (.leaf ⟨((985, -1180, 5660), (4708,
    -3169,
    -1480), (3356, 4792, 415)), 4, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0480 : BasePool := (.leaf ⟨((-3565, -4370, 1610), (2530,
    -115,
    5290), (-3910, 3910, 1955)), 3, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0481 : BasePool := (.node gPool2p9_pool9Part0479
    gPool2p9_pool9Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0482 : BasePool := (.node gPool2p9_pool9Part0478
    gPool2p9_pool9Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0483 : BasePool := (.leaf ⟨((-2465, 2380, -4760), (-2380,
    -5185, -1360), (-4760, 1360, 3145)), 1, 0, 0,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0484 : BasePool := (.leaf ⟨((2835, 5094, 642), (4230,
    -2733,
    3006), (2910, -990, -4995)), 0, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0485 : BasePool := (.node gPool2p9_pool9Part0483
    gPool2p9_pool9Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0486 : BasePool := (.leaf ⟨((5805, 522, 654), (810, -2355,
    -5310), (-210, 5346, -2403)), 0, 6, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0487 : BasePool := (.leaf ⟨((4895, 472, -3196), (-760,
    -5471,
    -1972), (-3140, 2060, -4505)), 3, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0488 : BasePool := (.node gPool2p9_pool9Part0486
    gPool2p9_pool9Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0489 : BasePool := (.node gPool2p9_pool9Part0485
    gPool2p9_pool9Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0490 : BasePool := (.node gPool2p9_pool9Part0482
    gPool2p9_pool9Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0491 : BasePool := (.leaf ⟨((-1183, 3640, 4444), (-5560,
    415,
    -1820), (-1444, -4580, 3367)),
    4, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0492 : BasePool := (.leaf ⟨((-2465, -2380, 4760), (2380,
    -5185, -1360), (4760, 1360, 3145)), 4, 0,
    0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0493 : BasePool := (.node gPool2p9_pool9Part0491
    gPool2p9_pool9Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0494 : BasePool := (.leaf ⟨((3213, 3366, 3570), (1734,
    3213,
    -4590), (-4590, 3570, 765)), 0, 4,
    0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0495 : BasePool := (.leaf ⟨((-5635, -1150, -1150), (-1610,
    4531, 3358), (230, 3542, -4669)), 1, 5, 5,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0496 : BasePool := (.node gPool2p9_pool9Part0494
    gPool2p9_pool9Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0497 : BasePool := (.node gPool2p9_pool9Part0493
    gPool2p9_pool9Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0498 : BasePool := (.leaf ⟨((2461, -5290, 598), (-1150,
    115,
    5750), (-5198, -2530, -989)), 3,
    2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0499 : BasePool := (.leaf ⟨((-4163, -3910, -1334), (3266,
    -1955, -4462), (2530, -3910, 3565)), 3, 2, 2,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0500 : BasePool := (.node gPool2p9_pool9Part0498
    gPool2p9_pool9Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0501 : BasePool := (.leaf ⟨((-851, -5750, -782), (-4370,
    115,
    3910), (-3818, 1150, -4301)), 1, 3, 4,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0502 : BasePool := (.leaf ⟨((4531, 1610, 3358), (1150,
    -5635,
    1150), (3542, -230, -4669)), 3, 2, 15,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0503 : BasePool := (.node gPool2p9_pool9Part0501
    gPool2p9_pool9Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0504 : BasePool := (.node gPool2p9_pool9Part0500
    gPool2p9_pool9Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0505 : BasePool := (.node gPool2p9_pool9Part0497
    gPool2p9_pool9Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0506 : BasePool := (.node gPool2p9_pool9Part0490
    gPool2p9_pool9Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0507 : BasePool := (.node gPool2p9_pool9Part0475
    gPool2p9_pool9Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0508 : BasePool := (.node gPool2p9_pool9Part0444
    gPool2p9_pool9Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0509 : BasePool := (.node gPool2p9_pool9Part0381
    gPool2p9_pool9Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p9_pool9Part0510 : BasePool := (.node gPool2p9_pool9Part0254
    gPool2p9_pool9Part0509)

/-- Generated certificate root. -/
noncomputable def pool9 : BasePool := gPool2p9_pool9Part0510

theorem pool9_ok : poolValid 17 23 dirs17 dirs23 pool9 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
